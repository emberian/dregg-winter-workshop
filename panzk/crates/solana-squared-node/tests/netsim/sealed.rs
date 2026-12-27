// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders that nobody reads and envelopes that nobody opens before the batch they are in is locked, and that the lock opens: a sequencer and four members, each with its log, on L1's program.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test -p solana-squared-node --test chaos_netsim sealed:: -- --nocapture

use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::{FlowBatchShare, FlowSide, reconstruct_excess_demand};
use panzk_zkvm::solana_squared::shielded_amm as amm;
use panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd;
use panzk_zkvm::solana_squared::slot_encrypt::{Release, Setup, SingleUseTicketColumn, SingleUseTicketEnvelope, seal_single_use_ticket, verify_all_ticket_columns};
use solana_squared_node::book::{PublicItem, PublicPart, intent_of};
use solana_squared_node::slots::{Given, encode_opens};
use solana_squared_node::tickets;
use solana_squared_node::wire::ShieldedRecordWire;

use super::trader::{Trader, asks_ticket, envelope, met, pays_at_once, settles, usd};
use super::*;

impl Sim {
    fn told(&mut self, id: u64) -> Result<Value, String> {
        self.until("an answer", 60_000, |s| s.replies.contains_key(&id));
        self.replies[&id].clone()
    }

    /// What the last batch has for the owners of private notes.
    fn last_notes(&self) -> &[ShieldedRecordWire] {
        &self.sequencer().unwrap().head().unwrap().records.pool
    }

    /// Seal `plain` under a ticket of the sequencer's.
    fn envelope(&mut self, plain: &[u8]) -> (u32, MempoolAction) {
        let id = self.ask(SEQ, asks_ticket());
        let v = self.told(id).unwrap();
        self.enclose(&v, plain)
    }

    /// The same under the ticket that the sequencer gave in its answer `v`.
    pub(super) fn enclose(&self, v: &Value, plain: &[u8]) -> (u32, MempoolAction) {
        envelope(&self.c.manifest, v, plain)
    }
}

type Heard = std::rc::Rc<std::cell::RefCell<Vec<WireMsg>>>;

/// An order without what its keeper alone is given, as the members see it.
fn bare(a: &MempoolAction) -> PublicItem {
    let mut a = a.clone();
    let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut a else { panic!("an order") };
    *keeper_cap_hex = None;
    PublicItem::from(a)
}

/// Two traders cross without anybody opening one order: the batch with both is locked, each member gives its share of the sum that it made itself, and the keeper pays both in that batch with notes
/// that they spend after. An envelope is opened by the lock of the batch that it is in, and its ticket opens nothing more, though every node starts again from its log.
#[test]
fn orders_clear_by_their_sum_and_a_ticket_opens_once_across_a_restart() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 7, 0, None);
    let members = 0..4u32;
    s.until("a first batch", 30_000, |s| s.open().is_some());

    // The faucet pays both.
    let (mut buyer, mut seller) = (Trader::new(1), Trader::new(2));
    let ids = [&mut buyer, &mut seller].map(|t| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) }).map(|a| s.submit(a));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    buyer.look(s.sequencer().unwrap(), s.last_notes());
    seller.look(s.sequencer().unwrap(), s.last_notes());

    // One order alone is opened by nobody: its sum would say what it is. Two orders clear when both owners sign TradeNow.
    let (buy, buy_cap) = buyer.offer_with(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80, FlowOrderCrowd::TradeNow);
    let first = s.submit(buy.clone());
    assert_eq!(s.told(first).unwrap()["waits"], true);
    assert!(s.audit.shares.is_empty());

    let (sell, sell_cap) = seller.offer_with(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50, FlowOrderCrowd::TradeNow);
    let second = s.submit(sell.clone());
    let sold = s.told(second).unwrap();
    assert!(met(s.sequencer().unwrap(), &sold), "{sold}");
    let cleared = s.sequencer().unwrap().head().unwrap().cleared.clone().expect("a clearing");
    assert_eq!((cleared.filled, cleared.flow_curve.as_ref().unwrap().order_count), (2, 2));
    assert!(cleared.flow_curve.unwrap().matched_lots > 0);
    // More than two thirds gave a share, each one of that batch and no other, when it was locked; and each signed the batch's inputs with it.
    let gave: BTreeSet<u32> = s.audit.shares.iter().map(|x| x.0).collect();
    assert!(gave.len() >= 3 && s.audit.shares.iter().all(|x| x.1 == cleared.seq), "{:?}", s.audit.shares);
    assert!(s.audit.locks.iter().any(|l| l.0.lane.seq == cleared.seq) && s.audit.shares.iter().all(|x| s.audit.sealed.contains(x)));
    // A node here sees the time at its ticks alone, which are 50 ms apart. So this says that the members were asked once after the lock, and is no measurement.
    let took = s.sequencer().unwrap().status()["inputs"]["last_ms"].as_u64().unwrap();
    assert!(took < 500, "{took} ms");
    // What reads an order went to nobody.
    for cap in [&buy_cap, &sell_cap] {
        assert!(!s.audit.words.iter().any(|w| w.contains(&hex::encode(cap.to_bytes()))));
    }

    // The batch paid each, or each settles its own order by what the batch cleared at; and spends its two notes as any other.
    let had = [buyer.notes.len(), seller.notes.len()];
    let waits = !pays_at_once(s.sequencer().unwrap());
    buyer.look(s.sequencer().unwrap(), s.last_notes());
    seller.look(s.sequencer().unwrap(), s.last_notes());
    for (order, cap) in [(&buy, &buy_cap), (&sell, &sell_cap)].into_iter().filter(|_| waits) {
        let settles = settles(s.sequencer().unwrap(), order, cap);
        let id = s.submit(settles);
        s.told(id).unwrap();
        buyer.look(s.sequencer().unwrap(), s.last_notes());
        seller.look(s.sequencer().unwrap(), s.last_notes());
    }
    assert!(buyer.notes.len() >= had[0] + 2 && seller.notes.len() >= had[1] + 2);
    let goods = *buyer.notes[had[0]..].iter().find(|o| o.note.asset_id == amm::note_asset(usd(s.sequencer().unwrap())) && o.note.amount > 0).expect("what it bought");
    let money = *seller.notes[had[1]..].iter().find(|o| o.note.asset_id == amm::note_asset(NATIVE) && o.note.amount > 0).expect("what it was paid");
    let spends = [buyer.renew(s.sequencer().unwrap(), &goods), seller.renew(s.sequencer().unwrap(), &money)].map(|a| s.submit(a));
    for id in spends {
        s.told(id).unwrap();
    }

    // Alice's payment is in an envelope, and everybody who sees it sees no more than that.
    let alice = user(0);
    let before = s.account(&alice);
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA1), SOL, 0)).unwrap();
    let (ticket, sealed) = s.envelope(&pay);
    let id = s.submit(sealed.clone());
    assert_eq!(s.told(id).unwrap(), json!({ "opened": true, "ticket_j": ticket }));
    assert_eq!(s.account(&alice).nonce, before.nonce + 1);
    let gave: BTreeSet<u32> = s.audit.tickets.iter().map(|x| x.0).collect();
    assert!(gave.len() >= 3);
    // One that holds nothing is opened too, and its sender is told.
    let (_, empty) = s.envelope(b"");
    let id = s.submit(empty);
    assert!(s.told(id).unwrap_err().contains("holds nothing"));

    // Every node goes down and comes back from its log.
    let all: Vec<PeerId> = members.clone().map(PeerId::Committee).chain([SEQ]).collect();
    for p in &all {
        s.down(*p, *p == PeerId::Committee(1));
    }
    all.iter().for_each(|p| s.up(*p));
    s.until("the sequencer is back", 60_000, |s| s.open().is_some());
    let id = s.submit(sealed.clone());
    assert!(s.told(id).unwrap_err().contains("was used"));
    // The sequencer gives nobody a ticket that somebody had, and the next envelope opens as the first did.
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA2), SOL, 0)).unwrap();
    let (next, sealed) = s.envelope(&pay);
    assert!(next > ticket);
    let id = s.submit(sealed);
    assert_eq!(s.told(id).unwrap()["opened"], true);
    assert_eq!(s.account(&alice).nonce, before.nonce + 2);

    let last = s.sequencer().unwrap().head().unwrap().seq;
    s.until("L1 has settled all of it", 120_000, |s| s.vault().seq >= last);
    println!("batch {} cleared two orders by their sum; {} shares, tickets {ticket} and {next}; {} ms", cleared.seq, s.audit.shares.len(), s.now);
}

/// A member is away, and the sequencer goes down when the batch with an envelope is locked and the members have given their keys of it, none of which reached it. Back from its log it asks for them
/// again, and the envelope is opened in that batch: a lock is not lost with the node that gathered it.
#[test]
fn a_sequencer_that_dies_after_a_lock_opens_the_batch_when_it_is_back() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 11, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    let alice = user(0);
    let before = s.account(&alice);
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA1), SOL, 0)).unwrap();
    let (_, sealed) = s.envelope(&pay);
    s.down(PeerId::Committee(3), false);
    // Nothing that the members give arrives.
    s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::TicketReleaseReply { .. })));
    let seq = s.open().unwrap();
    s.submit(sealed.clone());
    s.until("the members have given their keys", 30_000, |s| s.audit.tickets.iter().filter(|x| x.1 == seq).map(|x| x.0).collect::<BTreeSet<_>>().len() >= 3);
    assert!(s.audit.locks.iter().any(|l| l.0.lane.seq == seq), "they gave before the lock");
    s.down(SEQ, true);
    s.cuts.clear();
    s.up(SEQ);
    s.until("the locked batch is opened", 120_000, |s| s.sequencer().and_then(|q| q.head()).is_some_and(|h| h.seq > seq));
    assert_eq!(s.account(&alice).nonce, before.nonce + 1, "the payment in the envelope did not run");
    // Its ticket is used, and whoever sends it again is told.
    s.until("the next batch", 60_000, |s| s.open().is_some());
    let id = s.submit(sealed);
    assert!(s.told(id).unwrap_err().contains("was used"));
    s.until("it settles", 120_000, |s| s.vault().seq > seq);
}

/// Two traders with notes of the faucet's, and a first batch.
fn two_traders(s: &mut Sim) -> [Trader; 2] {
    traders(s, [1, 2])
}

/// As many as are named, one after another: a batch shows the notes that it made alone.
fn traders<const N: usize>(s: &mut Sim, who: [u8; N]) -> [Trader; N] {
    s.until("a first batch", 30_000, |s| s.open().is_some());
    who.map(|i| {
        let mut t = Trader::new(i);
        let id = s.submit(MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) });
        s.told(id).unwrap();
        t.look(s.sequencer().unwrap(), s.last_notes());
        t
    })
}

/// What the state says to the owner of the order `a`: whether it is in the window, and whether it is shut.
fn in_window(s: &mut Sim, a: &MempoolAction) -> Option<bool> {
    let id = s.ask(SEQ, RpcRequest::GetDeskState);
    let v = s.told(id).unwrap();
    let mine = hex::encode(intent_of(a).unwrap());
    v["window"].as_array().unwrap().iter().find(|w| w["intent"] == mine.as_str()).map(|w| w["shut"].is_string())
}

fn slow_members(s: &mut Sim, by: u64) {
    let who = (0..4).map(PeerId::Committee).collect();
    s.weather.now = s.now;
    s.weather.takes(&super::scenario::Step::Slow { who, by, ms: super::scenario::ALWAYS });
}

/// An order waits, and the sequencer starts again from its log. Then every member is slower than a round, for good. The order meets another all the same, and both are paid.
#[test]
fn orders_clear_however_slow_the_members_are_and_across_a_restart() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 23, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let gives = buyer.largest(NATIVE);
    let (buy, _, _) = buyer.offer_of_with(s.sequencer().unwrap(), FlowSide::Buy, &gives, SOL, 80, 1_000, FlowOrderCrowd::TradeNow);
    let id = s.submit(buy.clone());
    assert_eq!(s.told(id).unwrap()["waits"], true);
    s.down(SEQ, false);
    s.up(SEQ);
    s.until("the sequencer is back", 60_000, |s| s.open().is_some());
    slow_members(&mut s, 2_500);
    let gives = seller.largest(usd(s.sequencer().unwrap()));
    let (sell, _, _) = seller.offer_of_with(s.sequencer().unwrap(), FlowSide::Sell, &gives, 200_000_000, 50, 1_000, FlowOrderCrowd::TradeNow);
    let id = s.submit(sell);
    s.until("an answer", 120_000, |s| s.replies.contains_key(&id));
    s.until("both are paid", 120_000, |s| s.sequencer().unwrap().head().unwrap().cleared.as_ref().is_some_and(|c| c.filled == 2));
    // Wallets read the state that is certified, which slow members take their time for.
    let seq = s.sequencer().unwrap().head().unwrap().seq;
    s.until("it is certified", 120_000, |s| s.vault().seq >= seq);
    assert_eq!(in_window(&mut s, &buy), None);
}

/// A batch with two orders and an envelope is locked, and for a long time nothing that the members give arrives. Nobody is told that an order is shut or a ticket lost, and no other batch is made on
/// one that is not open. When the answers come the orders are paid and the envelope is opened, in the batch that was locked.
#[test]
fn what_is_locked_waits_for_the_members_and_is_opened_when_they_answer() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 29, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let gives = buyer.largest(NATIVE);
    let (buy, _, _) = buyer.offer_of_with(s.sequencer().unwrap(), FlowSide::Buy, &gives, SOL, 80, 1_000, FlowOrderCrowd::TradeNow);
    let id = s.submit(buy.clone());
    assert_eq!((s.told(id).unwrap()["waits"].clone(), in_window(&mut s, &buy)), (json!(true), Some(false)));

    let alice = user(0);
    let before = s.account(&alice);
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA1), SOL, 0)).unwrap();
    let (_, sealed) = s.envelope(&pay);
    s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::TicketReleaseReply { .. })));
    let from = seller.largest(usd(s.sequencer().unwrap()));
    let (sell, _, _) = seller.offer_of_with(s.sequencer().unwrap(), FlowSide::Sell, &from, 200_000_000, 50, 1_000, FlowOrderCrowd::TradeNow);
    let seq = s.open().unwrap();
    let ids = [s.submit(sell), s.submit(sealed)];
    s.until("the batch with them is locked", 30_000, |s| s.audit.locks.iter().any(|l| l.0.lane.seq == seq));
    // Forty seconds, which is longer than anything waited for an opening before.
    s.run(40_000);
    assert!(ids.iter().all(|id| !s.replies.contains_key(id)), "somebody was answered before the batch was open");
    assert!(s.sequencer().unwrap().head().unwrap().seq == seq && !s.audit.proposals.keys().any(|k| k.0 > seq), "a batch on one that is not open");
    assert_eq!(s.account(&alice).nonce, before.nonce);

    s.cuts.clear();
    let [sold, opened] = ids.map(|id| s.told(id).unwrap());
    assert!(met(s.sequencer().unwrap(), &sold) && opened["opened"] == true, "{sold} {opened}");
    assert_eq!(s.account(&alice).nonce, before.nonce + 1);
    let cleared = s.sequencer().unwrap().head().unwrap().cleared.clone().expect("a clearing");
    assert_eq!((cleared.seq, cleared.filled), (seq, 2));
    assert_eq!(in_window(&mut s, &buy), None);
}

/// A member votes for a batch with two orders and an envelope and is never heard of again. Those that are left open it at once: nothing waits for the one that is gone.
#[test]
fn a_member_that_votes_and_gives_nothing_holds_up_nothing() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 53, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let (buy, _) = buyer.offer_with(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80, FlowOrderCrowd::TradeNow);
    let id = s.submit(buy);
    assert_eq!(s.told(id).unwrap()["waits"], true);
    let pay = serde_json::to_vec(&s.pay(&user(0), recipient(0xA1), SOL, 0)).unwrap();
    let (_, sealed) = s.envelope(&pay);
    let silent = PeerId::Committee(0);
    s.cuts.push(Box::new(move |from, _, m| from == silent && matches!(m, WireMsg::TicketReleaseReply { .. })));
    let (sell, _) = seller.offer_with(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50, FlowOrderCrowd::TradeNow);
    let seq = s.open().unwrap();
    let ids = [s.submit(sell), s.submit(sealed)];
    let since = s.now;
    let [sold, opened] = ids.map(|id| s.told(id).unwrap());
    assert!(met(s.sequencer().unwrap(), &sold) && opened["opened"] == true, "{sold} {opened}");
    assert!(s.audit.votes.iter().any(|v| v.signed.member == 0 && v.ballot.lane.seq == seq), "it voted");
    assert!(s.now - since < 10_000, "{} ms", s.now - since);
}

/// What the members answer from here on to whoever shows them a lock.
fn hears_given(s: &mut Sim) -> Heard {
    let said = Heard::default();
    let to = said.clone();
    s.cuts.push(Box::new(move |_, _, m| {
        if matches!(m, WireMsg::TicketReleaseReply { .. }) {
            to.borrow_mut().push(m.clone());
        }
        false
    }));
    said
}

/// What a member gave of a locked batch's sum and envelopes, by the member: its share and its keys, in hex.
fn opened_by(all: &[WireMsg]) -> BTreeMap<u32, (Option<String>, Option<String>)> {
    let one = |m: &WireMsg| {
        let WireMsg::TicketReleaseReply { member, flow_share_hex, tickets_hex, .. } = m else { return None };
        (flow_share_hex.is_some() || tickets_hex.is_some()).then(|| (*member, (flow_share_hex.clone(), tickets_hex.clone())))
    };
    all.iter().filter_map(one).collect()
}

/// What shows the members the lock `l` of the batch `b`, with the public part `p` or without.
fn shows(b: &BlindBatch, l: &Certificate, p: Option<&PublicPart>) -> WireMsg {
    WireMsg::RequestTicketRelease {
        batch_wire_hex: hex::encode(encode_blind_batch(b)),
        lock_cert_hex: hex::encode(encode_blind_cert(l).unwrap()),
        public_hex: p.map(|p| p.to_bytes().into()),
    }
}

/// The public part of a batch that somebody else than the sequencer makes: these items, of which the first `summed` are orders to sum, and the envelopes of these tickets to open.
fn part(slot: u64, items: Vec<PublicItem>, summed: u32, open_tickets: Vec<u64>) -> PublicPart {
    PublicPart { slot, items, flow_items: (0..summed).collect(), open_tickets, ..PublicPart::default() }
}

/// The columns of a ticket that the sequencer gave in its answer `told`.
fn columns_of(told: &Value, ticket: u32) -> Vec<SingleUseTicketColumn> {
    let raw = |x: &Value| hex::decode(x.as_str().unwrap()).unwrap();
    let one = |k: &Value| SingleUseTicketColumn { member: k["member"].as_u64().unwrap() as usize, slab_id: tickets::SLAB, ticket_j: ticket, u_bytes: raw(&k["key"]), path: raw(&k["path"]).as_chunks::<32>().0.to_vec() };
    told["columns"].as_array().unwrap().iter().map(one).collect()
}

impl Sim {
    /// The batch of number `seq` on the locked batch `before` with the public part `p`, as a sequencer proposes it in its first round: the batch, and the proposal. `shown`: with the public part.
    fn batch_on(&self, before: &BlindBatch, seq: u64, p: &PublicPart, shown: bool) -> (BlindBatch, WireMsg) {
        let lane = self.com.lane(seq, 0);
        let (b, availability) = BlindBatch::new(lane, before.root(), before.next_pair(), vec![], vec![], PublicPart::digest(&p.to_bytes())).unwrap();
        let proposal = WireMsg::ProposeBlind {
            lane_hex: hex::encode(lane.bytes()),
            batch_wire_hex: hex::encode(encode_blind_batch(&b)),
            availability_wire_hex: hex::encode(solana_squared_node::wire::encode_availability(&availability)),
            valid_polka_hex: None,
            public_hex: shown.then(|| p.to_bytes().into()),
        };
        (b, proposal)
    }

    /// Show `msg` to the members `who` as the sequencer would, and their votes of `phase` for the batch `b` within `ms`. A member checks the proofs of a batch's orders beside, and votes after.
    fn votes_for(&mut self, who: &[u32], b: &BlindBatch, phase: Phase, msg: &WireMsg, ms: u64) -> Vec<Vote> {
        for i in who {
            self.feed(PeerId::Committee(*i), NodeIn::Net { from: SEQ, msg: msg.clone() });
        }
        let root = b.root();
        let votes = |s: &Self| -> Vec<Vote> { s.audit.votes.iter().filter(|v| v.ballot.phase == phase && v.ballot.batch == root).cloned().collect() };
        let end = self.now + ms;
        while self.now < end && votes(self).iter().map(|v| v.signed.member).collect::<BTreeSet<_>>().len() < who.len() {
            self.run(TICK);
        }
        votes(self)
    }

    /// Have the members `who` lock the batch `b` that `proposal` proposes: the certificate of their prevotes, and the lock. `Err`: how many of them prevoted, when those are no quorum.
    fn locks(&mut self, who: &[u32], b: &BlindBatch, proposal: &WireMsg) -> Result<(Certificate, Certificate), usize> {
        let ballot = |phase| Ballot { lane: b.lane.into(), phase, batch: b.root() };
        let prevotes = self.votes_for(who, b, Phase::Prevote, proposal, 20_000);
        let polka = Certificate::gather(&self.com, ballot(Phase::Prevote), &prevotes).map_err(|_| prevotes.len())?;
        let reached = WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(&polka).unwrap()) };
        let precommits = self.votes_for(who, b, Phase::Precommit, &reached, 5_000);
        let lock = Certificate::gather(&self.com, ballot(Phase::Precommit), &precommits).expect("a quorum's precommits");
        Ok((polka, lock))
    }

    /// How many members prevote the batch of number `seq` on `before` with the public part `p`, within three seconds.
    fn prevotes(&mut self, before: &BlindBatch, seq: u64, p: &PublicPart, shown: bool) -> usize {
        let (b, proposal) = self.batch_on(before, seq, p, shown);
        self.votes_for(&[0, 1, 2, 3], &b, Phase::Prevote, &proposal, 3_000).len()
    }

    /// Show every member `msg` as `from` would, and what they gave for it of a batch's sum and envelopes in the time `ms`.
    fn shown(&mut self, said: &Heard, from: PeerId, msg: &WireMsg, ms: u64) -> BTreeMap<u32, (Option<String>, Option<String>)> {
        said.take();
        (0..4).for_each(|i| self.feed(PeerId::Committee(i), NodeIn::Net { from, msg: msg.clone() }));
        // The proofs of the orders are checked beside, and the answer comes after.
        self.run(ms);
        opened_by(&said.take())
    }

    /// The last batch that the sequencer had locked, and the lock: every member is shown it once more, since the next batch is checked by it.
    fn last_lock(&mut self) -> (BlindBatch, Certificate) {
        let (before, lock) = self.audit.locks.iter().max_by_key(|l| l.0.lane.seq).cloned().expect("a lock");
        (0..4).for_each(|i| self.feed(PeerId::Committee(i), NodeIn::Net { from: SEQ, msg: shows(&before, &lock, None) }));
        (before, lock)
    }
}

/// A member with the prefix can tell that the orders wait only if the unopened batch runs.
/// One that missed the prefix still reads the same proposal and can vote for it.
#[test]
fn a_flow_vote_checks_the_unopened_batch_where_the_prefix_is_known() {
    use solana_squared_node::book::assemble;
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 61, 0, None);
    let (here, late) = (PeerId::Committee(0), PeerId::Committee(3));
    s.down(late, false);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let maker = s.sequencer().unwrap();
    let (buy, _) = buyer.offer_with(maker, FlowSide::Buy, SOL, 80, FlowOrderCrowd::TradeNow);
    let (sell, _) = seller.offer_with(maker, FlowSide::Sell, 200_000_000, 50, FlowOrderCrowd::TradeNow);
    let pre = maker.head().unwrap();
    let seq = pre.seq;
    let good = part(pre.tip.slot + 1, vec![bare(&buy), bare(&sell)], 2, vec![]);
    let old = PublicPart { slot: pre.tip.slot, ..good.clone() };
    let mut env = Env::new(&c.manifest, None, s.dir.path()).unwrap();
    let made = assemble(&mut env, pre, &good, &[], false).unwrap();
    assert_eq!(made.results.len(), 2);
    assert!(made.results.iter().all(|r| r.as_ref().unwrap()["waits"] == true));
    solana_squared_node::inputs::sealed_of(&env, None, seq, &old.to_bytes()).unwrap();
    assert_eq!(assemble(&mut env, pre, &old, &[], false).err().unwrap(), "a batch in a slot that is over");

    // Assembly alone is insufficient. The second order still has its admission proof but has expired.
    let mut expired = good.clone();
    let MempoolAction::FlowCurveOrder { until, .. } = &mut expired.items[1].action else { unreachable!() };
    *until = 0;
    let made = assemble(&mut env, pre, &expired, &[], false).unwrap();
    assert_eq!(made.results[0].as_ref().unwrap()["waits"], true);
    assert_eq!(made.results[1].as_ref().unwrap_err(), "an offer past its last slot");

    // Finish the faucet batch, but let nobody take this round's vote before the proposals below.
    s.cuts.push(Box::new(|_, _, m| matches!(m, WireMsg::ProposeBlind { .. })));
    s.until("the member has the prefix", 30_000, |s| s.nodes[&here].as_ref().unwrap().status()["state_seq"] == seq);
    s.down(SEQ, false);
    let (before, _) = s.last_lock();
    assert_eq!(before.lane.seq + 1, seq);
    let (bad, proposal) = s.batch_on(&before, seq, &old, true);
    assert!(s.votes_for(&[0], &bad, Phase::Prevote, &proposal, 3_000).is_empty(), "a vote despite failed assembly");

    let (bad, proposal) = s.batch_on(&before, seq, &expired, true);
    assert!(s.votes_for(&[0], &bad, Phase::Prevote, &proposal, 3_000).is_empty(), "a vote for a nonwaiting order");

    // The refusal spent no vote. The fourth member has the lock before, but missed the notes it made.
    s.up(late);
    s.last_lock();
    let (batch, proposal) = s.batch_on(&before, seq, &good, true);
    let votes = s.votes_for(&[0, 3], &batch, Phase::Prevote, &proposal, 3_000);
    assert_eq!(votes.iter().map(|v| v.signed.member).collect::<BTreeSet<_>>(), BTreeSet::from([0, 3]));
    assert!(s.nodes[&late].as_ref().unwrap().status()["state_seq"].as_u64().unwrap() < seq);
    assert!(s.audit.shares.is_empty());
}

/// A returning member has the state but missed the treasury's admission. It must ask before the lock,
/// since the payment and the summed orders have to run together before it can vote.
#[test]
#[ignore = "flow-admission-retry runs separately because proving uncached treasury certificates is expensive"]
fn a_flow_vote_retries_after_a_missing_admission() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    s.until("batch 0", 30_000, |s| s.vault().seq == 1 && s.open() == Some(1));
    let [mut buyer, mut seller] = two_traders(&mut s);
    let funded = s.sequencer().unwrap().head().unwrap().seq;
    s.until("funded traders", 60_000, |s| s.open() == Some(funded) && s.vault().seq == funded);
    let (away, peer) = (PeerId::Committee(2), PeerId::Committee(1));
    let (t, pay) = payment_after_missed_admission(&mut s, 2, 3_000);
    let admission = (t.floor, t.circuit.digest());
    let seq = s.open().unwrap();
    s.until("the returning member has the prefix", 60_000, |s| s.nodes[&away].as_ref().unwrap().status()["state_seq"] == seq);
    let has = |s: &Sim| s.nodes[&away].as_ref().unwrap().env().admission(&admission).is_some();
    assert!(!has(&s));

    let maker = s.sequencer().unwrap();
    let (buy, _) = buyer.offer_with(maker, FlowSide::Buy, SOL, 80, FlowOrderCrowd::TradeNow);
    let (sell, _) = seller.offer_with(maker, FlowSide::Sell, 200_000_000, 50, FlowOrderCrowd::TradeNow);
    let pre = maker.head().unwrap();
    let public = part(pre.tip.slot + 1, vec![bare(&buy), bare(&sell), pay.into()], 2, vec![]);
    let mut env = Env::new(&c.manifest, None, &s.wal(SEQ)).unwrap();
    let made = solana_squared_node::book::assemble(&mut env, pre, &public, &[], false).unwrap();
    assert!(made.results[..2].iter().all(|r| r.as_ref().unwrap()["waits"] == true));
    assert!(made.results[2].is_ok(), "{:?}", made.results[2]);
    s.down(SEQ, false);
    let (before, _) = s.last_lock();
    assert_eq!(before.lane.seq + 1, seq);
    let (batch, proposal) = s.batch_on(&before, seq, &public, true);

    // Hold the requests. Deliver just the one for a peer that can answer it.
    let held = Heard::default();
    let capture = held.clone();
    s.cuts.push(Box::new(move |from, to, m| {
        if from != away || !matches!(m, WireMsg::FetchAdmission { .. }) {
            return false;
        }
        if to == peer {
            capture.borrow_mut().push(m.clone());
        }
        true
    }));
    assert!(s.votes_for(&[2], &batch, Phase::Prevote, &proposal, 3_000).is_empty());
    assert!(!has(&s));
    let msg = held.take().pop().expect("a request before voting");
    assert!(matches!(&msg, WireMsg::FetchAdmission { floor_hex, circuit_hex }
        if *floor_hex == hex::encode(admission.0) && *circuit_hex == hex::encode(admission.1)));
    s.feed(peer, NodeIn::Net { from: away, msg });
    s.until("the requested admission", 3_000, has);
    let votes = s.votes_for(&[2], &batch, Phase::Prevote, &proposal, 3_000);
    assert!(matches!(&votes[..], [v] if v.signed.member == 2));
}

/// Somebody wants to read one order. It has a batch with two orders locked, shows the members the lock without the batch's public part, so that they give nothing yet, and has a second batch locked
/// on it whose sum has those two and one more. No member gives a share of both sums: their difference is the order. And once a member gave for a sum, it votes for no batch that has an order of it, nor
/// one with another order of a note of it, by its own log: a member that is behind has no state that says so.
#[test]
fn of_two_locked_sums_with_one_order_in_both_only_one_is_opened() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 61, 0, None);
    let [mut buyer, mut seller, mut third, mut fourth, mut fifth] = traders(&mut s, [1, 2, 3, 4, 5]);
    let (buy, _) = buyer.offer_with(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80, FlowOrderCrowd::TradeNow);
    let (sell, _) = seller.offer_with(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50, FlowOrderCrowd::TradeNow);
    let (one, _) = third.offer_with(s.sequencer().unwrap(), FlowSide::Buy, SOL, 70, FlowOrderCrowd::TradeNow);
    let (two, _) = fourth.offer_with(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 60, FlowOrderCrowd::TradeNow);
    let (three, _) = fifth.offer_with(s.sequencer().unwrap(), FlowSide::Buy, SOL, 75, FlowOrderCrowd::TradeNow);
    // The same two people with the same notes, in orders that were in no sum.
    let (buy_again, _) = buyer.offer_with(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80, FlowOrderCrowd::TradeNow);
    let (sell_again, _) = seller.offer_with(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50, FlowOrderCrowd::TradeNow);
    let (two_too, _) = fourth.offer_with(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 55, FlowOrderCrowd::TradeNow);
    let slot = s.slot() + 4;
    s.down(SEQ, false);
    let (before, _) = s.last_lock();
    let seq = before.lane.seq + 1;
    assert!(!s.audit.proposals.keys().any(|k| k.0 == seq), "the sequencer proposed batch {seq} itself");
    let sum = |of: &[&MempoolAction]| part(slot, of.iter().map(|a| bare(a)).collect(), of.len() as u32, vec![]);
    let (fewer, more) = (sum(&[&buy, &sell]), sum(&[&buy, &sell, &one]));
    let all = [0u32, 1, 2, 3];
    let said = hears_given(&mut s);

    let (a, proposal) = s.batch_on(&before, seq, &fewer, true);
    let (_, lock_a) = s.locks(&all, &a, &proposal).expect("a lock of the first");
    // The lock without the public part: the members keep it, and give nothing.
    assert!(s.shown(&said, SEQ, &shows(&a, &lock_a, None), 1_000).is_empty());
    let (b, proposal) = s.batch_on(&a, seq + 1, &more, true);
    let (_, lock_b) = s.locks(&all, &b, &proposal).expect("a lock of the second");

    let gave = |s: &mut Sim, b: &BlindBatch, l: &Certificate, p: &PublicPart| s.shown(&said, PeerId::Prover(1), &shows(b, l, Some(p)), 20_000).values().filter(|g| g.0.is_some()).count();
    assert_eq!((gave(&mut s, &b, &lock_b, &more), gave(&mut s, &a, &lock_a, &fewer)), (4, 0));
    // Whoever asks again for what it was given has it again.
    assert_eq!(gave(&mut s, &b, &lock_b, &more), 4);

    // A third batch with an order of the sum that was opened gets no member's vote; one with two orders that were in no sum gets all four.
    assert_eq!(s.prevotes(&b, seq + 2, &sum(&[&sell, &two]), true), 0, "an order of an opened sum was voted for again");
    for with in [vec![&buy_again, &sell_again, &two], vec![&buy_again, &sell_again], vec![&sell_again, &two, &three]] {
        assert_eq!(s.prevotes(&b, seq + 2, &sum(&with), true), 0, "a note of an opened sum was voted for again, in another order");
    }
    // Two orders of one note are no two.
    assert_eq!(s.prevotes(&b, seq + 2, &sum(&[&two, &two_too]), true), 0);
    assert_eq!(s.prevotes(&b, seq + 2, &sum(&[&two, &three]), true), 4);
}

/// What the members owe for Lean `LockOpens`. A batch has two orders to be summed and an envelope to be opened, and nothing of them is open.
///
/// **The vote.** No member votes for a batch whose public part it was not shown, or that names another; for a sum of one order, or of one order twice; for a batch that says something of it is open
/// already; or for an envelope under a ticket that the batch does not have. Three members of four then vote for the good batch and lock it, and the fourth never sees it proposed.
///
/// **The lock.** Before there is one no member gives anything: not for a quorum's prevotes, not for the lock of another batch, and not for another batch of that number under this one's lock. With the lock
/// every member gives its share of the sum and its keys of the ticket to whoever shows it, also the one that did not vote and one that started again from its log before it was asked, and signs the
/// batch's inputs with what it gives. The shares of two members open nothing and those of a quorum open the sum; and whoever asks again, after more of them started again, is given the same.
#[test]
fn the_lock_opens_a_batch_for_whoever_shows_it_and_nothing_does_before() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 71, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let (private_buy, _) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80);
    let (private_sell, _) = seller.offer(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50);
    let (buy, _) = buyer.offer_with(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80, FlowOrderCrowd::TradeNow);
    let (sell, _) = seller.offer_with(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50, FlowOrderCrowd::TradeNow);
    let (third, _) = buyer.offer_with(s.sequencer().unwrap(), FlowSide::Buy, SOL, 70, FlowOrderCrowd::TradeNow);
    let id = s.ask(SEQ, asks_ticket());
    let told = s.told(id).unwrap();
    let pay = serde_json::to_vec(&s.pay(&user(0), recipient(0xA1), SOL, 0)).unwrap();
    let (ticket, sealed) = s.enclose(&told, &pay);
    let slot = s.slot() + 4;
    // The sequencer is gone, and somebody else has the members vote: what they give is the lock's to ask for, and nobody's in particular.
    s.down(SEQ, false);
    let (before, lock_before) = s.last_lock();
    let seq = before.lane.seq + 1;
    assert!(!s.audit.proposals.keys().any(|k| k.0 == seq), "the sequencer proposed batch {seq} itself");

    let public = part(slot, vec![bare(&buy), bare(&sell), sealed.clone().into()], 2, vec![ticket.into()]);
    let other = part(slot, vec![bare(&buy), bare(&third)], 2, vec![]);
    assert_eq!(public.to_bytes(), public.inputs());
    let (asker, voters) = (PeerId::Prover(1), [0u32, 1, 2]);
    let said = hears_given(&mut s);

    // The vote reads the set.
    assert_eq!(s.prevotes(&before, seq, &public, false), 0, "a batch was voted for without its public part");
    let (unnamed, _) = s.batch_on(&before, seq, &other, true);
    let (_, shown_other) = s.batch_on(&before, seq, &public, true);
    let WireMsg::ProposeBlind { public_hex, .. } = shown_other else { unreachable!() };
    let (_, WireMsg::ProposeBlind { lane_hex, batch_wire_hex, availability_wire_hex, .. }) = s.batch_on(&before, seq, &other, true) else { unreachable!() };
    let bent = WireMsg::ProposeBlind { lane_hex, batch_wire_hex, availability_wire_hex, valid_polka_hex: None, public_hex };
    assert!(s.votes_for(&[0, 1, 2, 3], &unnamed, Phase::Prevote, &bent, 3_000).is_empty(), "a batch was voted for with another's public part");
    for (bad, why) in [
        (part(slot, vec![bare(&buy)], 1, vec![]), "a sum of one order"),
        (part(slot, vec![bare(&private_buy), bare(&private_sell)], 2, vec![]), "a sum of two private orders without a third non-public order"),
        (part(slot, vec![bare(&buy), bare(&buy)], 2, vec![]), "one order twice"),
        (PublicPart { flow_shares_hex: vec![vec![0x00].into()], ..public.clone() }, "a sum that is open before the lock"),
        (PublicPart { opened_ggm_hex: vec![vec![0x00].into()], ..public.clone() }, "an envelope that is open before the lock"),
        (part(slot, vec![bare(&buy), bare(&sell)], 2, vec![ticket.into()]), "a ticket without its envelope"),
    ] {
        assert_eq!(s.prevotes(&before, seq, &bad, true), 0, "{why} was voted for");
    }

    let (b, proposal) = s.batch_on(&before, seq, &public, true);
    let (rival, _) = s.batch_on(&before, seq, &other, true);
    let (polka, lock) = s.locks(&voters, &b, &proposal).expect("three members lock the good batch");
    // A quorum prevoted it, and that is no lock: another batch may still be locked at this number. Nor is the lock of the batch before, or this lock for another batch or another public part.
    assert!(s.shown(&said, asker, &shows(&b, &polka, Some(&public)), 3_000).is_empty(), "prevotes opened it");
    assert!(s.shown(&said, asker, &shows(&b, &lock_before, Some(&public)), 3_000).is_empty(), "the lock of the batch before opened it");
    assert!(s.shown(&said, asker, &shows(&rival, &lock, Some(&other)), 3_000).is_empty(), "a batch that is not locked was opened");
    assert!(s.shown(&said, asker, &shows(&b, &lock, Some(&other)), 3_000).is_empty(), "something else than the locked batch has was opened");

    // One that voted starts again before anybody asks it. Then all four give, the one that never saw the batch proposed among them.
    s.down(PeerId::Committee(2), false);
    s.up(PeerId::Committee(2));
    let gave = s.shown(&said, asker, &shows(&b, &lock, Some(&public)), 20_000);
    assert_eq!(gave.keys().copied().collect::<Vec<_>>(), [0, 1, 2, 3], "{gave:?}");
    assert!(gave.values().all(|g| g.0.is_some() && g.1.is_some()), "{gave:?}");

    let shares: Vec<FlowBatchShare> = gave.values().map(|g| FlowBatchShare::from_bytes(&hex::decode(g.0.as_ref().unwrap()).unwrap()).unwrap()).collect();
    assert!(shares.iter().zip(gave.keys()).all(|(x, i)| u32::from(x.seat) == *i && x.log_seq == seq));
    {
        let env = s.nodes[&PeerId::Committee(0)].as_ref().unwrap().env();
        let key = env.pool.as_ref().unwrap().flow_key.as_ref().unwrap();
        let (sum, orders) = solana_squared_node::inputs::sum_of(env, &public).unwrap().expect("a sum");
        assert_eq!(orders.len(), 2);
        // What a maker has that shows the batch to one honest member beside its own is two shares: they open nothing.
        assert!(reconstruct_excess_demand(key, &sum, seq, &shares[..2]).is_err(), "two members opened the sum");
        reconstruct_excess_demand(key, &sum, seq, &shares[1..]).expect("three members open the sum");
        reconstruct_excess_demand(key, &sum, seq, &shares).expect("all four open the sum");
    }
    let columns = columns_of(&told, ticket);
    let releases: Vec<Release> = gave.values().flat_map(|g| tickets::decode_releases(&hex::decode(g.1.as_ref().unwrap()).unwrap()).unwrap()).collect();
    let (t, e) = (tickets::Tickets::of(&c.manifest).unwrap().unwrap(), solana_squared_node::book::envelope_of(&sealed).unwrap());
    assert!(t.open(&e, &tickets::Opening { columns: columns.clone(), releases: releases[..2].to_vec() }).is_err(), "two members opened the envelope");
    assert!(t.open(&e, &tickets::Opening { columns, releases }).unwrap().is_some(), "the envelope holds nothing");

    // Each answer is signed for this batch, with what it gives: the share that a member gave of this batch's sum is its share of no other batch. And each has the member's signature of the batch's
    // inputs, one for this number.
    said.take();
    (0..4).for_each(|i| s.feed(PeerId::Committee(i), NodeIn::Net { from: asker, msg: shows(&b, &lock, Some(&public)) }));
    s.run(3_000);
    let (roster, mut signed) = (c.manifest.member_pubkeys().unwrap(), 0);
    for m in said.take() {
        let WireMsg::TicketReleaseReply { member, release_wire_hex, slot_key_hex, signature_hex, flow_share_hex, tickets_hex, seal_vote_hex, .. } = m else { continue };
        let raw = |x: Option<String>| x.map(|x| hex::decode(x).unwrap());
        let opens = encode_opens(raw(flow_share_hex).as_deref(), raw(tickets_hex).as_deref());
        let signature = hex::decode(signature_hex.unwrap()).unwrap().try_into().unwrap();
        let g = Given { member, release: raw(release_wire_hex), slot_keys: raw(slot_key_hex), opens, signature };
        assert!(g.opens.is_some() && g.signed(&roster, &b) && !g.signed(&roster, &rival) && !Given { opens: None, ..g.clone() }.signed(&roster, &b), "member {member}");
        assert!(seal_vote_hex.is_some(), "member {member} gave without its signature of the batch's inputs");
        signed += 1;
    }
    assert_eq!(signed, 4);

    // Two more start again from their logs, one of them the member that did not vote. Whoever asks is given what was given before, and for the other batch still nothing.
    for i in [1, 3] {
        s.down(PeerId::Committee(i), false);
        s.up(PeerId::Committee(i));
    }
    assert_eq!(s.shown(&said, PeerId::Prover(0), &shows(&b, &lock, Some(&public)), 20_000), gave);
    assert!(s.shown(&said, asker, &shows(&rival, &lock, Some(&other)), 3_000).is_empty());
}

/// A maker of batches gives Alice a ticket, and has a batch locked whose one envelope under that ticket is `pick`'s: of Alice's own and of one that the maker sealed itself with the members'
/// keys of the ticket, which everybody has. How many members give their keys of the ticket to whoever shows them the lock, and whether what they give opens Alice's envelope.
fn given_for(seed: u64, pick: fn(&SingleUseTicketEnvelope, SingleUseTicketEnvelope) -> SingleUseTicketEnvelope) -> (usize, bool) {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, seed, 0, None);
    // Batches before this one, so that the members have a lock to go on from.
    two_traders(&mut s);
    let id = s.ask(SEQ, asks_ticket());
    let told = s.told(id).unwrap();
    let pay = serde_json::to_vec(&s.pay(&user(0), recipient(0xA1), SOL, 0)).unwrap();
    let (ticket, sealed) = s.enclose(&told, &pay);
    let alice = solana_squared_node::book::envelope_of(&sealed).unwrap();
    let t = tickets::Tickets::of(&c.manifest).unwrap().unwrap();
    let columns = columns_of(&told, ticket);
    let setup = Setup::new_single_use(t.slab.seed, t.slab.roots.len()).unwrap();
    let keys = verify_all_ticket_columns(&setup, t.slab.epoch, tickets::SLAB, ticket, t.slab.tickets, &t.slab.roots, &columns).unwrap();
    let (own, _) = seal_single_use_ticket(&setup, t.slab.epoch, tickets::SLAB, ticket, t.slab.threshold as usize, &keys, None, b"the maker's own", &[0xd0; 32]).unwrap();
    let e = pick(&alice, own);
    assert_eq!(tickets::ticket_of(&e), tickets::ticket_of(&alice));
    let item = MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(e.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None };

    let slot = s.slot() + 4;
    s.down(SEQ, false);
    let (before, _) = s.last_lock();
    let public = part(slot, vec![item.into()], 0, vec![ticket.into()]);
    let said = hears_given(&mut s);
    let (b, proposal) = s.batch_on(&before, before.lane.seq + 1, &public, true);
    // Members that read a batch before they vote give such a batch no vote: then nothing is locked, and nothing is given.
    let Ok((_, lock)) = s.locks(&[0, 1, 2], &b, &proposal) else { return (0, false) };
    let gave = s.shown(&said, PeerId::Prover(1), &shows(&b, &lock, Some(&public)), 20_000);
    let given: Vec<&String> = gave.values().filter_map(|g| g.1.as_ref()).collect();
    let releases = given.iter().flat_map(|k| tickets::decode_releases(&hex::decode(k).unwrap()).unwrap()).collect();
    (given.len(), t.open(&alice, &tickets::Opening { columns, releases }).is_ok_and(|held| held.is_some()))
}

/// **The keys of a ticket are given for its owner's envelope and for no other** (Lean `TicketLease.opened_holds_the_owners_envelope`, `unsealed_envelope_stays_sealed`). A member's key of a
/// ticket opens every envelope under it. So a maker of batches that gave Alice a ticket could seal an envelope of its own under the same one, have that locked, and read Alice's with the keys
/// that the members give for its own, a batch before it had to say anything of hers. For Alice's envelope every member gives its key to whoever shows the lock, and the keys open it. For the
/// maker's own, bare or with the lease and the signature of Alice's put on it, a quorum's lock is no reason: no member gives a key, and hers stays shut.
#[test]
fn the_keys_of_a_ticket_are_given_for_its_owners_envelope_and_no_other() {
    assert_eq!(given_for(81, |alice, _| alice.clone()), (4, true), "the owner's own envelope");
    assert_eq!(given_for(82, |_, own| own), (0, false), "the maker's envelope under the owner's ticket");
    assert_eq!(given_for(83, |alice, own| SingleUseTicketEnvelope { owned: alice.owned.clone(), ..own }), (0, false), "the maker's envelope with the owner's lease and signature");
}

/// The sequencer starts again and has lost the members' keys of a ticket, and one member is away. The envelope is in no batch before that member's key is there: a batch that is locked with it has to open.
#[test]
fn an_envelope_waits_for_the_key_that_opens_it() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 31, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    let alice = user(0);
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA1), SOL, 0)).unwrap();
    let (ticket, sealed) = s.envelope(&pay);
    s.down(PeerId::Committee(2), false);
    s.down(SEQ, false);
    s.up(SEQ);
    s.until("the sequencer is back", 60_000, |s| s.open().is_some());
    let id = s.submit(sealed.clone());
    let id2 = s.submit(s.pay(&user(1), recipient(0xA2), SOL, 0));
    // Nobody else waits for it.
    s.told(id2).unwrap();
    assert!(s.audit.tickets.is_empty() && !s.replies.contains_key(&id));
    s.up(PeerId::Committee(2));
    // It was signed for a slot, so whether it still pays is the batch's to say: it is opened.
    let told = s.told(id);
    assert!(told.is_ok() || !told.as_ref().unwrap_err().contains("ticket"), "ticket {ticket}: {told:?}");
    assert!(s.audit.tickets.len() >= 3);
}

/// What the state says of the slabs of tickets after the manifest's: each with its epoch, and whether every member has registered it.
fn slabs(s: &Sim) -> Vec<(u64, bool)> {
    let v = s.sequencer().unwrap().status();
    let one = |x: &Value| (x["epoch"].as_str().unwrap().parse().unwrap(), x["registered"] == 4);
    v["ticket_slabs"]["slabs"].as_array().unwrap().iter().map(one).collect()
}

/// An envelope that pays from `u`, sealed and sent. The ticket, and the request.
fn sends_sealed(s: &mut Sim, u: usize) -> (Value, u64) {
    let id = s.ask(SEQ, asks_ticket());
    let v = s.told(id).unwrap();
    let pay = serde_json::to_vec(&s.pay(&user(u), recipient(0xB0 + u as u8), SOL, 0)).unwrap();
    let (_, sealed) = s.enclose(&v, &pay);
    let id = s.submit(sealed);
    (v, id)
}

/// Pay until the epoch `epoch` runs, and its committee has the vault.
fn comes_to(s: &mut Sim, c: &Cluster, epoch: u64) {
    while s.sequencer().and_then(|q| q.head()).is_none_or(|h| c.manifest.shares().epoch_of(h.seq) < epoch) {
        s.until("the draft of a batch", 120_000, |s| s.open().is_some());
        let id = s.submit(s.pay(&user(10), recipient(0xC0), SOL, 0));
        s.told(id).unwrap();
    }
    // The members erase the secret of the epoch before when L1 has settled its last batch.
    s.until("the hand-over on L1", 120_000, |s| s.open().is_some() && s.vault().roster.to_handoff().unwrap().epoch == epoch);
}

/// An envelope in a locked batch is opened while a quorum is up, in every epoch, whoever was started again in between. Two committees hand over; after each, members start again from their logs and
/// what is on their disks, and then another one is away.
#[test]
fn envelopes_open_in_every_epoch_whoever_starts_again() {
    let c = cluster_with((4, 1), |o| (o.first_epoch, o.max_seqs) = (Some(3), 6), |_| ());
    let mut s = Sim::new(&c, 41, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    // A ticket of the first epoch that nobody uses in it.
    let id = s.ask(SEQ, asks_ticket());
    let unused = s.told(id).unwrap();
    for epoch in 1..=2u64 {
        comes_to(&mut s, &c, epoch);
        assert!(slabs(&s).contains(&(epoch, true)), "{:?}", slabs(&s));
        for i in 0..2 {
            s.down(PeerId::Committee(i), i == 0);
        }
        s.run(1_000);
        (0..2).for_each(|i| s.up(PeerId::Committee(i)));
        if epoch == 2 {
            // The sequencer has none of the members' keys any more.
            s.down(SEQ, false);
            s.up(SEQ);
            s.until("the sequencer is back", 60_000, |s| s.open().is_some());
        }
        s.run(5_000);
        s.down(PeerId::Committee(2), false);
        let before = s.audit.tickets.len();
        let (v, id) = sends_sealed(&mut s, epoch as usize);
        assert_eq!((&v["slab"]["epoch"], v["slab"]["slab"].as_u64()), (&json!(epoch.to_string()), Some(epoch)));
        assert_eq!(s.told(id).unwrap(), json!({ "opened": true, "ticket_j": v["ticket"] }));
        let gave: BTreeSet<u32> = s.audit.tickets[before..].iter().map(|x| x.0).collect();
        assert_eq!(gave, BTreeSet::from([0, 1, 3]));
        assert_eq!(s.account(&user(epoch as usize)).nonce, 1);
        s.up(PeerId::Committee(2));
    }
    // The epoch of a ticket is over: its owner is told, and no member gives a key of it.
    let given = s.audit.tickets.len();
    let pay = serde_json::to_vec(&s.pay(&user(5), recipient(0xB5), SOL, 0)).unwrap();
    let (_, late) = s.enclose(&unused, &pay);
    let id = s.submit(late);
    assert!(s.told(id).unwrap_err().contains("which is over"));
    assert_eq!(s.audit.tickets.len(), given);
    let last = s.sequencer().unwrap().head().unwrap().seq;
    s.until("L1 has settled all of it", 240_000, |s| s.vault().seq >= last);
}

/// The slabs of tickets after the manifest's, as the state has them: each with its epoch, the seats that registered it, and whether tickets are given of it.
fn slabs_of(s: &Sim) -> Vec<(u64, Vec<u64>, bool)> {
    let v = s.sequencer().unwrap().status();
    let one = |x: &Value| (x["epoch"].as_str().unwrap().parse().unwrap(), x["seats"].as_array().unwrap().iter().map(|i| i.as_u64().unwrap()).collect(), x["made"] == true);
    v["ticket_slabs"]["slabs"].as_array().unwrap().iter().map(one).collect()
}

/// A ticket of the sequencer's, with how often it had none before: the members' keys of a slab may be on their way. It has one within a minute.
fn ticket(s: &mut Sim) -> (Value, u32) {
    for refused in 0..120 {
        let id = s.ask(SEQ, asks_ticket());
        match s.told(id) {
            Ok(v) => return (v, refused),
            Err(e) => assert!(e.contains("until they have") || e.contains("just registered") || e.contains("ask again"), "{e}"),
        }
        s.run(500);
    }
    panic!("no ticket in a minute: {}", s.sequencer().unwrap().status()["ticket_slabs"]);
}

/// An envelope that pays from `u`, sealed under a ticket and sent: what the sequencer said of the ticket, the members that gave their keys of it, and whether the payment was made.
fn pays_sealed(s: &mut Sim, u: usize) -> (Value, BTreeSet<u32>, bool) {
    let (v, _) = ticket(s);
    let (gave, paid) = pays_under(s, &v, u);
    (v, gave, paid)
}

/// The same under the ticket that the sequencer gave in its answer `v`.
fn pays_under(s: &mut Sim, v: &Value, u: usize) -> (BTreeSet<u32>, bool) {
    let (before, nonce) = (s.audit.tickets.len(), s.account(&user(u)).nonce);
    let pay = serde_json::to_vec(&s.pay(&user(u), recipient(0xB0 + u as u8), SOL, 0)).unwrap();
    let (_, sealed) = s.enclose(v, &pay);
    let id = s.submit(sealed);
    assert_eq!(s.told(id).unwrap(), json!({ "opened": true, "ticket_j": v["ticket"] }));
    let gave = s.audit.tickets[before..].iter().map(|x| x.0).collect();
    (gave, s.account(&user(u)).nonce == nonce + 1)
}

/// The seats that the further tickets of the manifest's slab are without, by the state.
fn first_without(s: &Sim) -> Value {
    s.sequencer().unwrap().status()["ticket_slabs"]["first_without"].clone()
}

/// A member goes away inside an epoch. The sequencer has the members' keys of its next 32 tickets, and those are given. Whoever asks for one more waits for the member, and is told so after a minute;
/// `/status` says for whom from the first moment. All that needs no ticket goes on. What was sealed before is opened by the three that are there, and when the member is back tickets are given again,
/// sealed to all four. Of four members none is dropped: three open an envelope, and one of the three that would be left may lie ([`solana_squared_node::tickets::bears`]).
#[test]
fn a_member_that_goes_away_inside_an_epoch_keeps_tickets_waiting_and_nothing_else() {
    let c = cluster_with((4, 1), |o| o.tickets = 256, |_| ());
    let mut s = Sim::new(&c, 59, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    let (early, _) = ticket(&mut s);
    s.run(5_000);
    s.down(PeerId::Committee(2), false);
    let all: Vec<Value> = (0..32).map(|_| ticket(&mut s).0).collect();
    let keys = |v: &Value| v["columns"].as_array().unwrap().iter().map(|k| k["member"].as_u64().unwrap()).collect::<Vec<_>>();
    assert!(all.iter().chain([&early]).all(|v| keys(v) == [0, 1, 2, 3]));
    let id = s.ask(SEQ, asks_ticket());
    s.run(5_000);
    let waits = s.sequencer().unwrap().status()["tickets_wait"].clone();
    assert_eq!((&waits["asked"], &waits["members"]), (&json!(1), &json!([2])), "{waits}");
    assert_eq!(pays_under(&mut s, &early, 2), (BTreeSet::from([0, 1, 3]), true));
    let pays = s.submit(s.pay(&user(1), recipient(0xA1), SOL, 0));
    s.told(pays).unwrap();
    s.until("a word about the ticket", 60_000, |s| s.replies.contains_key(&id));
    let told = s.replies[&id].clone().unwrap_err();
    assert!(told.contains("members [2] have not sent their keys"), "{told}");
    s.up(PeerId::Committee(2));
    let (v, gave, paid) = pays_sealed(&mut s, 3);
    assert!(keys(&v) == [0, 1, 2, 3] && gave.len() >= 3 && paid, "{} {gave:?}", v["slab"]);
    assert_eq!(first_without(&s), json!([]));
}

/// A member's keys do not reach the sequencer, and reach the other members. The sequencer asks them: they have the member's key, or ask for it and are given it, and pass it on. So
/// the tickets are sealed to all four, and nothing drops a member that answers the others.
#[test]
fn a_member_that_answers_the_others_is_not_dropped() {
    let c = cluster_with((4, 1), |o| o.tickets = 256, |_| ());
    let mut s = Sim::new(&c, 61, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    s.run(5_000);
    s.cuts.push(Box::new(|from, to, m| from == PeerId::Committee(2) && to == SEQ && matches!(m, WireMsg::TicketColumn { .. })));
    let all: Vec<Value> = (0..36).map(|_| ticket(&mut s).0).collect();
    assert!(all.iter().all(|v| v["columns"].as_array().unwrap().len() == 4), "a ticket without a member's key");
    assert_eq!(first_without(&s), json!([]));
    let (gave, paid) = pays_under(&mut s, &all[35], 1);
    assert!(gave.len() >= 3 && paid, "{gave:?}");
}

/// What a batch's maker says of a member's keys alone drops nobody, and stops nothing: the members vote for the batch as for any other, since its word is nothing without theirs
/// ([`solana_squared_node::book::PublicPart::silent_words`]).
#[test]
fn a_makers_word_alone_drops_nobody_and_stops_nothing() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 67, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    // A batch that the members locked, for the next to stand on.
    let id = s.submit(s.pay(&user(0), recipient(0xA1), SOL, 0));
    s.told(id).unwrap();
    let slot = s.slot() + 4;
    s.down(SEQ, false);
    let (before, _) = s.last_lock();
    let says = PublicPart { slot, tickets_without: Some((tickets::SLAB, 200, 1)), silent_words: vec![(0, vec![7; 64].into()), (2, Default::default()), (9, vec![7; 64].into())], ..PublicPart::default() };
    assert_eq!(s.prevotes(&before, before.lane.seq + 1, &says, true), 4);
}

/// Epochs of twelve batches after a first of three: the members register the first slab of an epoch from the fifth batch of the one before.
fn long_epochs() -> Arc<Cluster> {
    cluster_with((4, 1), |o| (o.first_epoch, o.max_seqs) = (Some(3), 12), |_| ())
}

/// The second epoch runs, and member 0 has gone away in it before anybody registered a slab of the third.
fn member_0_goes_away(s: &mut Sim, c: &Cluster) {
    s.until("a first batch", 30_000, |s| s.open().is_some());
    comes_to(s, c, 1);
    let seq = s.sequencer().unwrap().head().unwrap().seq;
    assert!(seq < 7 && slabs_of(s).iter().all(|x| x.0 < 2), "batch {seq}: {:?}", slabs_of(s));
    s.down(PeerId::Committee(0), false);
}

/// Run 21 of the rehearsal. One member of four goes away before the others register the next epoch's tickets, and stays away over two hand-overs. In every epoch the slab is made of the three
/// that are there, an envelope is sealed to them, the three open it, and what it holds is paid: nobody waits for the fourth. Before, a slab needed every member's keys, and from the hand-over on
/// the sequencer had no ticket to give.
#[test]
fn envelopes_are_sealed_and_opened_in_every_epoch_while_a_member_is_away() {
    let c = long_epochs();
    let mut s = Sim::new(&c, 47, 0, None);
    member_0_goes_away(&mut s, &c);
    // The slab of the epoch that runs has all four, who registered it when all were up: three of them open what is sealed under it.
    let (v, gave, paid) = pays_sealed(&mut s, 1);
    assert_eq!((v["slab"]["epoch"].as_str(), v["columns"].as_array().unwrap().len(), gave, paid), (Some("1"), 4, BTreeSet::from([1, 2, 3]), true));
    for epoch in 2..=3u64 {
        comes_to(&mut s, &c, epoch);
        // Its first slab is made of the three: when the epoch begins, where they registered it some batches before, and a few batches later where they did not.
        s.until("the slab of the epoch is made", 120_000, |s| slabs_of(s).iter().any(|x| x.0 == epoch && x.2));
        let made: Vec<_> = slabs_of(&s).into_iter().filter(|x| x.0 == epoch).collect();
        assert_eq!(made, [(epoch, vec![1, 2, 3], true)]);
        let (v, refused) = ticket(&mut s);
        println!("epoch {epoch}: a ticket of slab {} at batch {}, after {refused} refusals", v["slab"]["slab"], s.sequencer().unwrap().head().unwrap().seq);
        assert_eq!((v["slab"]["epoch"].as_str(), v["slab"]["threshold"].as_u64()), (Some(epoch.to_string().as_str()), Some(3)));
        // Whoever seals is told so: the seat without keys has no root, and there are three keys to seal to.
        assert_eq!((v["slab"]["roots"][0].as_str(), v["columns"].as_array().unwrap().len()), (Some(hex::encode([0; 32]).as_str()), 3));
        let (v, gave, paid) = pays_sealed(&mut s, epoch as usize);
        assert_eq!((v["slab"]["epoch"].as_str(), gave, paid), (Some(epoch.to_string().as_str()), BTreeSet::from([1, 2, 3]), true));
    }
    let last = s.sequencer().unwrap().head().unwrap().seq;
    s.until("L1 has settled all of it", 240_000, |s| s.vault().seq >= last);
}

/// Two members are away, one after the other. Member 0 is away while the others register an epoch's tickets, so the slab is made of members 1, 2 and 3, and all three are needed to open what
/// is sealed under it. Member 0 comes back and begins another slab, which all four register, and tickets are given of that at once. Then member 1 goes away: members 0, 2 and 3 are a
/// quorum, and they open what is sealed from then on. Without the later slab they could not: member 0 has no key of the first.
#[test]
fn a_member_that_is_back_begins_a_slab_that_opens_when_another_is_away() {
    let c = long_epochs();
    let mut s = Sim::new(&c, 53, 0, None);
    member_0_goes_away(&mut s, &c);
    comes_to(&mut s, &c, 2);
    s.until("the slab of the epoch is made", 120_000, |s| slabs_of(s).iter().any(|x| x.0 == 2 && x.2));
    assert_eq!(slabs_of(&s).into_iter().filter(|x| x.0 == 2).collect::<Vec<_>>(), [(2, vec![1, 2, 3], true)]);
    let (first, gave, paid) = pays_sealed(&mut s, 1);
    assert_eq!((gave, paid), (BTreeSet::from([1, 2, 3]), true));

    s.up(PeerId::Committee(0));
    s.until("the slab that member 0 began is made", 240_000, |s| slabs_of(s).iter().filter(|x| x.0 == 2).count() == 2 && slabs_of(s).iter().all(|x| x.2));
    assert_eq!(slabs_of(&s).into_iter().filter(|x| x.0 == 2).map(|x| x.1).collect::<Vec<_>>(), [vec![1, 2, 3], vec![0, 1, 2, 3]]);
    // The sequencer has the members' keys of the next tickets before anybody asks, and they are of the later slab.
    s.run(5_000);
    s.down(PeerId::Committee(1), false);
    let (v, gave, paid) = pays_sealed(&mut s, 2);
    assert!(v["slab"]["slab"].as_u64() > first["slab"]["slab"].as_u64() && v["slab"]["epoch"] == "2", "{}", v["slab"]);
    assert_eq!((v["columns"].as_array().unwrap().len(), gave, paid), (4, BTreeSet::from([0, 2, 3]), true));
    let last = s.sequencer().unwrap().head().unwrap().seq;
    s.until("L1 has settled all of it", 240_000, |s| s.vault().seq >= last);
}

/// Three quarters of a slab are given and nobody has sealed anything: the next batch says so, the members register another, and there are tickets as long as anybody asks. A restart gives none twice.
#[test]
fn tickets_do_not_run_out_within_an_epoch() {
    let c = cluster_with((4, 1), |o| (o.tickets, o.max_seqs) = (32, 192), |_| ());
    let mut s = Sim::new(&c, 43, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    let (mut had, mut refused) = (BTreeSet::new(), 0);
    while had.len() < 40 {
        assert!(refused < 200, "{} tickets, and then none: {}", had.len(), s.sequencer().unwrap().status()["ticket_slabs"]);
        let id = s.ask(SEQ, asks_ticket());
        match s.told(id) {
            Ok(v) => assert!(had.insert((v["slab"]["slab"].as_u64().unwrap(), v["ticket"].as_u64().unwrap()))),
            Err(e) => {
                assert!(e.contains("until the members") || e.contains("until they have") || e.contains("just registered"), "{e}");
                refused += 1;
                s.run(1_000);
            }
        }
        if had.len() == 20 && refused == 0 {
            s.down(SEQ, false);
            s.up(SEQ);
            s.until("the sequencer is back", 60_000, |s| s.open().is_some());
        }
    }
    assert!(had.iter().any(|t| t.0 == 1));
    let (v, id) = sends_sealed(&mut s, 3);
    assert_eq!(s.told(id).unwrap()["opened"], true);
    println!("{} tickets of {} slabs, {refused} times none, the last {}", had.len(), slabs(&s).len() + 1, v["ticket"]);
}

/// A committee of 28 seats has no signatures that L1 could check for the inputs of its batches. Its members seal them with the one-time hash keys that they registered with their other keys of the
/// epoch, and one proof carries the quorum's. So envelopes open in the first epoch, and in the next one under keys that the members made themselves, with a seat away in both. The sequencer has that
/// seat's keys of its next tickets: of an epoch's first ones it does when the seat was up since that began.
#[test]
fn a_committee_past_27_seats_seals_under_the_keys_of_each_epoch() {
    let c = cluster_with((28, 9), |o| (o.first_epoch, o.max_seqs, o.ticket_bits, o.max_rounds) = (Some(3), 4, 0, 2), |_| ());
    let mut s = Sim::new(&c, 47, 0, None);
    s.until("a first batch", 60_000, |s| s.open().is_some());
    s.run(5_000);
    s.down(PeerId::Committee(27), false);
    for epoch in 0..=1u64 {
        if epoch > 0 {
            comes_to(&mut s, &c, epoch);
            s.up(PeerId::Committee(27));
            s.run(5_000);
            s.down(PeerId::Committee(27), false);
        }
        let (v, gave, paid) = pays_sealed(&mut s, epoch as usize);
        assert_eq!(v["slab"]["epoch"], json!(epoch.to_string()));
        assert!(paid && gave.len() >= 19 && !gave.contains(&27), "epoch {epoch}: {gave:?}");
    }
}

/// Thirteen seats have pads for the sums of a set number of batches, which were dealt with the key: here for three. Two private orders that come later are in no sum, for no member could give a share of it, and
/// a locked batch that nobody opens would be the last. Their owners hear so, and the network goes on.
#[test]
fn orders_after_the_last_pad_stop_nothing() {
    let c = cluster_with((13, 4), |o| (o.first_epoch, o.max_seqs, o.ticket_bits, o.max_rounds, o.tickets) = (Some(3), 32, 0, 2, 0), |_| ());
    let mut s = Sim::new(&c, 53, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    comes_to(&mut s, &c, 1);
    let gives = [buyer.largest(NATIVE), seller.largest(usd(s.sequencer().unwrap()))];
    let (buy, _, _) = buyer.offer_of(s.sequencer().unwrap(), FlowSide::Buy, &gives[0], SOL, 80, 1_000);
    let (sell, _, _) = seller.offer_of(s.sequencer().unwrap(), FlowSide::Sell, &gives[1], 200_000_000, 50, 1_000);
    let ids = [buy, sell].map(|a| s.submit(a));
    s.run(20_000);
    let heard = ids.map(|i| s.replies.get(&i).cloned());
    println!("the owners heard {heard:?}");
    let id = s.submit(s.pay(&user(10), recipient(0xC1), SOL, 0));
    s.until("a payment after them", 120_000, |s| s.replies.contains_key(&id));
    assert!(s.told(id).is_ok());
    assert!(heard.iter().all(|r| matches!(r, Some(Err(e)) if e.contains("no private order any more"))), "{heard:?}");
}
