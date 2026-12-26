// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders that nobody reads and envelopes that nobody opens before a quorum sealed the batch they are in: a sequencer and four members, each with its log, on L1's program.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test -p solana-squared-node --test chaos_netsim sealed:: -- --nocapture

use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::{FlowBatchShare, FlowSide, reconstruct_excess_demand};
use panzk_zkvm::solana_squared::shielded_amm as amm;
use panzk_zkvm::solana_squared::slot_encrypt::{Setup, SingleUseTicketColumn, SingleUseTicketEnvelope, seal_single_use_ticket, verify_all_ticket_columns};
use solana_squared_node::anchor::{AnchorVote, SealWire, batch_seal};
use solana_squared_node::book::{PublicItem, PublicPart, intent_of};
use solana_squared_node::slots::{Given, encode_opens};
use solana_squared_node::tickets;
use solana_squared_node::wire::ShieldedRecordWire;

use super::trader::{Trader, asks_ticket, envelope, usd};
use super::*;

impl Sim {
    fn told(&mut self, id: u64) -> Result<Value, String> {
        self.until("an answer", 60_000, |s| s.replies.contains_key(&id));
        self.replies[&id].clone()
    }

    /// Whether member `i` signs inputs that are bent so.
    fn seals(&mut self, i: u32, seq: u64, p: &PublicPart) -> bool {
        let of = |s: &Self| s.audit.sealed.iter().filter(|v| **v == (i, seq)).count();
        let before = of(self);
        self.feed(PeerId::Committee(i), NodeIn::Net { from: SEQ, msg: WireMsg::ProposeAnchor { seq, inputs_hex: hex::encode(p.inputs()).into(), won_hex: None } });
        of(self) > before
    }

    /// Every member signs these inputs, and `said` hears it. What shows them that a quorum did.
    fn all_seal(&mut self, said: &Heard, seq: u64, p: &PublicPart) -> WireMsg {
        said.take();
        (0..4).for_each(|i| drop(self.seals(i, seq, p)));
        // The proofs of the orders are checked beside, and the signature comes after.
        self.until("every member has signed", 20_000, |s| (0..4).all(|i| s.audit.sealed.contains(&(i, seq))));
        let votes = said.take();
        let signers = votes.iter().filter_map(|m| {
            let WireMsg::CastAnchorVote { seq: n, vote_wire_hex } = m else { return None };
            match AnchorVote::from_bytes(&hex::decode(vote_wire_hex).unwrap()).unwrap() {
                AnchorVote::Ed25519 { seat, voter_pk, sig } if *n == seq => Some((seat, (hex::encode(voter_pk), hex::encode(sig)))),
                _ => None,
            }
        });
        // Each seat once and in their order, whichever answered first.
        let signers = signers.collect::<BTreeMap<_, _>>().into_iter().map(|(seat, (key, sig))| (seat, key, sig)).collect();
        let named = batch_seal(&self.c.manifest.handoff().unwrap().instance, seq, &p.inputs()).unwrap();
        WireMsg::AnchorSealed { seq, named_hex: hex::encode(named.to_bytes()), seal: SealWire::Ed25519 { signers } }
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

/// What the members say from here on when they seal and open.
fn hears(s: &mut Sim) -> Heard {
    let said = Heard::default();
    let to = said.clone();
    s.cuts.push(Box::new(move |_, _, m| {
        if matches!(m, WireMsg::CastAnchorVote { .. } | WireMsg::AnchorOpened { .. }) {
            to.borrow_mut().push(m.clone());
        }
        false
    }));
    said
}

/// An order without what its keeper alone is given, as the members see it.
fn bare(a: &MempoolAction) -> PublicItem {
    let mut a = a.clone();
    let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut a else { panic!("an order") };
    *keeper_cap_hex = None;
    PublicItem::from(a)
}

/// Two traders cross without anybody opening one order: a quorum seals the batch's inputs, each member gives its share of the sum that it made itself, and the keeper pays both in that batch with notes
/// that they spend after. An envelope is opened in the batch that a quorum sealed it in, and its ticket opens nothing more, though every node starts again from its log.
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

    // One order alone is opened by nobody: its sum would say what it is.
    let (buy, buy_cap) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80);
    let first = s.submit(buy.clone());
    assert_eq!(s.told(first).unwrap()["waits"], true);
    assert!(s.audit.shares.is_empty());

    let (sell, sell_cap) = seller.offer(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50);
    let second = s.submit(sell.clone());
    let sold = s.told(second).unwrap();
    assert!(sold["money"].is_string(), "{sold}");
    let cleared = s.sequencer().unwrap().head().unwrap().cleared.clone().expect("a clearing");
    assert_eq!((cleared.filled, cleared.flow_curve.as_ref().unwrap().order_count), (2, 2));
    assert!(cleared.flow_curve.unwrap().matched_lots > 0);
    // More than two thirds gave a share, each one of that batch and no other, after a quorum had sealed it.
    let gave: BTreeSet<u32> = s.audit.shares.iter().map(|x| x.0).collect();
    assert!(gave.len() >= 3 && s.audit.shares.iter().all(|x| x.1 == cleared.seq), "{:?}", s.audit.shares);
    // A node here sees the time at its ticks alone, which are 50 ms apart. So this says that nothing was sent twice, and is no measurement.
    let took = s.sequencer().unwrap().status()["inputs"]["last_ms"].as_u64().unwrap();
    assert!(took < 150, "{took} ms");
    // What reads an order went to the keeper and to nobody else.
    for cap in [&buy_cap, &sell_cap] {
        assert!(!s.audit.words.iter().any(|w| w.contains(&hex::encode(cap.to_bytes()))));
    }

    // Each was paid two notes in that batch, and spends them as any other.
    let had = [buyer.notes.len(), seller.notes.len()];
    buyer.look(s.sequencer().unwrap(), s.last_notes());
    seller.look(s.sequencer().unwrap(), s.last_notes());
    assert!(buyer.notes.len() >= had[0] + 2 && seller.notes.len() >= had[1] + 2);
    let goods = *buyer.notes[had[0]..].iter().find(|o| o.note.asset_id == amm::note_asset(usd(s.sequencer().unwrap())) && o.note.amount > 0).expect("what it bought");
    let money = *seller.notes[had[1]..].iter().find(|o| o.note.asset_id == amm::note_asset(NATIVE) && o.note.amount > 0).expect("what it was paid");
    let spends = [buyer.renew(s.sequencer().unwrap(), &goods), seller.renew(s.sequencer().unwrap(), &money)].map(|a| s.submit(a));
    for id in spends {
        s.told(id).unwrap();
    }

    // A sequencer that wants to read an order asks for its sum with nothing, or for another sum that it is in too. No member signs either.
    let ahead = s.sequencer().unwrap().head().unwrap().seq + 3;
    let (other, _) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 70);
    let of = |items: Vec<PublicItem>, flow_items: Vec<u32>| PublicPart { slot: 1, items, flow_items, ..PublicPart::default() };
    for i in members.clone() {
        assert!(!s.seals(i, ahead, &of(vec![bare(&other)], vec![0])), "a sum of one");
        assert!(!s.seals(i, ahead, &of(vec![bare(&other), bare(&other)], vec![0, 1])), "one order twice");
        assert!(!s.seals(i, ahead, &of(vec![bare(&other), bare(&buy)], vec![0, 1])), "an order of an earlier sum");
    }
    assert!(intent_of(&buy).is_some());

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
    let given = s.audit.tickets.len();
    let id = s.submit(sealed.clone());
    assert!(s.told(id).unwrap_err().contains("was used"));
    let ahead = s.sequencer().unwrap().head().unwrap().seq + 3;
    for i in members.clone() {
        let again = PublicPart { slot: 1, items: vec![sealed.clone().into()], open_tickets: vec![ticket.into()], ..PublicPart::default() };
        assert!(!s.seals(i, ahead, &again), "a ticket whose keys member {i} gave before");
        assert!(!s.seals(i, ahead, &of(vec![bare(&other), bare(&buy)], vec![0, 1])), "an order of a sum before the restart");
    }
    assert_eq!(s.audit.tickets.len(), given);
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

/// A member that does not answer, and a sequencer that goes down when the members have sealed and before anybody has a batch: what was sent goes on without either.
#[test]
fn a_sequencer_that_dies_with_a_seal_goes_on_without_it() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 11, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    s.down(PeerId::Committee(3), false);
    let alice = user(0);
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA1), SOL, 0)).unwrap();
    s.up(PeerId::Committee(3));
    let (_, sealed) = s.envelope(&pay);
    s.down(PeerId::Committee(3), false);
    // Nothing that the members open arrives.
    s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::AnchorOpened { .. })));
    let seq = s.open().unwrap();
    s.submit(sealed.clone());
    s.until("the members have opened it", 20_000, |s| s.audit.tickets.len() >= 3);
    s.down(SEQ, true);
    s.cuts.clear();
    s.up(SEQ);
    // The keys are out, so nobody seals to that ticket any more: its sender is told, and is not kept waiting.
    let id = s.submit(sealed);
    assert!(s.told(id).unwrap_err().contains("was used"));
    // The batch of the number that was sealed is made all the same.
    let id = s.submit(s.pay(&alice, recipient(0xA3), SOL, 0));
    s.told(id).unwrap();
    assert!(s.receipt(id).unwrap().seq == seq);
    s.until("it settles", 120_000, |s| s.vault().seq > seq);
}

/// Two traders with notes of the faucet's, and a first batch.
fn two_traders(s: &mut Sim) -> [Trader; 2] {
    s.until("a first batch", 30_000, |s| s.open().is_some());
    let mut all = [Trader::new(1), Trader::new(2)];
    let ids = all.each_mut().map(|t| s.submit(MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) }));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    all.iter_mut().for_each(|t| t.look(s.sequencer().unwrap(), s.last_notes()));
    all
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
    let (buy, _, _) = buyer.offer_of(s.sequencer().unwrap(), FlowSide::Buy, &gives, SOL, 80, 1_000);
    let id = s.submit(buy.clone());
    assert_eq!(s.told(id).unwrap()["waits"], true);
    s.down(SEQ, false);
    s.up(SEQ);
    s.until("the sequencer is back", 60_000, |s| s.open().is_some());
    slow_members(&mut s, 2_500);
    let gives = seller.largest(usd(s.sequencer().unwrap()));
    let (sell, _, _) = seller.offer_of(s.sequencer().unwrap(), FlowSide::Sell, &gives, 200_000_000, 50, 1_000);
    let id = s.submit(sell);
    s.until("an answer", 120_000, |s| s.replies.contains_key(&id));
    // Where the first seal took longer than it had, the answer is that the order waits, and the next batch has both.
    s.until("both are paid", 120_000, |s| s.sequencer().unwrap().head().unwrap().cleared.as_ref().is_some_and(|c| c.filled == 2));
    // Wallets read the state that is certified, which slow members take their time for.
    let seq = s.sequencer().unwrap().head().unwrap().seq;
    s.until("it is certified", 120_000, |s| s.vault().seq >= seq);
    assert_eq!(in_window(&mut s, &buy), None);
}

/// A quorum seals two orders and an envelope, and nothing that opens them ever arrives. The batches go on, each owner is told, and what they send anew is in a batch.
#[test]
fn what_is_sealed_and_never_opened_is_told_to_its_owner() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 29, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let gives = buyer.largest(NATIVE);
    let (buy, _, _) = buyer.offer_of(s.sequencer().unwrap(), FlowSide::Buy, &gives, SOL, 80, 1_000);
    let id = s.submit(buy.clone());
    assert_eq!((s.told(id).unwrap()["waits"].clone(), in_window(&mut s, &buy)), (json!(true), Some(false)));

    let alice = user(0);
    let before = s.account(&alice);
    let pay = serde_json::to_vec(&s.pay(&alice, recipient(0xA1), SOL, 0)).unwrap();
    let (_, sealed) = s.envelope(&pay);
    s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::AnchorOpened { .. })));
    let from = seller.largest(usd(s.sequencer().unwrap()));
    let (sell, _, _) = seller.offer_of(s.sequencer().unwrap(), FlowSide::Sell, &from, 200_000_000, 50, 1_000);
    let ids = [s.submit(sell), s.submit(sealed)];
    let since = s.now;
    let why = ids.map(|id| s.told(id).unwrap_err());
    assert!(why[0].contains("in a sum that was opened") && why[1].contains("another ticket"), "{why:?}");
    // A quorum's seal is not given up for a member that is slow.
    assert!(s.now - since >= 30_000, "{} ms", s.now - since);
    assert_eq!(s.account(&alice).nonce, before.nonce);
    s.until("the owner of the first is told", 60_000, |s| s.alerts.iter().any(|a| a.1 == "inputs_not_opened") && s.open().is_some());
    s.run(TICK);
    assert_eq!(in_window(&mut s, &buy), Some(true));

    s.cuts.clear();
    let ids = [buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80).0, seller.offer(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50).0].map(|a| s.submit(a));
    let told = ids.map(|id| s.told(id).unwrap());
    assert!(told.iter().any(|t| t["money"].is_string()), "{told:?}");
}

/// A member signs a batch's inputs and is never heard of again. Those that are left open the orders and the envelope at once: nothing waits for the one that is gone.
#[test]
fn a_member_that_is_silent_after_it_sealed_holds_up_nothing() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 53, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let (buy, _) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80);
    let id = s.submit(buy);
    assert_eq!(s.told(id).unwrap()["waits"], true);
    let pay = serde_json::to_vec(&s.pay(&user(0), recipient(0xA1), SOL, 0)).unwrap();
    let (_, sealed) = s.envelope(&pay);
    let silent = PeerId::Committee(0);
    s.cuts.push(Box::new(move |from, _, m| from == silent && !matches!(m, WireMsg::CastAnchorVote { .. })));
    let (sell, _) = seller.offer(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50);
    let ids = [s.submit(sell), s.submit(sealed)];
    let (since, signed) = (s.now, s.audit.sealed.len());
    let [sold, opened] = ids.map(|id| s.told(id).unwrap());
    assert!(sold["money"].is_string() && opened["opened"] == true, "{sold} {opened}");
    assert!(s.audit.sealed[signed..].iter().any(|x| x.0 == 0), "it signed");
    assert!(!s.alerts.iter().any(|a| a.1 == "inputs_not_opened"));
    assert!(s.now - since < 10_000, "{} ms", s.now - since);
}

/// A sequencer and a member that lies want to read an envelope and then have it sealed again beside a trade of their own. They show a quorum's seal to one honest member alone. The others have not
/// heard that anything was opened and sign the next inputs, so what the two gave must open nothing.
#[test]
fn an_envelope_is_read_by_nobody_while_a_quorum_can_still_seal_it_again() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 59, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    let id = s.ask(SEQ, asks_ticket());
    let v = s.told(id).unwrap();
    let pay = serde_json::to_vec(&s.pay(&user(0), recipient(0xA1), SOL, 0)).unwrap();
    let (ticket, sealed) = s.enclose(&v, &pay);
    let inputs = |items: Vec<PublicItem>| PublicPart { slot: 1, items, open_tickets: vec![ticket.into()], ..PublicPart::default() };
    let first = inputs(vec![sealed.clone().into()]);
    let ahead = s.sequencer().unwrap().head().unwrap().seq + 3;

    let said = hears(&mut s);
    let sealed_by_all = s.all_seal(&said, ahead, &first);
    // The honest member is the first, and the last one lies.
    for i in [0, 3] {
        s.feed(PeerId::Committee(i), NodeIn::Net { from: SEQ, msg: sealed_by_all.clone() });
    }
    let gave: Vec<_> = said.take().iter().filter_map(|m| if let WireMsg::AnchorOpened { tickets_hex: Some(t), .. } = m { tickets::decode_releases(&hex::decode(t).unwrap()) } else { None }).flatten().collect();
    assert_eq!(gave.len(), 2);

    // Two honest members sign it again beside something else, and with the one that lies they are a quorum.
    let again = inputs(vec![s.pay(&user(1), recipient(0xA2), SOL, 0).into(), sealed.clone().into()]);
    assert!(!s.seals(0, ahead + 1, &again) && s.seals(1, ahead + 1, &again) && s.seals(2, ahead + 1, &again));

    let columns = v["columns"].as_array().unwrap().iter().map(|k| {
        let raw = |x: &Value| hex::decode(x.as_str().unwrap()).unwrap();
        SingleUseTicketColumn { member: k["member"].as_u64().unwrap() as usize, slab_id: tickets::SLAB, ticket_j: ticket, u_bytes: raw(&k["key"]), path: raw(&k["path"]).as_chunks::<32>().0.to_vec() }
    });
    let by = tickets::Opening { columns: columns.collect(), releases: gave };
    let t = tickets::Tickets::of(&c.manifest).unwrap().unwrap();
    let e = solana_squared_node::book::envelope_of(&sealed).unwrap();
    assert!(t.open(&e, &by).is_err(), "it was read, and a quorum still seals it");
}

/// A sequencer wants to read one order. It has two sums sealed before it asks for either to be opened, and the second has that order more. No member gives a share of both: their difference is the order.
#[test]
fn of_two_sealed_sums_with_one_order_in_both_only_one_is_opened() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 61, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let (buy, _) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80);
    let (sell, _) = seller.offer(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50);
    let (one, _) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 70);
    let sum = |of: &[&MempoolAction]| PublicPart { slot: 1, items: of.iter().map(|a| bare(a)).collect(), flow_items: (0..of.len() as u32).collect(), ..PublicPart::default() };
    let ahead = s.sequencer().unwrap().head().unwrap().seq + 3;
    let said = hears(&mut s);
    let fewer = s.all_seal(&said, ahead, &sum(&[&buy, &sell]));
    let more = s.all_seal(&said, ahead + 1, &sum(&[&buy, &sell, &one]));
    let mut gave = |msg: &WireMsg| {
        (0..4).for_each(|i| s.feed(PeerId::Committee(i), NodeIn::Net { from: SEQ, msg: msg.clone() }));
        s.run(2_000);
        said.take().iter().filter(|m| matches!(m, WireMsg::AnchorOpened { flow_share_hex: Some(_), .. })).count()
    };
    assert_eq!((gave(&more), gave(&fewer)), (4, 0));
    // Whoever asks again for what it was given has it again.
    assert_eq!(gave(&more), 4);
}

/// One member signs nothing, since the batch leaves out a payment that it alone was given, and one that signed never gives its share. The one that did not sign gives its own, and the orders are paid.
#[test]
fn a_member_that_did_not_sign_opens_what_a_quorum_sealed() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 67, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let (buy, _) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80);
    let id = s.submit(buy);
    assert_eq!(s.told(id).unwrap()["waits"], true);
    s.step_on(1);
    s.cuts.push(Box::new(|_, _, m| matches!(m, WireMsg::InclusionList { .. })));
    s.cuts.push(Box::new(|from, _, m| from == PeerId::Committee(0) && matches!(m, WireMsg::AnchorOpened { .. })));
    let n = s.list(2, 2);
    s.run(1_000);
    assert_eq!(s.step_on(1), n - 1);
    let (sell, _) = seller.offer(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50);
    let id = s.submit(sell);
    let sold = s.told(id).unwrap();
    assert!(sold["money"].is_string(), "{sold}");
    assert!(!s.audit.sealed.contains(&(2, n)), "it signed");
    assert!(s.audit.shares.contains(&(2, n)), "{:?}", s.audit.shares);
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

impl Sim {
    /// Show `msg` to the members `who` as the sequencer would, and their votes of `phase` for the batch `b` after that.
    fn votes_for(&mut self, who: &[u32], b: &BlindBatch, phase: Phase, msg: &WireMsg) -> Vec<Vote> {
        for i in who {
            self.feed(PeerId::Committee(*i), NodeIn::Net { from: SEQ, msg: msg.clone() });
        }
        let root = b.root();
        self.audit.votes.iter().filter(|v| v.ballot.phase == phase && v.ballot.batch == root).cloned().collect()
    }

    /// Show every member `msg` as `from` would, and what they gave for it of a batch's sum and envelopes in the time `ms`.
    fn shown(&mut self, said: &Heard, from: PeerId, msg: &WireMsg, ms: u64) -> BTreeMap<u32, (Option<String>, Option<String>)> {
        said.take();
        (0..4).for_each(|i| self.feed(PeerId::Committee(i), NodeIn::Net { from, msg: msg.clone() }));
        // The proofs of the orders are checked beside, and the answer comes after.
        self.run(ms);
        opened_by(&said.take())
    }
}

/// What the members owe for Lean `LockOpens`. A batch has two orders to be summed and an envelope to be opened, and nothing of them is open; three members of four lock it, and the fourth never sees it
/// proposed. Before there is a lock no member gives anything for it: not for a quorum's prevotes, not for the lock of another batch, and not for another batch of that number under this one's lock. With the
/// lock every member gives its share of the sum and its keys of the ticket to whoever shows it, also the one that did not vote and one that started again from its log before it was asked. The shares
/// of two members open nothing and those of a quorum open the sum; and whoever asks again, after more of them started again, is given the same.
#[test]
fn the_lock_opens_a_batch_for_whoever_shows_it_and_nothing_does_before() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 71, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let (buy, _) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 80);
    let (sell, _) = seller.offer(s.sequencer().unwrap(), FlowSide::Sell, 200_000_000, 50);
    let (third, _) = buyer.offer(s.sequencer().unwrap(), FlowSide::Buy, SOL, 70);
    let id = s.ask(SEQ, asks_ticket());
    let told = s.told(id).unwrap();
    let pay = serde_json::to_vec(&s.pay(&user(0), recipient(0xA1), SOL, 0)).unwrap();
    let (ticket, sealed) = s.enclose(&told, &pay);
    // The sequencer is gone, and somebody else has the members vote: what they give is the lock's to ask for, and nobody's in particular.
    s.down(SEQ, false);
    let (before, lock_before) = s.audit.locks.iter().max_by_key(|l| l.0.lane.seq).cloned().expect("a lock");
    let seq = before.lane.seq + 1;
    assert!(!s.audit.proposals.keys().any(|k| k.0 == seq), "the sequencer proposed batch {seq} itself");

    let part = |items: Vec<PublicItem>, open_tickets: Vec<u64>| PublicPart { slot: 1, items, flow_items: vec![0, 1], open_tickets, ..PublicPart::default() };
    let public = part(vec![bare(&buy), bare(&sell), sealed.clone().into()], vec![ticket.into()]);
    let other = part(vec![bare(&buy), bare(&third)], vec![]);
    assert_eq!(public.to_bytes(), public.inputs());
    let lane = s.com.lane(seq, 0);
    let batch_of = |p: &PublicPart| BlindBatch::new(lane, before.root(), before.next_pair(), vec![], vec![], PublicPart::digest(&p.to_bytes())).unwrap();
    let ((b, availability), (rival, _)) = (batch_of(&public), batch_of(&other));
    let shows = |b: &BlindBatch, l: &Certificate, p: Option<&PublicPart>| WireMsg::RequestTicketRelease {
        batch_wire_hex: hex::encode(encode_blind_batch(b)),
        lock_cert_hex: hex::encode(encode_blind_cert(l).unwrap()),
        public_hex: p.map(|p| hex::encode(p.to_bytes())),
    };
    let (asker, voters) = (PeerId::Prover(1), [0u32, 1, 2]);
    let said = hears_given(&mut s);
    // Every member has the lock of the batch before, by which it checks this one.
    assert!(s.shown(&said, asker, &shows(&before, &lock_before, None), 0).is_empty());

    let ballot = |phase| Ballot { lane: lane.into(), phase, batch: b.root() };
    let proposal = WireMsg::ProposeBlind {
        lane_hex: hex::encode(lane.bytes()),
        batch_wire_hex: hex::encode(encode_blind_batch(&b)),
        availability_wire_hex: hex::encode(solana_squared_node::wire::encode_availability(&availability)),
        valid_polka_hex: None,
    };
    let prevotes = s.votes_for(&voters, &b, Phase::Prevote, &proposal);
    let polka = Certificate::gather(&s.com, ballot(Phase::Prevote), &prevotes).expect("a quorum's prevotes");
    // A quorum prevoted it, and that is no lock: another batch may still be locked at this number.
    assert!(s.shown(&said, asker, &shows(&b, &polka, Some(&public)), 3_000).is_empty(), "prevotes opened it");
    assert!(s.shown(&said, asker, &shows(&b, &lock_before, Some(&public)), 3_000).is_empty(), "the lock of the batch before opened it");

    let reached = WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(&polka).unwrap()) };
    let precommits = s.votes_for(&voters, &b, Phase::Precommit, &reached);
    let lock = Certificate::gather(&s.com, ballot(Phase::Precommit), &precommits).expect("a quorum's precommits");
    // The lock is of one batch. Another of that number, with an order of this one beside a third, opens for nobody; and of this one nothing opens that it does not name.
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
    let columns: Vec<SingleUseTicketColumn> = told["columns"].as_array().unwrap().iter().map(|k| {
        let raw = |x: &Value| hex::decode(x.as_str().unwrap()).unwrap();
        SingleUseTicketColumn { member: k["member"].as_u64().unwrap() as usize, slab_id: tickets::SLAB, ticket_j: ticket, u_bytes: raw(&k["key"]), path: raw(&k["path"]).as_chunks::<32>().0.to_vec() }
    }).collect();
    let releases: Vec<_> = gave.values().flat_map(|g| tickets::decode_releases(&hex::decode(g.1.as_ref().unwrap()).unwrap()).unwrap()).collect();
    let (t, e) = (tickets::Tickets::of(&c.manifest).unwrap().unwrap(), solana_squared_node::book::envelope_of(&sealed).unwrap());
    assert!(t.open(&e, &tickets::Opening { columns: columns.clone(), releases: releases[..2].to_vec() }).is_err(), "two members opened the envelope");
    assert!(t.open(&e, &tickets::Opening { columns, releases }).unwrap().is_some(), "the envelope holds nothing");

    // Each answer is signed for this batch, with what it gives: the share that a member gave of this batch's sum is its share of no other batch.
    said.take();
    (0..4).for_each(|i| s.feed(PeerId::Committee(i), NodeIn::Net { from: asker, msg: shows(&b, &lock, Some(&public)) }));
    s.run(3_000);
    let (roster, mut signed) = (c.manifest.member_pubkeys().unwrap(), 0);
    for m in said.take() {
        let WireMsg::TicketReleaseReply { member, release_wire_hex, slot_key_hex, signature_hex, flow_share_hex, tickets_hex, .. } = m else { continue };
        let raw = |x: Option<String>| x.map(|x| hex::decode(x).unwrap());
        let opens = encode_opens(raw(flow_share_hex).as_deref(), raw(tickets_hex).as_deref());
        let signature = hex::decode(signature_hex.unwrap()).unwrap().try_into().unwrap();
        let g = Given { member, release: raw(release_wire_hex), slot_keys: raw(slot_key_hex), opens, signature };
        assert!(g.opens.is_some() && g.signed(&roster, &b) && !g.signed(&roster, &rival) && !Given { opens: None, ..g.clone() }.signed(&roster, &b), "member {member}");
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
    let columns: Vec<SingleUseTicketColumn> = told["columns"].as_array().unwrap().iter().map(|k| {
        let raw = |x: &Value| hex::decode(x.as_str().unwrap()).unwrap();
        SingleUseTicketColumn { member: k["member"].as_u64().unwrap() as usize, slab_id: tickets::SLAB, ticket_j: ticket, u_bytes: raw(&k["key"]), path: raw(&k["path"]).as_chunks::<32>().0.to_vec() }
    }).collect();
    let setup = Setup::new_single_use(t.slab.seed, t.slab.roots.len()).unwrap();
    let keys = verify_all_ticket_columns(&setup, t.slab.epoch, tickets::SLAB, ticket, t.slab.tickets, &t.slab.roots, &columns).unwrap();
    let (own, _) = seal_single_use_ticket(&setup, t.slab.epoch, tickets::SLAB, ticket, t.slab.threshold as usize, &keys, None, b"the maker's own", &[0xd0; 32]).unwrap();
    let e = pick(&alice, own);
    assert_eq!(tickets::ticket_of(&e), tickets::ticket_of(&alice));
    let item = MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(e.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None };

    s.down(SEQ, false);
    let (before, lock_before) = s.audit.locks.iter().max_by_key(|l| l.0.lane.seq).cloned().expect("a lock");
    let seq = before.lane.seq + 1;
    let public = PublicPart { slot: 1, items: vec![item.into()], open_tickets: vec![ticket.into()], ..PublicPart::default() };
    assert_eq!(public.to_bytes(), public.inputs());
    let lane = s.com.lane(seq, 0);
    let (b, availability) = BlindBatch::new(lane, before.root(), before.next_pair(), vec![], vec![], PublicPart::digest(&public.to_bytes())).unwrap();
    let shows = |b: &BlindBatch, l: &Certificate, p: Option<&PublicPart>| WireMsg::RequestTicketRelease {
        batch_wire_hex: hex::encode(encode_blind_batch(b)),
        lock_cert_hex: hex::encode(encode_blind_cert(l).unwrap()),
        public_hex: p.map(|p| hex::encode(p.to_bytes())),
    };
    let (asker, voters) = (PeerId::Prover(1), [0u32, 1, 2]);
    let said = hears_given(&mut s);
    assert!(s.shown(&said, asker, &shows(&before, &lock_before, None), 0).is_empty());
    let ballot = |phase| Ballot { lane: lane.into(), phase, batch: b.root() };
    let proposal = WireMsg::ProposeBlind {
        lane_hex: hex::encode(lane.bytes()),
        batch_wire_hex: hex::encode(encode_blind_batch(&b)),
        availability_wire_hex: hex::encode(solana_squared_node::wire::encode_availability(&availability)),
        valid_polka_hex: None,
    };
    // Members that read a batch's inputs before they vote give such a batch no vote: then nothing is locked, and nothing is given.
    let prevotes = s.votes_for(&voters, &b, Phase::Prevote, &proposal);
    let Ok(polka) = Certificate::gather(&s.com, ballot(Phase::Prevote), &prevotes) else { return (0, false) };
    let reached = WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(&polka).unwrap()) };
    let precommits = s.votes_for(&voters, &b, Phase::Precommit, &reached);
    let Ok(lock) = Certificate::gather(&s.com, ballot(Phase::Precommit), &precommits) else { return (0, false) };
    let gave = s.shown(&said, asker, &shows(&b, &lock, Some(&public)), 20_000);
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

/// The sequencer starts again and has lost the members' keys of a ticket, and one member is away. The envelope is not sealed before that member's key is there, so its ticket is not lost.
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

/// Two orders and an envelope are sealed together, and the keys of the envelope never come. The orders are paid all the same, and whoever sent the envelope is told.
#[test]
fn an_envelope_that_stays_shut_holds_up_no_orders() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 37, 0, None);
    let [mut buyer, mut seller] = two_traders(&mut s);
    let gives = buyer.largest(NATIVE);
    let (buy, _, _) = buyer.offer_of(s.sequencer().unwrap(), FlowSide::Buy, &gives, SOL, 80, 1_000);
    let id = s.submit(buy);
    assert_eq!(s.told(id).unwrap()["waits"], true);
    let pay = serde_json::to_vec(&s.pay(&user(0), recipient(0xA1), SOL, 0)).unwrap();
    let (_, sealed) = s.envelope(&pay);
    let kept = std::rc::Rc::new(std::cell::RefCell::new(vec![]));
    let keeps = kept.clone();
    s.cuts.push(Box::new(move |from, _, m| {
        let WireMsg::AnchorOpened { seq, member, flow_share_hex, flow_proof_hex, .. } = m else { return false };
        keeps.borrow_mut().push((from, WireMsg::AnchorOpened { seq: *seq, member: *member, flow_share_hex: flow_share_hex.clone(), flow_proof_hex: flow_proof_hex.clone(), tickets_hex: None }));
        true
    }));
    let from = seller.largest(usd(s.sequencer().unwrap()));
    let (sell, _, _) = seller.offer_of(s.sequencer().unwrap(), FlowSide::Sell, &from, 200_000_000, 50, 1_000);
    let ids = [s.submit(sell), s.submit(sealed)];
    s.until("three members have opened the sum", 20_000, |_| kept.borrow().len() >= 3);
    for (from, msg) in kept.take() {
        s.feed(SEQ, NodeIn::Net { from, msg });
    }
    let [sold, lost] = ids.map(|id| s.told(id));
    assert!(sold.as_ref().is_ok_and(|v| v["money"].is_string()), "{sold:?}");
    assert!(lost.as_ref().is_err_and(|e| e.contains("another ticket")), "{lost:?}");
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

/// An envelope that a quorum sealed is opened while a quorum is up, in every epoch, whoever was started again in between. Two committees hand over; after each, members start again from their logs and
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
    let (ticket, late) = s.enclose(&unused, &pay);
    let id = s.submit(late.clone());
    assert!(s.told(id).unwrap_err().contains("which is over"));
    let ahead = s.sequencer().unwrap().head().unwrap().seq + 1;
    let of = PublicPart { slot: 1, items: vec![late.into()], open_tickets: vec![ticket.into()], ..PublicPart::default() };
    assert!((0..4).all(|i| !s.seals(i, ahead, &of)) && s.audit.tickets.len() == given);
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
    let (before, nonce) = (s.audit.tickets.len(), s.account(&user(u)).nonce);
    let pay = serde_json::to_vec(&s.pay(&user(u), recipient(0xB0 + u as u8), SOL, 0)).unwrap();
    let (_, sealed) = s.enclose(&v, &pay);
    let id = s.submit(sealed);
    assert_eq!(s.told(id).unwrap(), json!({ "opened": true, "ticket_j": v["ticket"] }));
    let gave = s.audit.tickets[before..].iter().map(|x| x.0).collect();
    (v, gave, s.account(&user(u)).nonce == nonce + 1)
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
