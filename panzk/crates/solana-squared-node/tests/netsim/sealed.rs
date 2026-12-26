// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders that nobody reads and envelopes that nobody opens before a quorum sealed the batch they are in: a sequencer and four members, each with its log, on L1's program.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test -p solana-squared-node --test chaos_netsim sealed:: -- --nocapture

use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::shielded_amm as amm;
use panzk_zkvm::solana_squared::slot_encrypt::SingleUseTicketColumn;
use solana_squared_node::anchor::{AnchorVote, SealWire, batch_seal};
use solana_squared_node::book::{PublicItem, PublicPart, intent_of};
use solana_squared_node::tickets;
use solana_squared_node::wire::ShieldedRecordWire;

use super::trader::{Trader, envelope, usd};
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
        let id = self.ask(SEQ, RpcRequest::GetTicket);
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
    let id = s.ask(SEQ, RpcRequest::GetTicket);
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
    let id = s.ask(SEQ, RpcRequest::GetTicket);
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
    let id = s.ask(SEQ, RpcRequest::GetTicket);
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

/// Three quarters of a slab are given and nobody has sealed anything: the next batch says so, the members register another, and there are tickets as long as anybody asks. A restart gives none twice.
#[test]
fn tickets_do_not_run_out_within_an_epoch() {
    let c = cluster_with((4, 1), |o| (o.tickets, o.max_seqs) = (32, 192), |_| ());
    let mut s = Sim::new(&c, 43, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    let (mut had, mut refused) = (BTreeSet::new(), 0);
    while had.len() < 40 {
        assert!(refused < 200, "{} tickets, and then none: {}", had.len(), s.sequencer().unwrap().status()["ticket_slabs"]);
        let id = s.ask(SEQ, RpcRequest::GetTicket);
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
