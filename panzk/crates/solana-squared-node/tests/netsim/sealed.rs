// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders that nobody reads and envelopes that nobody opens before a quorum sealed the batch they are in: a sequencer and four members, each with its log, on L1's program.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test -p solana-squared-node --test chaos_netsim sealed:: -- --nocapture

use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::shielded_amm as amm;
use solana_squared_node::book::{PublicItem, PublicPart, intent_of};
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
        self.feed(PeerId::Committee(i), NodeIn::Net { from: SEQ, msg: WireMsg::ProposeAnchor { seq, inputs_hex: hex::encode(p.inputs()), won_hex: None } });
        of(self) > before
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
    let bare = |a: &MempoolAction| {
        let MempoolAction::FlowCurveOrder { mut keeper_cap_hex, .. } = a.clone() else { panic!("an order") };
        let _ = keeper_cap_hex.take();
        let mut a = a.clone();
        let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut a else { unreachable!() };
        *keeper_cap_hex = None;
        PublicItem::from(a)
    };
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
        let again = PublicPart { slot: 1, items: vec![sealed.clone().into()], open_tickets: vec![ticket], ..PublicPart::default() };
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
