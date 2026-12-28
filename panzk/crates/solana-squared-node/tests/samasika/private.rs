// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private orders and envelopes where many producers make the blocks: a block has them shut, and its lock opens them for whoever shows it to the seats.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test --profile measure -p solana-squared-node --test samasika_consensus private:: -- --nocapture

use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::shielded_amm as amm;
use serde_json::json;
use solana_squared_node::book::PublicPart;
use solana_squared_node::note_history::Told;

use super::trader::{Trader, asks_ticket, envelope, met, pays_at_once, settles, usd};
use super::*;

/// The stakes of the public network, in least bonds.
const PUBLIC: [u64; 5] = [30, 25, 20, 15, 10];
/// The seat with the least stake.
const AWAY: PeerId = PeerId::Committee(4);

/// What the seats gave of batches' orders and envelopes, and that none gave anything for a batch whose lock nobody had shown.
#[derive(Default)]
pub struct Seals {
    /// The signature that each seat gave of each batch's inputs, with what opens them.
    votes: BTreeMap<(u32, u64), String>,
    /// Who gave something of which batch, and to whom.
    opened: BTreeSet<(u32, u64, PeerId)>,
    /// The batches with something sealed in them whose lock a producer showed the seats.
    shown: BTreeSet<u64>,
    /// Any other producer goes down when it has shown the seats the lock of a batch with something sealed in it.
    all_but: Option<PeerId>,
    died: Option<(PeerId, u64)>,
    /// Opt in for the weighted restart test only.
    flow: Option<FlowTrace>,
}

#[derive(Default)]
struct FlowTrace {
    first: Option<(u64, Vec<u8>)>,
    receipt: Option<PublicPart>,
}

impl Seals {
    pub fn sent(&mut self, from: PeerId, to: PeerId, msg: &WireMsg) {
        if let Some(trace) = &mut self.flow {
            match msg {
                WireMsg::TicketReleaseReply { member: 0, seq, flow_share_hex: Some(_), flow_proof_hex: Some(_), .. } => {
                    trace.first.get_or_insert_with(|| (*seq, serde_json::to_vec(msg).unwrap()));
                }
                WireMsg::CertifySettledBatch { at_seq, sequencing, .. }
                    if trace.receipt.is_none() && trace.first.as_ref().is_some_and(|(seq, _)| at_seq == seq) => {
                    trace.receipt = Some(PublicPart::from_bytes(&sequencing.public_hex).unwrap());
                }
                _ => {}
            }
        }
        let PeerId::Committee(m) = from else { return };
        let WireMsg::TicketReleaseReply { seq, member, flow_share_hex, tickets_hex, seal_vote_hex, .. } = msg else { return };
        if flow_share_hex.is_none() && tickets_hex.is_none() && seal_vote_hex.is_none() {
            return;
        }
        assert_eq!(*member, m);
        assert!(self.shown.contains(seq), "seat {m} gave what opens batch {seq}, whose lock nobody showed");
        let vote = seal_vote_hex.as_ref().unwrap_or_else(|| panic!("seat {m} gave what opens batch {seq} without its signature of the batch's inputs"));
        let was = self.votes.entry((m, *seq)).or_insert_with(|| vote.clone());
        assert_eq!(was, vote, "seat {m} signed two inputs of batch {seq}");
        self.opened.insert((m, *seq, to));
    }

    /// Whether the producer goes down after this.
    pub fn told(&mut self, from: PeerId, msg: &WireMsg) -> bool {
        let WireMsg::RequestTicketRelease { batch_wire_hex, public_hex: Some(_), .. } = msg else { return false };
        let seq = decode_blind_batch(&hex::decode(batch_wire_hex).unwrap()).unwrap().lane.seq;
        self.shown.insert(seq);
        // It told the seats, and is gone before any of them answers.
        if self.all_but.is_some_and(|p| p != from) && self.died.is_none() {
            self.died = Some((from, seq));
            return true;
        }
        false
    }
}

impl Sim {
    fn told(&mut self, id: u64) -> Result<Value, String> {
        self.until("an answer", 240_000, |s| s.replies.contains_key(&id));
        self.replies[&id].clone()
    }

    fn act(&mut self, to: PeerId, action: MempoolAction) -> u64 {
        self.ask(to, RpcRequest::SubmitAction { action })
    }

    /// All the payments in private notes that the network has certified.
    fn look(&mut self, all: &mut [&mut Trader]) {
        let id = self.ask(PeerId::Producer(0), RpcRequest::GetNoteHistory { had: [0; 3] });
        let told = match self.replies[&id].clone() {
            // L1 has shown it a batch that it does not know yet.
            Err(e) if e.ends_with("ask again") => return,
            r => r.unwrap(),
        };
        let t: Told = serde_json::from_value(told).unwrap();
        all.iter_mut().for_each(|x| x.look(self.producer(0), &t.records));
    }

    /// Look until each has so many notes.
    fn look_for<const N: usize>(&mut self, all: &mut [&mut Trader; N], most: [usize; N]) {
        for _ in 0..1_200 {
            self.look(all);
            if all.iter().zip(most).all(|(t, n)| t.notes.len() >= n) && self.agree() {
                return;
            }
            self.run(TICK);
        }
        panic!("{:?} notes of {most:?}", all.iter().map(|t| t.notes.len()).collect::<Vec<_>>());
    }

    /// `u` pays in an envelope: the ticket is of one producer, and another gets the envelope.
    fn sealed_pay(&mut self, u: &SigningKey, [from, to]: [PeerId; 2]) -> (u32, MempoolAction, u64) {
        self.until("a batch to pay in", 60_000, Sim::agree);
        let id = self.ask(from, asks_ticket());
        let told = self.told(id).unwrap();
        self.until("the next batch", 60_000, Sim::agree);
        let pay = self.pay(u, [0x77; 32], 2_000_000, 0);
        let (ticket, sealed) = envelope(&self.manifest, &told, &serde_json::to_vec(&pay).unwrap());
        let id = self.act(to, sealed.clone());
        (ticket, sealed, id)
    }

    /// The proofs that are kept back come to nothing, those of the producers `whose`: no block is made of these slots.
    fn lose(&mut self, whose: impl Fn(PeerId) -> bool) {
        let (lost, kept) = std::mem::take(&mut self.held).into_iter().partition(|h| whose(h.0));
        self.held = kept;
        let lost: Vec<(PeerId, u64, NodeIn)> = lost;
        for (p, _, done) in lost {
            let NodeIn::SlotProved { seq, slot, .. } = done else { unreachable!("a slot's proof") };
            self.feed(p, NodeIn::SlotProved { seq, slot, proof: Err("the prover is gone".into()) });
        }
    }

    fn maker(&self, seq: u64) -> usize {
        who(self, &self.blocks()[seq as usize].producer)
    }

    /// The batches, among those from `from` on, that have something sealed which their lock opens, and what each takes in. Nothing is open in a block's batch.
    fn openings(&self, from: u64) -> Vec<(u64, PublicPart)> {
        let all = (from..self.blocks().len() as u64).filter(|n| self.producer(0).body(&self.blocks()[*n as usize].batch).is_some());
        let all: Vec<_> = all.map(|n| (n, PublicPart::from_bytes(&self.body(n).public).unwrap())).collect();
        assert!(all.iter().all(|b| !b.1.opens() && b.1.flow_paid_hex.is_none()), "a block's batch with something open in it");
        all.into_iter().filter(|b| b.1.sealed()).collect()
    }
}

/// A producer whose messages come late sees on L1 that a batch is settled before it has the batch's certificate. Whoever waits there for what is told when a batch is certified hears of it all the same.
#[test]
fn who_waits_for_a_batch_is_answered_when_l1_shows_it_first() {
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    s.until("a first batch", 200_000, |s| s.settled() >= 1 && s.agree());
    let mut owner = Trader::new(1);
    let id = s.act(PeerId::Producer(0), MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(owner.address().0) });
    s.told(id).unwrap();
    s.look_for(&mut [&mut owner], [2]);
    let slow = PeerId::Producer(4);
    s.weather.takes(&super::scenario::Step::Slow { who: vec![slow], by: 1_000, ms: super::scenario::ALWAYS });
    let mut ran = 0;
    for _ in 0..12 {
        s.until("one state", 60_000, Sim::agree);
        let note = *owner.notes.last().unwrap();
        let (had, renewal) = (owner.notes.len(), owner.renew(s.producer(0), &note));
        let id = s.act(slow, renewal);
        // One for a slot that another block had is refused.
        if s.told(id).is_ok() {
            s.look_for(&mut [&mut owner], [had + 1]);
            ran += 1;
        }
        if ran == 4 {
            return;
        }
    }
    panic!("{ran} renewals ran");
}

/// The payments of the faucet in the batch of number `seq`, by whom they are to.
fn faucet_paid(n: &NodeCore, seq: u64) -> Vec<String> {
    let Some(body) = n.body(&locked(n)[seq as usize].batch) else { return vec![] };
    let items = PublicPart::from_bytes(&body.public).unwrap().items;
    items.into_iter().filter_map(|i| if let MempoolAction::ShieldedFaucet { payment_address_hex: to } = i.action { Some(to) } else { None }).collect()
}

/// Each of `asked` is paid once in all that is locked, also when more batches have come. Who made the batches that paid.
fn each_paid_once(s: &mut Sim, mut asked: Vec<String>) -> BTreeSet<usize> {
    let n = s.blocks().len() + 4;
    s.until("more batches", 900_000, |s| s.blocks().len() >= n && s.agree());
    let paid: Vec<_> = (0..s.blocks().len() as u64).map(|n| (s.maker(n), faucet_paid(s.producer(0), n))).filter(|p| !p.1.is_empty()).collect();
    let mut all: Vec<String> = paid.iter().flat_map(|p| p.1.clone()).collect();
    (all.sort(), asked.sort());
    assert_eq!(all, asked, "each is paid once");
    paid.into_iter().map(|p| p.0).collect()
}

/// One producer has the faucet's key. It signs a payment when it is asked for one, and whoever makes the next batch pays it, once.
#[test]
fn whoever_makes_the_next_batch_pays_what_the_faucet_signed() {
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    s.until("a first batch", 200_000, |s| s.settled() >= 1 && s.agree());
    let mut asked = vec![];
    for round in 0..6u8 {
        s.until("one state", 60_000, Sim::agree);
        // Three at once: each is signed for its place after the one before, and the messages come in any order.
        let now: Vec<String> = (0..3).map(|i| hex::encode(Trader::new(10 + 3 * round + i).address().0)).collect();
        let ids: Vec<u64> = now.iter().map(|to| s.act(PeerId::Producer(0), MempoolAction::ShieldedFaucet { payment_address_hex: to.clone() })).collect();
        ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
        asked.extend(now);
    }
    let makers = each_paid_once(&mut s, asked);
    println!("the faucet paid in batches of producers {makers:?}");
    assert!(makers.iter().any(|m| *m != 0), "only the producer with the key paid");
}

/// Whoever asked hears that it was paid, or, of a node that went past the batch, that it may have been. That it was, and once, [`each_paid_once`] sees in the end.
fn is_answered(s: &mut Sim, id: u64) {
    let told = s.told(id);
    assert!(told.is_ok() || told.as_ref().is_err_and(|e| e.starts_with(solana_squared_node::core::MAY_HAVE_RUN)), "{told:?}");
}

/// Another producer's batch is locked without the payment, so the key signs it again for the one after. That reaches a producer that has not opened the batch between, and the producer with the key is gone:
/// the other pays in its next batch, also when a block of its that had the payment came to nothing.
#[test]
fn what_the_faucet_signs_again_is_paid_by_a_producer_that_is_a_batch_behind() {
    let (signer, slow) = (PeerId::Producer(0), PeerId::Producer(1));
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    s.until("a first batch", 200_000, |s| s.settled() >= 1 && s.agree());
    s.weather.takes(&super::scenario::Step::Slow { who: vec![slow], by: 1_000, ms: super::scenario::ALWAYS });
    let (mut asked, mut behind) = (vec![], 0);
    for round in 0..10u8 {
        s.until("one state", 90_000, Sim::agree);
        let to = hex::encode(Trader::new(40 + round).address().0);
        asked.push(to.clone());
        // Nobody hears of the payment before a batch is locked without it.
        s.silent.insert(signer);
        let id = s.act(signer, MempoolAction::ShieldedFaucet { payment_address_hex: to.clone() });
        let first = s.producer(0).head().unwrap().seq;
        let again = |s: &Sim| {
            s.letters.iter().find_map(|l| match &l.2 {
                WireMsg::GossipAction { signed: Some(p), .. } if p.seq > first => Some((p.seq, l.2.clone())),
                _ => None,
            })
        };
        s.until("a batch of another", 900_000, |s| again(s).is_some() || s.replies.contains_key(&id));
        s.silent.clear();
        let letter = again(&s);
        s.letters.clear();
        let Some((seq, msg)) = letter.filter(|l| s.producer(1).head().unwrap().seq < l.0) else {
            is_answered(&mut s, id);
            continue;
        };
        s.feed(slow, NodeIn::Net { from: signer, msg });
        // Only the slow one makes blocks now, and nobody signs anything again.
        s.apart.extend([0, 2, 3, 4].map(PeerId::Producer));
        s.until("the batch between", 10_000, |s| s.producer(1).head().unwrap().seq == seq);
        s.keep = true;
        s.until("a slot", 900_000, |s| s.held.iter().any(|h| h.0 == slow));
        s.keep = false;
        s.lose(|_| true);
        s.until("the batch after it", 900_000, |s| locked(s.producer(1)).len() as u64 > seq);
        // One of the others may have had the next slot before it was cut off, and its block was locked: then the slow one has not made this batch.
        let maker = who(&s, &s.producer(1).chain().unwrap().block(seq).unwrap().producer);
        if maker == 1 {
            behind += 1;
            assert_eq!(faucet_paid(s.producer(1), seq), [to], "batch {seq} of the producer that was behind");
        } else {
            println!("batch {seq} is producer {maker}'s");
        }
        s.apart.clear();
        is_answered(&mut s, id);
        if behind == 2 {
            break;
        }
    }
    assert_eq!(behind, 2, "the slow producer was not behind when the payment came");
    each_paid_once(&mut s, asked);
}

/// A producer checks the proof of what it was sent for a minute, and passes it on at once. Another producer's block has it meanwhile. Whoever sent it is told that it ran, and is never told that it was
/// refused when it did run.
#[test]
fn what_another_block_has_is_answered_while_its_proof_is_checked() {
    let slow = PeerId::Producer(1);
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    s.until("a first batch", 200_000, |s| s.settled() >= 1 && s.agree());
    let mut owner = Trader::new(1);
    let id = s.act(PeerId::Producer(0), MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(owner.address().0) });
    s.told(id).unwrap();
    s.look_for(&mut [&mut owner], [2]);
    s.beside = Some((slow, 60_000));
    s.nodes.get_mut(&slow).unwrap().as_mut().unwrap().check_beside();
    let mut elsewhere = 0;
    for _ in 0..10 {
        s.until("one state", 60_000, Sim::agree);
        let (from, note, had) = (s.blocks().len() as u64, *owner.notes.last().unwrap(), owner.notes.len());
        let renewal = owner.renew(s.producer(0), &note);
        let id = s.act(slow, renewal);
        let told = s.told(id);
        s.until("one state", 60_000, Sim::agree);
        s.look(&mut [&mut owner]);
        // It is good for one slot. Where the block of that slot went without it, it is refused, and nothing ran.
        assert_eq!(told.is_ok(), owner.notes.len() > had, "{told:?}");
        elsewhere += usize::from(told.is_ok() && s.maker(from) != 1);
        if elsewhere == 2 {
            return;
        }
    }
    panic!("{elsewhere} of ten were in a block of another producer");
}

/// The producer with the key loses the block that a payment was in, and has taken another request meanwhile, which now comes first. The others have the payment as it was signed: signed again for its new
/// place in the same batch it would be paid twice.
#[test]
fn the_faucet_signs_a_payment_once_a_batch() {
    let signer = PeerId::Producer(0);
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    s.until("a first batch", 200_000, |s| s.settled() >= 1 && s.agree());
    let [one, two] = [70, 71].map(|n| hex::encode(Trader::new(n).address().0));
    let pays = |to: &String| MempoolAction::ShieldedFaucet { payment_address_hex: to.clone() };
    // No block is made as long as no slot has its proof.
    s.keep = true;
    let seq = s.producer(0).head().unwrap().seq;
    let first = s.act(signer, pays(&one));
    s.until("a slot of the producer with the key", 900_000, |s| s.held.iter().any(|h| h.0 == signer));
    s.lose(|p| p != signer);
    s.run(500);
    let second = s.act(signer, pays(&two));
    s.lose(|p| p == signer);
    s.run(500);
    s.keep = false;
    s.lose(|_| true);
    s.apart.insert(signer);
    s.until("a batch of another", 900_000, |s| locked(s.producer(1)).len() as u64 > seq);
    // Both are signed for the first place, so the batch has one of them: which, is for whoever made it. The other is signed again for the next.
    let paid = faucet_paid(s.producer(1), seq);
    assert!(paid == [one.clone()] || paid == [two.clone()], "{} payments in one batch", paid.len());
    s.apart.clear();
    s.told(first).unwrap();
    s.told(second).unwrap();
    each_paid_once(&mut s, vec![one, two]);
}

/// An order waits in a batch for one that crosses it. Then every producer starts again, as they do when a network is moved, and the one that made that batch does not come back. The others have the
/// order with what pays it in their logs too, so the next order that crosses it finds it, and both are paid.
#[test]
fn an_order_that_waits_outlives_a_restart_of_all_and_whoever_made_its_batch() {
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    let p = PeerId::Producer;
    s.until("a first batch", 200_000, |s| !s.blocks().is_empty() && s.agree());
    let (mut buyer, mut seller) = (Trader::new(1), Trader::new(2));
    let ids = [&mut buyer, &mut seller].map(|t| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) }).map(|a| s.act(p(0), a));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    s.look_for(&mut [&mut buyer, &mut seller], [2, 2]);

    // The first producer is asked for what the others have, so it stays: an order in a batch of its own is taken back, and offered anew.
    let (mut maker, mut bought) = (0, None);
    for _ in 0..12 {
        let (from, note, had) = (s.blocks().len() as u64, buyer.largest(NATIVE), buyer.notes.len());
        let (buy, cap, _) = buyer.offer_of_with(s.producer(0), FlowSide::Buy, &note, SOL, 80, 1_000, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
        let id = s.act(p(1), buy.clone());
        bought = Some((buy, cap));
        let has = |s: &Sim, n: u64| s.body_there(n).is_some_and(|b| PublicPart::from_bytes(&b.public).unwrap().items.iter().any(|i| matches!(i.action, MempoolAction::FlowCurveOrder { .. })));
        let of = |s: &Sim| (from..s.blocks().len() as u64).find(|n| has(s, *n));
        s.until("the batch that has the order, before L1 has it", 60_000, |s| of(s).is_some());
        maker = s.maker(of(&s).unwrap());
        assert_eq!(s.told(id).unwrap()["waits"], true);
        s.until("one state", 60_000, Sim::agree);
        if maker != 0 {
            break;
        }
        let back = buyer.renew(s.producer(0), &note);
        let id = s.act(p(1), back);
        s.told(id).unwrap();
        s.look_for(&mut [&mut buyer, &mut seller], [had + 1, 2]);
    }
    assert_ne!(maker, 0, "twelve batches of one producer");
    let waits = |s: &Sim| s.producer(0).head().unwrap().window.len();
    assert_eq!(waits(&s), 1);

    (0..5).for_each(|i| drop(s.nodes.insert(p(i), None)));
    (0..5).filter(|i| *i != maker as u32).for_each(|i| s.up(p(i)));
    s.until("the others are back", 120_000, Sim::agree);
    assert_eq!(waits(&s), 1);

    let had = [buyer.notes.len(), seller.notes.len()];
    let note = seller.largest(usd(s.producer(0)));
    let (sell, cap, _) = seller.offer_of_with(s.producer(0), FlowSide::Sell, &note, 200_000_000, 50, 1_000, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let to = (1..5).find(|i| *i != maker as u32).unwrap();
    s.act(p(to), sell.clone());
    s.until("both have cleared", 240_000, |s| s.producer(0).head().unwrap().cleared.as_ref().is_some_and(|c| c.filled == 2));
    s.until("one state", 60_000, Sim::agree);
    let waits_for_its_owner = !pays_at_once(s.producer(0));
    for (order, cap) in [bought.unwrap(), (sell, cap)].into_iter().filter(|_| waits_for_its_owner) {
        let id = s.act(p(0), settles(s.producer(0), &order, &cap));
        s.told(id).unwrap();
        s.until("one state", 60_000, Sim::agree);
    }
    s.look_for(&mut [&mut buyer, &mut seller], [had[0] + 2, had[1] + 2]);
    assert_eq!(waits(&s), 0);
}

/// Five producers of unequal stake take turns, and the seat with the least stake is away. Whoever wins the slot, what is in envelopes is paid, two private orders cross, and each trader is paid two notes, which it spends after.
/// A block has all of that shut. The seats give what opens it to whoever shows them its lock, sign one set of inputs a number when they do, and give nothing before. When a producer goes down after it
/// showed the lock, the others open the batch, and what was sent is not lost.
#[test]
fn whoever_wins_the_slot_its_lock_opens_what_its_batch_has_sealed() {
    let start = Instant::now();
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    let step = |what: &str, s: &Sim| println!("{:>6.1?} {:>7} ms: {what}; batch {}, {} on L1", start.elapsed(), s.now, s.blocks().len(), s.settled());
    assert_eq!((s.manifest.ticket_slab.as_ref().unwrap().tickets, s.manifest.ticket_slab.as_ref().unwrap().threshold), (256, 3));
    let p = PeerId::Producer;
    s.until("a first batch", 200_000, |s| !s.blocks().is_empty() && s.agree());

    // The faucet pays both.
    let (mut buyer, mut seller) = (Trader::new(1), Trader::new(2));
    let ids = [&mut buyer, &mut seller].map(|t| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) }).map(|a| s.act(p(0), a));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    s.look_for(&mut [&mut buyer, &mut seller], [2, 2]);
    step("both traders have notes", &s);

    // From here on one seat is gone. Every producer has its keys of the next tickets.
    s.nodes.insert(AWAY, None);

    // Envelopes, until two producers have opened some.
    let (alice, mut makers, mut tickets) = (user(0), BTreeSet::new(), BTreeSet::new());
    for i in 0..12u32 {
        let from = s.blocks().len() as u64;
        let nonce = s.account(&alice).nonce;
        let (ticket, sealed, id) = s.sealed_pay(&alice, [p(i % 5), p((i + 2) % 5)]);
        assert!(tickets.insert(ticket), "a ticket that two were given");
        match s.told(id) {
            Ok(v) => assert_eq!(v, json!({ "opened": true, "ticket_j": ticket })),
            // The payment was for the ledger's next slot, and another block had that.
            Err(e) => {
                println!("  ticket {ticket}: {e}");
                continue;
            }
        }
        s.until("one state", 60_000, Sim::agree);
        assert_eq!(s.account(&alice).nonce, nonce + 1);
        let by = s.openings(from);
        assert!(by.iter().any(|b| b.1.open_tickets.contains(&u64::from(ticket))));
        makers.extend(by.iter().map(|b| s.maker(b.0)));
        // Every producer knows that it is used, whoever made the block.
        let id = s.act(p((i + 3) % 5), sealed);
        assert!(s.told(id).unwrap_err().contains("was used"));
        if makers.len() >= 2 && i >= 2 {
            break;
        }
    }
    assert!(makers.len() >= 2, "{makers:?}");
    step(&format!("producers {makers:?} opened envelopes"), &s);

    // Two orders to two producers, neither of whom knows who makes the batch. One alone is opened by nobody.
    let from = s.blocks().len() as u64;
    let had = [buyer.notes.len(), seller.notes.len()];
    let (mut cleared, mut made) = (false, vec![]);
    for _ in 0..6 {
        let (buy, buy_cap) = buyer.offer_with(s.producer(0), FlowSide::Buy, SOL, 80, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
        let first = s.act(p(1), buy.clone());
        assert_eq!(s.told(first).unwrap()["waits"], true);
        assert!(s.openings(from).is_empty());
        s.until("one state", 60_000, Sim::agree);
        let (sell, sell_cap) = seller.offer_with(s.producer(0), FlowSide::Sell, 200_000_000, 50, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
        let second = s.act(p(3), sell.clone());
        made = vec![(buy, buy_cap), (sell, sell_cap)];
        match s.told(second) {
            Ok(sold) => {
                assert!(met(s.producer(0), &sold), "{sold}");
                cleared = true;
            }
            // Nothing is opened for a block that loses its number to another: an order that was in such a block is shut to nobody, and no owner is told that it was opened.
            Err(e) => {
                assert!(!e.contains("in a sum that was opened"), "{e}");
                println!("  {e}");
                s.run(10_000);
                s.until("one state", 60_000, Sim::agree);
                cleared = !s.openings(from).is_empty();
            }
        }
        if cleared {
            break;
        }
    }
    assert!(cleared, "two private orders never met");
    // Where the batch did not pay them each owner settles its own, by whichever producer: nobody else can.
    s.until("one state", 60_000, Sim::agree);
    let waits_for_its_owner = !pays_at_once(s.producer(0));
    for (order, cap) in made.iter().filter(|_| waits_for_its_owner) {
        let settles = settles(s.producer(0), order, cap);
        let id = s.act(p(2), settles);
        s.told(id).unwrap();
        s.until("one state", 60_000, Sim::agree);
    }
    s.look_for(&mut [&mut buyer, &mut seller], [had[0] + 2, had[1] + 2]);
    let opened = s.openings(from);
    let [(seq, public)] = &opened[..] else { panic!("{} batches opened something", opened.len()) };
    assert_eq!(public.flow_items.len(), 2);
    // Four seats of five are up, and each gave its share for that batch, with its signature of the batch's inputs.
    assert_eq!(s.seals.opened.iter().filter(|o| o.1 == *seq).map(|o| o.0).collect::<BTreeSet<_>>().len(), 4);
    assert!(public.items.iter().all(|i| !serde_json::to_string(i).unwrap().contains("\"keeper_cap_hex\":\"")), "what reads an order is in no block");
    let goods = *buyer.notes[had[0]..].iter().find(|o| o.note.asset_id == amm::note_asset(usd(s.producer(0))) && o.note.amount > 0).expect("what it bought");
    let money = *seller.notes[had[1]..].iter().find(|o| o.note.asset_id == amm::note_asset(NATIVE) && o.note.amount > 0).expect("what it was paid");
    step(&format!("producer {} cleared two orders in batch {seq}", s.maker(*seq)), &s);
    let spends = [buyer.renew(s.producer(0), &goods), seller.renew(s.producer(0), &money)].map(|a| s.act(p(2), a));
    for id in spends {
        s.told(id).unwrap();
    }

    // A producer goes down when it has shown the seats the lock of a batch with an envelope in it. The others hold that lock too, and open the batch: the envelope is not lost.
    s.seals.all_but = Some(p(0));
    let (mut answer, nonce) = (None, s.account(&alice).nonce);
    for i in 0..12 {
        let (_, _, id) = s.sealed_pay(&alice, [p(i % 5), p(0)]);
        let r = s.told(id);
        if s.seals.died.is_some() {
            answer = Some(r);
            break;
        }
    }
    let (dead, at) = s.seals.died.expect("a producer that showed a lock");
    match answer.unwrap() {
        Ok(v) => assert_eq!(v["opened"], true),
        // The payment in it was for the ledger's next slot, and another block had that. The envelope's ticket is not what was wrong.
        Err(why) => assert!(!why.contains("was used") && !why.contains("another ticket"), "{why}"),
    }
    s.until("one state", 120_000, Sim::agree);
    assert!(s.account(&alice).nonce >= nonce);
    step(&format!("{dead:?} went down when it had shown the lock of batch {at}"), &s);
    s.up(dead);
    s.up(AWAY);
    s.until("all are back", 120_000, Sim::agree);
    let mut opened = false;
    for _ in 0..6 {
        let (_, _, id) = s.sealed_pay(&alice, [dead, p(0)]);
        opened = s.told(id).is_ok();
        if opened {
            break;
        }
    }
    assert!(opened, "envelopes are opened after that");
    let last = s.blocks().len() as u64;
    s.until("L1 has settled all of it", 240_000, |s| s.settled() >= last && s.agree());
    check_chain(&s);
    assert!(s.acts.iter().all(|a| !a.1.starts_with("Slash")));
    step("done", &s);
}

/// Every seat hears each message half a round late, for good, so nothing takes two answers of theirs within a round. Two private orders of the demo network's sizes and limits (a visitor's SOL up to tick
/// 62, the seeded maker's tokens down to tick 32) are paid all the same, and neither owner is told that its order was in a sum that was opened and is in no batch.
#[test]
fn two_private_orders_clear_when_the_seats_are_slow() {
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    let p = PeerId::Producer;
    s.until("a first batch", 200_000, |s| !s.blocks().is_empty() && s.agree());
    let (mut buyer, mut seller) = (Trader::new(1), Trader::new(2));
    let ids = [&mut buyer, &mut seller].map(|t| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) }).map(|a| s.act(p(0), a));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    s.look_for(&mut [&mut buyer, &mut seller], [2, 2]);
    s.weather.takes(&super::scenario::Step::Slow { who: (0..5).map(PeerId::Committee).collect(), by: 700, ms: super::scenario::ALWAYS });

    let gives = buyer.largest(NATIVE);
    let (buy, _, _) = buyer.offer_of_with(s.producer(0), FlowSide::Buy, &gives, SOL, 62, 1_000, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let first = s.act(p(1), buy);
    assert_eq!(s.told(first).unwrap()["waits"], true);
    s.until("one state", 60_000, Sim::agree);
    let gives = seller.largest(usd(s.producer(0)));
    let (sell, _, _) = seller.offer_of_with(s.producer(0), FlowSide::Sell, &gives, 100_000_000, 32, 1_000, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let second = s.act(p(3), sell);
    // Where a block has only one of them, or no quorum answered in time, the answer is that the order waits.
    let told = s.told(second);
    assert!(told.is_ok(), "{told:?}");
    s.until("both are paid", 240_000, |s| s.producer(0).head().unwrap().cleared.as_ref().is_some_and(|c| c.filled == 2));
}

/// A seat hears of every block and of no block's batch. It votes for no block with something in it, while the others, who have more than two thirds of the stake, lock those: what a batch has sealed its
/// lock opens, so whoever votes has read the batch. Once it is given the batches it votes for such blocks as the others do.
#[test]
fn a_seat_votes_for_no_block_whose_batch_it_has_not_read() {
    let mut s = Sim::new();
    let voted = |s: &Sim, b: &Block| s.votes(b.seq).iter().any(|v| v.1 == 1 && !v.3 && v.4 == hex::encode(&b.batch[..4]));
    // The locked blocks from here on that have a payment in them.
    let paid = |s: &mut Sim| {
        let from = s.blocks().len();
        let pay = s.pay(&user(0), [0x77; 32], 1_000_000, 0);
        let id = s.act(PeerId::Producer(0), pay);
        // One for a slot that another block had is refused.
        let _ = s.told(id);
        let full = |b: &&Block| s.producer(0).body(&b.batch).is_some_and(|x| !PublicPart::from_bytes(&x.public).unwrap().items.is_empty());
        s.blocks()[from..].iter().filter(full).cloned().collect::<Vec<_>>()
    };
    s.until("a batch", 60_000, |s| s.settled() >= 1 && s.agree());
    s.unread = Some(PeerId::Committee(1));
    let mut locked = vec![];
    for _ in 0..12 {
        locked.extend(paid(&mut s));
        if locked.len() >= 2 {
            break;
        }
    }
    s.run(5_000);
    assert!(locked.len() >= 2 && locked.iter().all(|b| s.heard[&1].contains_key(&b.header.root())), "it heard of {} blocks with payments", locked.len());
    assert!(locked.iter().all(|b| !voted(&s, b)), "it voted for a block whose batch it has not read");
    s.unread = None;
    s.until("one state", 120_000, Sim::agree);
    assert!((0..12).any(|_| paid(&mut s).iter().any(|b| voted(&s, b))), "it votes for none that it has read");
}

/// A producer was away for more batches than anybody keeps, and an envelope was opened meanwhile. It begins again at a later state, and is sent that envelope once more: everybody has it, for it is in a
/// batch. The members have given the ticket's keys and would vote for no batch with it, so it has to be in none.
#[test]
fn an_envelope_that_was_opened_while_a_producer_was_away_stops_nothing() {
    was_away_and_is_sent_a_used_ticket(false);
}

/// The same where the producers have turns and make a batch when there is something to do.
#[test]
fn an_envelope_that_was_opened_while_a_producer_was_away_stops_nothing_on_two_gears() {
    was_away_and_is_sent_a_used_ticket(true);
}

fn was_away_and_is_sent_a_used_ticket(two_gear: bool) {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear, ..options(&PUBLIC, 160, 16, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let gone = PeerId::Producer(1);
    s.nodes.insert(gone, None);
    let (ticket, sealed, id) = s.sealed_pay(&user(1), [PeerId::Producer(0), PeerId::Producer(2)]);
    assert_eq!(s.told(id).unwrap()["opened"], true, "ticket {ticket}");
    let blocks = |s: &Sim| s.producer(0).chain().unwrap().locked();
    let from = blocks(&s);
    while blocks(&s) < from + 75 {
        let n = blocks(&s);
        s.l1.deposit(SOL, &solana_key(&address(&user(3))), None).unwrap();
        s.until("one more batch", 400_000, |s| blocks(s) > n);
    }
    s.up(gone);
    s.until("one chain", 60_000, Sim::agree);
    assert!(s.producer(1).chain().unwrap().first() > from, "it took each batch, and knows the ticket by its own log");
    let again = s.act(gone, sealed);
    let was = blocks(&s);
    for _ in 0..20 {
        s.l1.deposit(SOL, &solana_key(&address(&user(3))), None).unwrap();
        s.run(10_000);
    }
    let refused = s.alerts.iter().filter(|a| a.1 == "batch_not_voted").count();
    assert!(matches!(s.replies.get(&again), Some(Err(e)) if e.contains("was used")), "{:?}", s.replies.get(&again));
    assert!(blocks(&s) > was + 10 && refused == 0, "nothing is locked any more");
}

/// Lock a real pair of admitted orders, losing all release replies.
fn locked_flow() -> Sim {
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    let p = PeerId::Producer;
    s.until("a first batch", 200_000, |s| !s.blocks().is_empty() && s.agree());
    let (mut buyer, mut seller) = (Trader::new(1), Trader::new(2));
    let ids = [&mut buyer, &mut seller].map(|t| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) }).map(|a| s.act(p(0), a));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    s.look_for(&mut [&mut buyer, &mut seller], [2, 2]);
    let gives = [buyer.largest(NATIVE), seller.largest(usd(s.producer(0)))];
    let (buy, _, _) = buyer.offer_of_with(s.producer(0), FlowSide::Buy, &gives[0], SOL, 62, 1_000, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let first = s.act(p(1), buy);
    assert_eq!(s.told(first).unwrap()["waits"], true);
    s.until("one state", 60_000, Sim::agree);
    let (sell, _, _) = seller.offer_of_with(s.producer(0), FlowSide::Sell, &gives[1], 100_000_000, 32, 1_000, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    // The members keep what opens the batch of the two.
    s.weather.now = s.now;
    s.weather.takes(&super::scenario::Step::Keeps { who: (0..5).map(PeerId::Committee).collect(), ms: 1 << 40 });
    let from = s.blocks().len() as u64;
    s.act(p(3), sell);
    let locked = |s: &Sim| {
        let n = s.producer(2);
        let k = n.chain().unwrap();
        (from..k.locked()).any(|q| k.block(q).and_then(|b| n.body(&b.batch)).is_some_and(|b| !PublicPart::from_bytes(&b.public).unwrap().flow_items.is_empty()))
    };
    s.until("a lock of their sum", 400_000, locked);
    s
}

/// Three operators of 70 stake open. Another three of 65 cannot. The
/// first operator restarts with its release on disk and no producer has
/// seen that release. Its full answer must survive, byte for byte.
#[test]
fn weighted_flow_consumes_extra_seats_after_member_restart() {
    use panzk_zkvm::solana_squared::flow_curve::{FlowBatchShare, reconstruct_excess_demand};
    let mut s = locked_flow();
    s.seals.flow = Some(FlowTrace::default());
    let got_reply = |s: &Sim| s.seals.flow.as_ref().unwrap().first.is_some();
    s.until("a complete member reply", 60_000, got_reply);
    let before = s.seals.flow.as_mut().unwrap().first.take().unwrap();
    let owner = PeerId::Committee(0);
    s.nodes.insert(owner, None);
    s.up(owner);
    s.until("the restarted member replies again", 60_000, got_reply);
    let after = s.seals.flow.as_ref().unwrap().first.as_ref().unwrap();
    assert!(before == *after, "the restarted member changed its signed reply");
    let seq = before.0;

    // Only operators 0,1,3 can reach a producer. Their extra seats
    // are necessary even if every physical operator were counted once.
    s.weather.clears();
    s.weather.takes(&super::scenario::Step::Keeps { who: [2, 4].map(PeerId::Committee).to_vec(), ms: 1 << 40 });
    s.until("the quorum clears both orders", 240_000, |s| {
        s.seals.flow.as_ref().unwrap().receipt.is_some()
            && s.producer(0).head().unwrap().cleared.as_ref().is_some_and(|c| c.seq == seq && c.filled == 2)
    });
    let public = s.seals.flow.take().unwrap().receipt.unwrap();
    let env = s.producer(0).env();
    let pool = env.pool.as_ref().unwrap();
    let seats = pool.flow_seating.as_ref().unwrap();
    let key = pool.flow_key.as_ref().unwrap();
    let owned = |i| seats.of(i).len();
    assert!(owned(0) + owned(1) + owned(4) < seats.threshold as usize);
    let expected: Vec<_> = [0, 1, 3].into_iter().flat_map(|m| seats.of(m)).collect();
    assert!(seats.threshold > 5 && expected.len() >= seats.threshold as usize);
    let rows: Vec<_> = public.flow_shares_hex.iter().map(|b| FlowBatchShare::from_bytes(b).unwrap()).collect();
    assert!(rows.iter().map(|x| u32::from(x.seat)).eq(expected));
    let (sum, _) = solana_squared_node::inputs::sum_of(env, &public).unwrap().unwrap();
    assert!(reconstruct_excess_demand(key, &sum, seq, &rows[..3]).is_err());
    let demand = reconstruct_excess_demand(key, &sum, seq, &rows).unwrap();
    assert!(demand.clearable_volume_at(50) > 0);
}

/// A producer starts again with a locked batch of two private orders that it has not opened. Until it has, it says to nobody that no batch pays them.
#[test]
fn nobody_calls_an_order_shut_before_its_batch_is_opened() {
    let mut s = locked_flow();
    let p = PeerId::Producer;
    s.run(1_000);
    s.nodes.insert(p(2), None);
    s.up(p(2));
    s.run(3_000);
    let id = s.ask(p(2), RpcRequest::GetDeskState);
    let desk = s.told(id).unwrap();
    let window = desk["window"].as_array().unwrap();
    assert!(!window.is_empty() && window.iter().all(|w| w["shut"].is_null()), "{window:?}");
    s.weather.clears();
    s.until("both are paid", 240_000, |s| s.producer(2).head().unwrap().cleared.as_ref().is_some_and(|c| c.filled == 2));
}

/// Row 6: a producer goes down right after locking a batch of private orders (`seals.all_but`),
/// before opening it. When it comes back, L1 has settled the batch and nobody sends releases for it
/// any more (`Keeps`, matching a producer that lacks `flow_caps` after settlement). It must take the
/// certified settled strip (or `FetchWhole` when more than `2 * whole_every` batches behind) instead
/// of wedging forever on `self.flight`.
fn settled_private_batch_unblocks_flight(two_gear: bool, behind_batches: u64) {
    let dir = tempfile::tempdir().unwrap();
    let max_seqs = (behind_batches + 96).max(96);
    let o = KeygenOptions { two_gear, ..options(&PUBLIC, max_seqs, 16, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    let p = PeerId::Producer;
    s.until("a first batch", 200_000, |s| !s.blocks().is_empty() && s.agree());
    let (mut buyer, mut seller) = (Trader::new(1), Trader::new(2));
    let ids = [&mut buyer, &mut seller]
        .map(|t| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) })
        .map(|a| s.act(p(0), a));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    s.look_for(&mut [&mut buyer, &mut seller], [2, 2]);

    // Take the first producer != p(0) down the instant it locks the batch with private orders and asks for releases.
    s.seals.all_but = Some(p(0));
    let gives = [buyer.largest(NATIVE), seller.largest(usd(s.producer(0)))];
    let (buy, _, _) = buyer.offer_of(s.producer(0), FlowSide::Buy, &gives[0], SOL, 62, 1_000);
    let (sell, _, _) = seller.offer_of(s.producer(0), FlowSide::Sell, &gives[1], 100_000_000, 32, 1_000);
    s.act(p(1), buy);
    s.act(p(3), sell);

    s.until("a producer went down after locking the private batch", 240_000, |s| s.seals.died.is_some());
    let (away, seq) = s.seals.died.unwrap();
    s.seals.all_but = None;
    s.until("the others settle it", 240_000, |s| s.settled() > seq);
    if behind_batches > 1 {
        let target = seq + behind_batches;
        let locked_now = |s: &Sim| s.producer(0).chain().unwrap().locked();
        while locked_now(&s) <= target {
            let n = locked_now(&s);
            s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
            s.until("one more batch", 400_000, |s| locked_now(s) > n);
        }
        s.until("L1 settles past target", 240_000, |s| s.settled() > target);
    }
    s.run(5_000);

    // Block committee releases so `away` cannot open `seq` from its flight and must take the settled strip/state.
    s.weather.now = s.now;
    s.weather.takes(&super::scenario::Step::Keeps { who: (0..5).map(PeerId::Committee).collect(), ms: 120_000 });
    s.up(away);
    assert_eq!(s.nodes[&away].as_ref().unwrap().head().unwrap().seq, seq, "must restart at the locked unopened batch");
    s.until("restarted producer recovers past settled private batch", 90_000, |s| {
        s.nodes[&away].as_ref().unwrap().head().unwrap().seq > seq
    });
    s.until("restarted producer agrees with network", 120_000, Sim::agree);
}

#[test]
fn a_settled_private_batch_unblocks_in_flight_producer_on_two_gears() {
    settled_private_batch_unblocks_flight(true, 1);
}

#[test]
fn a_settled_private_batch_unblocks_in_flight_producer_on_lottery() {
    settled_private_batch_unblocks_flight(false, 1);
}

#[test]
fn a_settled_private_batch_unblocks_in_flight_producer_via_whole_state() {
    settled_private_batch_unblocks_flight(true, 132);
}

/// A producer goes down with a locked batch in flight and is away for more batches than anybody keeps. The members' answers about that batch come when its chain begins at a later block already, and by that it
/// can check none of them.
#[test]
fn a_batch_in_flight_from_before_its_chain_began_holds_up_nobody() {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear: true, ..options(&PUBLIC, 160, 16, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    let p = PeerId::Producer;
    s.until("a first batch", 200_000, |s| !s.blocks().is_empty() && s.agree());
    let (mut buyer, mut seller) = (Trader::new(1), Trader::new(2));
    let ids = [&mut buyer, &mut seller].map(|t| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) }).map(|a| s.act(p(0), a));
    ids.into_iter().for_each(|id| drop(s.told(id).unwrap()));
    s.look_for(&mut [&mut buyer, &mut seller], [2, 2]);
    // The one that will be away hears nothing of what opens a batch.
    let away = p(4);
    let gives = [buyer.largest(NATIVE), seller.largest(usd(s.producer(0)))];
    let (buy, _, _) = buyer.offer_of(s.producer(0), FlowSide::Buy, &gives[0], SOL, 62, 1_000);
    let (sell, _, _) = seller.offer_of(s.producer(0), FlowSide::Sell, &gives[1], 100_000_000, 32, 1_000);
    let from = s.blocks().len() as u64;
    let keeps = |s: &mut Sim| {
        s.weather.now = s.now;
        s.weather.takes(&super::scenario::Step::Keeps { who: (0..5).map(PeerId::Committee).collect(), ms: 1 << 40 });
    };
    keeps(&mut s);
    s.act(p(1), buy);
    s.act(p(3), sell);
    // It goes down when it has the lock of the batch with the sum, and has not opened it.
    let summed = |s: &Sim| {
        let n = s.nodes[&p(4)].as_ref().unwrap();
        let k = n.chain().unwrap();
        (from..k.locked()).find(|q| k.block(*q).and_then(|b| n.body(&b.batch)).is_some_and(|b| !PublicPart::from_bytes(&b.public).unwrap().flow_items.is_empty()) && n.head().unwrap().seq <= *q)
    };
    s.until("a lock of their sum that it has not opened", 240_000, |s| summed(s).is_some());
    let seq = summed(&s).unwrap();
    s.falls(away, false, 1 << 40);
    s.weather.clears();
    s.until("the others settle it", 240_000, |s| s.settled() > seq + 1 || s.settled() > seq);
    // It begins again at a later block then, and has none of that batch's own.
    while s.blocks().len() as u64 <= seq + 70 {
        let n = s.blocks().len();
        s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
        s.until("one more batch", 400_000, |s| s.blocks().len() > n);
    }
    s.until("L1 has it", 240_000, |s| s.settled() + 2 >= s.blocks().len() as u64);
    // The answers about the old batch come when its chain begins later already.
    keeps(&mut s);
    s.up(away);
    s.until("its chain begins later", 60_000, |s| s.nodes[&p(4)].as_ref().unwrap().chain().unwrap().first() > seq);
    s.weather.clears();
    s.until("it has the state", 90_000, |s| s.nodes[&p(4)].as_ref().unwrap().head().unwrap().seq + 3 > s.settled());
}

/// Five producers of equal stake have one seat of Flow each, and every one has a share for a batch of any number. So private orders do not end with the numbers that the first deal has share proofs for: a pair
/// is paid well past them, and another after a producer began again. With other seats they do end ([`weighted_flow_retry_at_the_end_of_the_proof_window`]).
#[test]
fn equal_producers_take_private_orders_past_the_first_deal() {
    use panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow;
    const END: u64 = 8;
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear: true, drawn: Some([51; 32]), lease_slots: 3_000, ..options(&[20; 5], END, 5, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    s.fixed_link_ms = Some(50);
    s.l1_slot_ms = 400;
    let caught_up = |s: &Sim| s.agree() && s.settled() == s.producer(0).head().unwrap().seq;
    let p = PeerId::Producer(0);
    s.until("a first batch", 200_000, |s| !s.blocks().is_empty() && caught_up(s));
    let mut people = [1, 2, 3, 4].map(Trader::new);
    for id in people.each_mut().map(|t| s.act(p, MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) })) {
        s.told(id).unwrap();
    }
    s.look_for(&mut people.each_mut(), [2; 4]);
    for (pair, past) in [([0, 1], END + 3), ([2, 3], END + 8)] {
        while s.producer(0).head().unwrap().seq < past {
            let before = s.producer(0).head().unwrap().seq;
            s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
            s.until("one more batch", 240_000, |s| s.producer(0).head().unwrap().seq > before && caught_up(s));
        }
        let at = s.producer(0).status();
        assert_eq!((&at["flow_window"]["covered"], &at["flow_window"]["refused"]), (&false.into(), &serde_json::Value::Null), "{at}");
        let (buy, _, _) = people[pair[0]].offer_of_with(s.producer(0), FlowSide::Buy, &people[pair[0]].largest(NATIVE), SOL, 62, 1_000, TradeNow);
        let first = s.act(p, buy);
        assert_eq!(s.told(first).unwrap()["waits"], true);
        s.until("the resting bid", 60_000, caught_up);
        let (sell, _, _) = people[pair[1]].offer_of_with(s.producer(0), FlowSide::Sell, &people[pair[1]].largest(usd(s.producer(0))), 100_000_000, 32, 1_000, TradeNow);
        let second = s.act(p, sell);
        assert!(s.told(second).unwrap()["clearing_tick"].is_number());
        let cleared = s.producer(0).head().unwrap().cleared.clone().unwrap();
        assert!(cleared.seq >= past && cleared.filled == 2, "batch {} filled {}", cleared.seq, cleared.filled);
        println!("two private orders paid in batch {}, the deal's share proofs end at {END}", cleared.seq);
        s.until("L1 has it", 240_000, |s| s.settled() > cleared.seq && s.producer(0).status()["unsettled"] == 0);
        s.nodes.insert(p, None);
        s.up(p);
        s.until("one state again", 120_000, caught_up);
    }
}

/// The last covered sum and its successor are consecutive logical headers.
/// A client that missed the answer gets that same result on both sides
/// of a producer restart. The next order has a genuinely unspent note.
#[test]
fn weighted_flow_retry_at_the_end_of_the_proof_window() {
    use panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow;
    const END: u64 = 8;
    // A lottery winner may already have made an empty block for the
    // next number when the locked heads agree. Use the CLI's on-demand
    // producers and let each deposit settle before submitting more work.
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        two_gear: true, drawn: Some([51; 32]), lease_slots: 3_000,
        ..options(&PUBLIC, END, 16, dir.path())
    };
    let mut s = Sim::configured(dir, o, None);
    s.fixed_link_ms = Some(50);
    s.l1_slot_ms = 400;
    let caught_up = |s: &Sim| s.agree() && s.settled() == s.producer(0).head().unwrap().seq;
    let p = PeerId::Producer(0);
    s.until("a first batch", 200_000, |s| !s.blocks().is_empty() && caught_up(s));
    let (mut buyer, mut seller, mut other) = (Trader::new(1), Trader::new(2), Trader::new(3));
    for id in [&mut buyer, &mut seller, &mut other].map(|t| {
        s.act(p, MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) })
    }) {
        s.told(id).unwrap();
    }
    s.look_for(&mut [&mut buyer, &mut seller, &mut other], [2, 2, 2]);
    let (buy, _, _) = buyer.offer_of_with(s.producer(0), FlowSide::Buy, &buyer.largest(NATIVE), SOL, 62, 1_000, TradeNow);
    let first = s.act(p, buy);
    assert_eq!(s.told(first).unwrap()["waits"], true);
    s.until("the resting bid", 60_000, caught_up);
    // Empty sums consume proof numbers too. Bring all producers to the
    // last one before allowing the crossing offer onto the network.
    while s.producer(0).head().unwrap().seq < END - 1 {
        let before = s.producer(0).head().unwrap().seq;
        s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
        s.until("one more batch", 240_000, |s| s.producer(0).head().unwrap().seq > before && caught_up(s));
    }
    assert_eq!(s.producer(0).head().unwrap().seq, END - 1);
    let at = s.producer(0).status();
    assert_eq!(at["flow_window"]["end_exclusive"], END.to_string());
    assert_eq!(at["flow_window"]["next_seq"], (END - 1).to_string());
    assert_eq!(at["flow_window"]["covered"], true);
    assert!(at["flow_window"]["refused"].is_null(), "{at}");
    let (sell, _, _) = seller.offer_of_with(s.producer(0), FlowSide::Sell, &seller.largest(usd(s.producer(0))), 100_000_000, 32, 1_000, TradeNow);
    let (fresh, _, _) = other.offer_of_with(s.producer(0), FlowSide::Buy, &other.largest(NATIVE), SOL, 62, 1_000, TradeNow);
    let id = s.act(p, sell.clone());
    let lost = s.told(id).unwrap();
    assert!(lost["clearing_tick"].is_number(), "{lost:?}");
    s.replies.remove(&id);
    let head = s.producer(0).head().unwrap();
    assert_eq!(head.seq, END);
    assert!(head.cleared.as_ref().is_some_and(|c| c.seq == END - 1 && c.filled == 2));
    let spent = head.spent.len();
    let post = head.ledger.commitment();
    let retry = s.act(p, sell.clone());
    assert_eq!(s.told(retry).unwrap(), lost);
    s.until("producer recorded the settled step", 240_000, |s| {
        s.settled() >= END && s.producer(0).status()["unsettled"] == 0
    });
    s.nodes.insert(p, None);
    s.up(p);
    let retry = s.act(p, sell.clone());
    assert_eq!(s.told(retry).unwrap(), lost);
    let mut altered = sell;
    if let MempoolAction::FlowCurveOrder { until, .. } = &mut altered { *until += 1; }
    let id = s.act(p, altered);
    assert!(s.told(id).is_err());
    let id = s.act(p, fresh);
    let refused = s.told(id).unwrap_err();
    assert!(refused.contains("no private order"), "{refused}");
    assert_eq!(s.producer(0).status()["flow_window"]["covered"], false);
    let after = s.producer(0).head().unwrap();
    assert_eq!(after.seq, END);
    assert_eq!(after.spent.len(), spent);
    assert_eq!(after.ledger.commitment(), post);
}
