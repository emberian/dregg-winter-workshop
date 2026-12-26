// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private orders and envelopes where many producers make the blocks: whoever wins a slot has a quorum of the stake seal its inputs before the seats open anything of them.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test --profile measure -p solana-squared-node --test samasika_consensus private:: -- --nocapture

use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::shielded_amm as amm;
use serde_json::json;
use solana_squared_node::book::PublicPart;
use solana_squared_node::note_history::Told;

use super::trader::{Trader, asks_ticket, envelope, usd};
use super::*;

/// The stakes of the public network, in least bonds.
const PUBLIC: [u64; 5] = [30, 25, 20, 15, 10];
/// The seat with the least stake.
const AWAY: PeerId = PeerId::Committee(4);

/// What was said of batches' inputs, and that nobody opened any before a quorum had sealed them.
#[derive(Default)]
pub struct Seals {
    /// The signature that each seat sent of each batch's inputs.
    votes: BTreeMap<(u32, u64), String>,
    /// Who opened something of which batch, and for whom.
    opened: BTreeSet<(u32, u64, PeerId)>,
    /// What each producer asked the seats to sign, and what it showed them as signed.
    asked: BTreeMap<(PeerId, u64), WireMsg>,
    sealed: BTreeMap<(PeerId, u64), WireMsg>,
    /// Any other producer goes down when it has a seal and the seats have heard of it.
    all_but: Option<PeerId>,
    died: Option<(PeerId, u64)>,
}

impl Seals {
    pub fn sent(&mut self, from: PeerId, to: PeerId, msg: &WireMsg) {
        let PeerId::Committee(m) = from else { return };
        match msg {
            WireMsg::CastAnchorVote { seq, vote_wire_hex } => {
                let was = self.votes.entry((m, *seq)).or_insert_with(|| vote_wire_hex.clone());
                assert_eq!(was, vote_wire_hex, "seat {m} sealed two inputs of batch {seq}");
            }
            WireMsg::AnchorOpened { seq, member, flow_share_hex, tickets_hex, .. } => {
                assert_eq!(*member, m);
                assert!(flow_share_hex.is_some() || tickets_hex.is_some());
                let stake: u64 = (0..5).filter(|m| self.votes.contains_key(&(*m, *seq))).map(|m| PUBLIC[m as usize]).sum();
                assert!(3 * stake > 2 * PUBLIC.iter().sum::<u64>(), "seat {m} opened batch {seq} when {stake} of 100 had sealed it");
                self.opened.insert((m, *seq, to));
            }
            _ => {}
        }
    }

    /// Whether the producer goes down after this.
    pub fn told(&mut self, from: PeerId, msg: &WireMsg) -> bool {
        match msg {
            WireMsg::ProposeAnchor { seq, .. } => drop(self.asked.insert((from, *seq), msg.clone())),
            WireMsg::AnchorSealed { seq, .. } => {
                self.sealed.insert((from, *seq), msg.clone());
                // It told the seats first, and the producers hear nothing.
                if self.all_but.is_some_and(|p| p != from) && self.died.is_none() {
                    self.died = Some((from, *seq));
                    return true;
                }
            }
            _ => {}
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

    fn maker(&self, seq: u64) -> usize {
        who(self, &self.blocks()[seq as usize].producer)
    }

    /// The batch, among those from `from` on, that opened something, and what it says it took in.
    fn openings(&self, from: u64) -> Vec<(u64, PublicPart)> {
        let all = (from..self.blocks().len() as u64).filter(|n| self.producer(0).body(&self.blocks()[*n as usize].batch).is_some());
        all.map(|n| (n, PublicPart::from_bytes(&self.body(n).public).unwrap())).filter(|b| b.1.opens()).collect()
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

/// Five producers of unequal stake take turns, and the seat with the least stake is away. Whoever wins the slot, what is in envelopes is paid, two private orders cross, and each trader is paid two notes, which it spends after.
/// The seats sign one set of inputs a batch, for a producer that shows it won the slot, and tell nobody else what they open. When a producer goes down with what they opened, nothing opens that again, the
/// others hear of it from the seats, and private trade goes on.
#[test]
fn whoever_wins_the_slot_has_the_stake_seal_what_it_opens() {
    let start = Instant::now();
    let mut s = Sim::staked(&PUBLIC, 96, None, 16);
    let step = |what: &str, s: &Sim| println!("{:>6.1?} {:>7} ms: {what}; batch {}, {} on L1", start.elapsed(), s.now, s.blocks().len(), s.settled());
    assert_eq!((s.manifest.ticket_slab.as_ref().unwrap().tickets, s.manifest.ticket_slab.as_ref().unwrap().threshold), (256, 4));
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
    let mut cleared = false;
    for _ in 0..6 {
        let (buy, _) = buyer.offer(s.producer(0), FlowSide::Buy, SOL, 80);
        let first = s.act(p(1), buy);
        assert_eq!(s.told(first).unwrap()["waits"], true);
        assert!(s.openings(from).is_empty());
        s.until("one state", 60_000, Sim::agree);
        let (sell, _) = seller.offer(s.producer(0), FlowSide::Sell, 200_000_000, 50);
        let second = s.act(p(3), sell);
        match s.told(second) {
            Ok(sold) => {
                assert!(sold["money"].is_string() && sold["goods"].is_string(), "{sold}");
                cleared = true;
            }
            // The block that they were opened for may have lost its number to another. Then no batch has them, and each is offered anew.
            Err(e) => {
                assert!(e.contains("in a sum that was opened"), "{e}");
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
    s.look_for(&mut [&mut buyer, &mut seller], [had[0] + 2, had[1] + 2]);
    let opened = s.openings(from);
    let [(seq, public)] = &opened[..] else { panic!("{} batches opened something", opened.len()) };
    assert_eq!((public.flow_items.len(), public.flow_shares_hex.len()), (2, 4));
    assert!(public.items.iter().all(|i| !serde_json::to_string(i).unwrap().contains("\"keeper_cap_hex\":\"")), "what reads an order is in no block");
    let goods = *buyer.notes[had[0]..].iter().find(|o| o.note.asset_id == amm::note_asset(usd(s.producer(0))) && o.note.amount > 0).expect("what it bought");
    let money = *seller.notes[had[1]..].iter().find(|o| o.note.asset_id == amm::note_asset(NATIVE) && o.note.amount > 0).expect("what it was paid");
    step(&format!("producer {} cleared two orders in batch {seq}", s.maker(*seq)), &s);
    let spends = [buyer.renew(s.producer(0), &goods), seller.renew(s.producer(0), &money)].map(|a| s.act(p(2), a));
    for id in spends {
        s.told(id).unwrap();
    }

    // Each seat opened it for the producer that made it and for nobody else, also when another one shows the seal.
    let maker = p(s.maker(*seq) as u32);
    assert!(s.seals.opened.iter().filter(|o| o.1 == *seq).all(|o| o.2 == maker));
    let (seal, asked, other) = (s.seals.sealed[&(maker, *seq)].clone(), s.seals.asked[&(maker, *seq)].clone(), p((s.maker(*seq) as u32 + 1) % 5));
    let given = s.seals.opened.len();
    s.feed(PeerId::Committee(0), NodeIn::Net { from: other, msg: seal });
    assert_eq!(s.seals.opened.len(), given);
    // Who won no slot has nothing sealed: neither without a proof, nor with that of another's slot.
    s.until("one state", 60_000, Sim::agree);
    let next = s.blocks().len() as u64;
    let WireMsg::ProposeAnchor { inputs_hex, won_hex, .. } = asked else { unreachable!() };
    for won_hex in [None, won_hex] {
        s.feed(PeerId::Committee(0), NodeIn::Net { from: other, msg: WireMsg::ProposeAnchor { seq: next, inputs_hex: inputs_hex.clone(), won_hex } });
    }
    assert!(!s.seals.votes.contains_key(&(0, next)));

    // A producer goes down when the seats have heard its seal, and the envelope is opened for nobody.
    s.seals.all_but = Some(p(0));
    let mut lost = None;
    for i in 0..12 {
        let (_, _, id) = s.sealed_pay(&alice, [p(i % 5), p(0)]);
        let r = s.told(id);
        if s.seals.died.is_some() {
            lost = Some(r);
            break;
        }
    }
    let (dead, at) = s.seals.died.expect("a producer with a seal");
    let why = lost.unwrap().unwrap_err();
    assert!(why.contains("was used"), "{why}");
    step(&format!("{dead:?} went down with the seal of batch {at}"), &s);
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
