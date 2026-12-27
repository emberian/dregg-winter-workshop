// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a member has the sequencer take in, and what the members do where it does not.

use super::*;

impl Sim {
    fn answer(&mut self, id: u64) -> Result<Value, String> {
        self.until("an answer", 60_000, |s| s.replies.contains_key(&id));
        self.replies[&id].clone()
    }

    /// Have a batch made, with a payment of `u` in it.
    pub(super) fn step_on(&mut self, u: usize) -> u64 {
        let id = self.submit(self.pay(&user(u), recipient(0x90), 1_000, 0));
        self.answer(id).unwrap();
        let seq = self.receipt(id).unwrap().seq;
        self.until("the next batch is open", 60_000, |s| s.open().is_some_and(|n| n > seq));
        self.members("the state after it", |of| of("state_seq").parse::<u64>().is_ok_and(|n| n > seq));
        seq
    }

    /// Wait until the status of every member is so. `ok` is given what stands behind a key.
    fn members(&mut self, what: &str, ok: impl Fn(&dyn Fn(&str) -> String) -> bool) {
        for i in 0..4 {
            let mut is = false;
            for _ in 0..400 {
                let id = self.ask(PeerId::Committee(i), RpcRequest::Status);
                let told = self.answer(id).unwrap().to_string();
                is = ok(&|key| told.split(&format!("\"{key}\":")).nth(1).and_then(|v| v.split([',', '}']).next()).unwrap_or("").to_string());
                if is {
                    break;
                }
                self.run(TICK);
            }
            assert!(is, "member {i}: {what}");
        }
    }

    /// Give member `i` a payment of `u`, signed for the batch that it is listed for. That batch's number.
    pub(super) fn list(&mut self, i: u32, u: usize) -> u64 {
        let action = self.pay_in(self.slot() + 1, &user(u), recipient(0xA0), SOL, 0);
        let id = self.ask(PeerId::Committee(i), RpcRequest::ListAction { action });
        let v = self.answer(id).unwrap();
        assert_eq!(v["from_slot"], (self.slot() + 1).to_string());
        v["from_batch"].as_str().unwrap().parse().unwrap()
    }

    /// Wait until every member has a list for batch `n`.
    fn all_have(&mut self, n: u64) {
        self.members("a list for the batch", |of| of(&n.to_string()) == "1");
    }

}

/// A seat shows another a batch that was, under a number that no batch has yet. The other asks nobody for the ones before that number: no quorum has said that there are any.
#[test]
fn a_seat_sends_no_member_after_batches_that_nobody_made() {
    use std::{cell::RefCell, rc::Rc};
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 13, 0, None);
    let (was, asked) = (Rc::new(RefCell::new(None)), Rc::new(RefCell::new(BTreeSet::new())));
    let (keeps, notes) = (was.clone(), asked.clone());
    s.cuts.push(Box::new(move |from, _, m| {
        match m {
            WireMsg::CertifySettledBatch { .. } => drop(keeps.borrow_mut().replace(m.clone())),
            WireMsg::SampleDa { seq, .. } if from == PeerId::Committee(0) => drop(notes.borrow_mut().insert(*seq)),
            _ => {}
        }
        false
    }));
    s.until("a first batch", 30_000, |s| s.open().is_some());
    s.step_on(1);
    let mut msg = was.borrow_mut().take().expect("a batch that the members were asked to sign");
    let WireMsg::CertifySettledBatch { at_seq, .. } = &mut msg else { unreachable!() };
    *at_seq = c.manifest.shares().numbers(0).end - 1;
    let next = s.open().expect("nothing is being made");
    asked.borrow_mut().clear();
    s.feed(PeerId::Committee(0), NodeIn::Net { from: PeerId::Committee(3), msg });
    s.run(10_000);
    assert!(asked.borrow().iter().all(|n| *n < next), "it asks for {:?}, and the next batch is {next}", asked.borrow());
}

/// One seat sends the others an empty batch of its own for the first number, in the last round there is. The ledger goes on.
#[test]
fn a_seat_that_proposes_stops_nothing() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 13, 0, None);
    let lane = s.com.lane(0, c.manifest.max_rounds - 1);
    let (b, a) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], [9; 50]).unwrap();
    for to in 0..3 {
        let msg = WireMsg::ProposeBlind {
            lane_hex: hex::encode(lane.bytes()),
            batch_wire_hex: hex::encode(encode_blind_batch(&b)),
            availability_wire_hex: hex::encode(solana_squared_node::wire::encode_availability(&a)),
            valid_polka_hex: None,
            public_hex: None,
        };
        s.feed(PeerId::Committee(to), NodeIn::Net { from: PeerId::Committee(3), msg });
    }
    s.until("the sequencer", 30_000, |s| s.open().is_some());
    s.step_on(1);
    assert!(s.audit.votes.iter().all(|v| v.ballot.batch != b.root()));
}

/// A censored proposal gets no quorum. Once lists reach the producer it
/// replaces the proposal in a fresh round, preserving the signed slot.
#[test]
fn what_a_member_lists_is_in_the_batch_that_it_names() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 13, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    s.step_on(1);
    let nonce = |s: &Sim, u: usize| s.account(&user(u)).nonce;

    let (n, had) = (s.list(1, 0), nonce(&s, 0));
    s.all_have(n);
    let ask = RpcRequest::FeeQuote { bytes: 320, trace_bits: 1_000_001, tip: 7, risk: Some(u64::MAX), sealed: true };
    let id = s.ask(SEQ, ask);
    let q = s.answer(id).unwrap();
    assert_eq!(q["bytes"], "576");
    assert_eq!(q["desk"]["answer"], "Sequenced");
    let part = |name: &str| q[name].as_str().unwrap().parse::<u64>().unwrap();
    assert_eq!(part("max_fee"), part("data") + part("proving") + part("margin") + 7 + part("void_reserve"));
    assert_eq!(s.step_on(1), n - 1);
    assert_eq!(nonce(&s, 0), had, "it is not good before its batch");
    s.until("the listed payment", 60_000, |s| s.account(&user(0)).nonce == had + 1);

    s.step_on(1);
    s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::InclusionList { .. })));
    let had = nonce(&s, 2);
    let balance = net(&s.account(&user(2)).port, 0);
    let high = s.pay_with(s.slot() + 1, &user(2), recipient(0xA0), SOL, 0, 50_000);
    let id = s.ask(PeerId::Committee(2), RpcRequest::ListAction { action: high.clone() });
    let n = s.answer(id).unwrap()["from_batch"].as_str().unwrap().parse::<u64>().unwrap();
    s.all_have(n);
    assert_eq!(s.step_on(1), n - 1);
    let low = s.pay_with(s.slot(), &user(2), recipient(0xA1), SOL, 0, 500);
    // Observe the proposal itself so a producer that simply waited for
    // the list cannot pass this test.
    let sent = std::rc::Rc::new(std::cell::Cell::new(false));
    let seen = sent.clone();
    let first = low.clone();
    s.cuts.push(Box::new(move |from, _, msg| {
        if from == SEQ && let WireMsg::ProposeBlind { batch_wire_hex, valid_polka_hex, public_hex: Some(bytes), .. } = msg {
            let b = decode_blind_batch(&hex::decode(batch_wire_hex).unwrap()).unwrap();
            if b.lane.seq == n && b.lane.round == 0 {
                let public = solana_squared_node::book::PublicPart::from_bytes(bytes.as_slice()).unwrap();
                assert!(valid_polka_hex.is_none());
                assert!(public.items.iter().any(|i| i.action == first));
                assert!(!public.items.iter().any(|i| i.action == high));
                seen.set(true);
            }
        }
        false
    }));
    s.submit(low);
    s.run(3_000);
    assert!(sent.get(), "no censoring proposal");
    assert_eq!(nonce(&s, 2), had);
    assert!(s.audit.votes.iter().all(|v| v.ballot.lane.seq != n));
    s.cuts.clear();
    s.until("a fresh round includes the high fee", 60_000, |s| s.account(&user(2)).nonce == had + 1);
    assert_eq!(balance - net(&s.account(&user(2)).port, 0), i128::from(SOL + 50_000));
    assert!(s.audit.votes.iter().any(|v| v.ballot.lane.seq == n && v.ballot.lane.round > 0));
    s.until("the replacement locked", 60_000, |s| s.open().is_some_and(|b| b > n));
    let next = s.step_on(1);
    assert_eq!(next, n + 1);
    s.until("L1 has settled all of it", 120_000, |s| s.vault().seq > next);
}
