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

    fn sealed(&self, n: u64) -> usize {
        self.audit.sealed.iter().filter(|v| v.1 == n).map(|v| v.0).collect::<BTreeSet<_>>().len()
    }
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
        };
        s.feed(PeerId::Committee(to), NodeIn::Net { from: PeerId::Committee(3), msg });
    }
    s.until("the sequencer", 30_000, |s| s.open().is_some());
    s.step_on(1);
    assert!(s.audit.votes.iter().all(|v| v.ballot.batch != b.root()));
}

/// Nobody sends the sequencer the payment but a member, and it is in the batch that the member named. A sequencer that has no lists goes on without the seal of the batch that lacks one, and with the
/// seals of the others.
#[test]
fn what_a_member_lists_is_in_the_batch_or_the_batch_has_no_seal() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 13, 0, None);
    s.until("a first batch", 30_000, |s| s.open().is_some());
    s.step_on(1);
    let nonce = |s: &Sim, u: usize| s.account(&user(u)).nonce;

    let (n, had) = (s.list(1, 0), nonce(&s, 0));
    s.all_have(n);
    assert_eq!(s.step_on(1), n - 1);
    assert_eq!(nonce(&s, 0), had, "it is not good before its batch");
    s.until("the listed payment", 60_000, |s| s.account(&user(0)).nonce == had + 1);
    assert!(s.sealed(n) >= 3);

    s.step_on(1);
    s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::InclusionList { .. })));
    let (n, had) = (s.list(2, 2), nonce(&s, 2));
    s.all_have(n);
    assert_eq!(s.step_on(1), n - 1);
    assert_eq!(s.step_on(1), n);
    assert_eq!((nonce(&s, 2), s.sealed(n)), (had, 0));
    assert!(s.sealed(n - 1) >= 3);
    // The payment was good in that batch alone, so the members ask for it no more.
    s.cuts.clear();
    let next = s.step_on(1);
    assert!(next == n + 1 && s.sealed(next) >= 3);
    s.until("L1 has settled all of it", 120_000, |s| s.vault().seq > next);
}
