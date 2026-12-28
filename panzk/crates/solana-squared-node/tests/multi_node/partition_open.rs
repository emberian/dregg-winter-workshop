// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the public gateway on a disposable proof vault. The opening
//! needs no secret. A different client funds and signs a real hall bid.
use super::*;
use panzk_zkvm::solana_squared::{
    partition_key::{Basis, MarketKey},
    step::{Keys, closing::Place},
    venue_circuit::general::{hall, partition, partition_feed::Anchor},
};
use solana_squared_node::{claims::ClaimsConfig, markets::{MarketsEnv, bearer::{self, Action, Order}}};

fn check(n: &Net, at: Root, vk: Root, commitment: Root, lamports: u64) {
    let shown = n.shown(&at);
    let a = shown.account.as_vk().unwrap();
    assert_eq!((a.vk, a.commitment, a.floor, shown.lamports), (wide(&vk), wide(&commitment), None, lamports));
}

#[test]
fn a_stranger_opens_a_partition_and_another_bids_through_the_gateway() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("enrolled.json");
    let reporters = [1,2,3].map(|i| home_of(&Keys::new([i;32]).vk(), None, &COMMITMENT, 0));
    let anchor = Anchor { time: 48, reporters };
    let spec = bearer::FeedSpec { source: 3, closes: Some(40), time: anchor.time, reporters: reporters.map(|k| hex_of(&k)) };
    std::fs::write(&path, serde_json::to_vec(&[spec]).unwrap()).unwrap();
    let n = Net::with(|o| {
        o.execution = L1ExecutionKind::in_room(step::closed::mosaic::ROOM);
        o.bearer_feeds = Some(path);
        o.provers = 1;
        o.relays = Some(0);
    });
    assert_eq!(n.status()["settled_by"], "proof");
    n.still();
    let m = n.get("/markets");
    let feed = &m["bearerPartitions"][0]["feed"];
    assert_eq!(feed["address"], hex_of(&anchor.address()));
    assert_eq!(feed["reporters"], json!(reporters.map(|k| hex_of(&k))));
    let terms = json!({"feed":feed["address"],"cut":250,"q":1000001,"closes":42,"deadline":60});
    let mut bad = terms.clone();
    bad["feed"] = json!(hex_of(&[9;4]));
    let before = n.see().state;
    let refused = n.post("/market", &json!({"act":"open_partition","terms":bad})).unwrap_err();
    assert!(refused.contains("enrolled reporter feed"), "{refused}");
    assert_eq!(n.see().state, before);
    let quote = n.quote(json!({"venue":"open_partition","terms":terms}));
    let act = serde_json::from_value(json!({"act":"open_partition","terms":terms})).unwrap();
    let reply = n.market(act);
    assert_ne!(n.see().state, before);
    assert_eq!(reply, quote);
    assert_eq!(reply["failurePrices"], json!(["500000","500001"]));

    // Rebuild both addresses and initial states from what we requested,
    // the local manifest and pinned programs, independently of the quote.
    let cfg = n.m().genesis_markets.as_ref().unwrap();
    let e = MarketsEnv::of(cfg).unwrap();
    let [_, part, batch, _] = e.bearer_shapes.unwrap();
    let basis = ClaimsConfig::address(3);
    let key = MarketKey { basis: Basis::Ranges { cuts: vec![250] }, q: 1_000_001, opens: 42,
        rule: anchor.rule(), deadline: 60, hall: None, epoch_slots: cfg.claims[3].key(e.clmm, &e.chains).unwrap().epoch_slots };
    let vk = partition::registration(&key, part).unwrap().bound_vk();
    let initial = partition::State::default().commitment(&key).unwrap();
    let issuer = home_of(&vk, None, &initial, basis[0]);
    let h = hall::BatchKey { issuer, q: key.q, lot: 1, closes: key.opens, deadline: key.deadline };
    let hall_vk = h.registration(batch).unwrap().bound_vk();
    let empty = hall::State::default().commitment(&h).unwrap();
    let home = home_of(&hall_vk, None, &empty, 0);
    assert_eq!(reply["address"], hex_of(&issuer));
    assert_eq!(reply["hall"], hex_of(&home));
    check(&n, issuer, vk, initial, 0);
    check(&n, home, hall_vk, empty, 0);
    let view = n.get("/markets");
    let find = |v: &Value| v["bearerPartitions"].as_array().unwrap().iter().find(|x| x["address"] == hex_of(&issuer)).unwrap().clone();
    let row = find(&view);
    assert_eq!(row["proofMode"], "l1_proof");
    assert_eq!(row["hall"]["proofMode"], "l1_proof");
    assert_eq!(row["hall"]["address"], hex_of(&home));
    assert_eq!(row["feed"], *feed);

    let bidder = Keys::new([73;32]);
    let owner = home_of(&bidder.vk(), None, &COMMITMENT, 0);
    n.act(|_| MempoolAction::CreateAccount { vk: bidder.vk(), commitment: COMMITMENT, number: 0, signer_pubkey_hex: None });
    n.deposit(&address_of(&owner), 1_000_000);
    let (_, slot) = n.still();
    let (limit, fee) = (400_000, 5_000);
    let order = Order { address: hex_of(&home), owner_key: owner, number: 0, fee, until: slot + 2,
        action: Action::Bid { mask: 2, lots: 1, limit } };
    let q = n.quote(json!({"venue":"venue_order","order":order}));
    let bid = hall::Order { owner, mask: 2, lots: 1, limit };
    let place = Place { tx:[0;4], key:home, slot, nonce:0, inst:n.inst };
    let plan = hall::plan(&h, &hall::State::default(), &hall::Action::Bid(bid), place).unwrap();
    let claim = Claim::Leg { tx:plan.place.tx, key:owner, before:COMMITMENT, commitment:COMMITMENT,
        vk:bidder.vk(), nonce:0, slot:order.until, moves:Moves::lamports(-((limit+fee) as i64)) };
    let message = claim.digest(&n.inst).unwrap();
    assert_eq!(q["message_hex"], hex_of(&message));
    let signature_hex = hex::encode(bidder.sign(0, &message).unwrap().to_bytes());
    let receipt = n.market(MarketAct::VenueOrder { order, signature_hex });
    assert_eq!(receipt["tx"], hex_of(&plan.place.tx));
    check(&n, home, hall_vk, plan.after.commitment(&h).unwrap(), limit);
    check(&n, owner, bidder.vk(), COMMITMENT, 1_000_000 - limit - fee);
    let after = find(&n.get("/markets"));
    assert_eq!(after["hall"]["orders"][0]["owner"], hex_of(&owner));
    assert_eq!(num(&after["hall"]["orders"][0]["cash"]), limit);
}
