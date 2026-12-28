// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::markets::{MarketQuote, bearer::{Action, Order}};
use panzk_zkvm::solana_squared::step::OwingPort;
use serde_json::{Value, json};

fn order(s: &mut Street, i: usize, at: &str, action: Action) {
    let until = s.t.state.ledger.slot + 1;
    let order = Order { address: at.into(), owner_key: s.at[i], number: until, fee: FEE, until, action };
    let q = markets::quote(&s.t.member, &s.t.state, &MarketQuote::VenueOrder { order: order.clone() }).unwrap();
    let msg = key_of(&decode_hex_exact("digest", q["message_hex"].as_str().unwrap()).unwrap());
    let sig = s.keys[i].sign(q["nonce"].as_str().unwrap().parse().unwrap(), &msg).unwrap();
    let act = MarketAct::VenueOrder { order, signature_hex: hex::encode(sig.to_bytes()) };
    let b = s.t.batch(&[], vec![MempoolAction::Market { act }], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);
    assert!(OnL1::of(&s.t.member, b.batch.claims(), &b.proofs).unwrap().is_none());
}

#[test]
fn open_trade_and_resolve_on_one_enrolled_publication() {
    let mut s = Street::configured(true);
    let old = markets::view(&s.t.member, &s.t.state)["bearerPartitions"][0].clone();
    let terms = json!({"feed":old["feed"]["address"],"q":101,"cut":7,"closes":10,"deadline":19});
    let quote = |s: &Street, t: &Value| {
        let q = serde_json::from_value(json!({"venue":"open_partition","terms":t})).unwrap();
        markets::quote(&s.t.member, &s.t.state, &q)
    };
    let preview = quote(&s, &terms).unwrap();
    assert_eq!(preview["failurePrices"], json!(["50","51"]));
    assert_eq!(preview["reporters"], old["feed"]["reporters"]);
    assert_ne!(preview["address"], old["address"]);
    assert_ne!(preview["hall"], old["hall"]["address"]);
    for (field, value) in [("cut", json!(0)), ("q", json!(0)), ("closes", json!(6)),
        ("closes", json!(14)), ("deadline", json!(17)), ("feed", old["address"].clone())] {
        let mut bad = terms.clone();
        bad[field] = value;
        assert!(quote(&s, &bad).is_err(), "{field}");
    }
    for field in ["cut", "q", "closes", "deadline"] {
        let mut other = terms.clone();
        other[field] = json!(terms[field].as_u64().unwrap() + 1);
        let changed = quote(&s, &other).unwrap();
        assert_ne!(changed["address"], preview["address"], "{field}");
        assert_ne!(changed["hall"], preview["hall"], "{field}");
    }
    let mut bad = terms.clone();
    bad["reporters"] = json!([]);
    assert!(serde_json::from_value::<MarketAct>(json!({"act":"open_partition","terms":bad})).is_err());
    let act = serde_json::from_value(json!({"act":"open_partition","terms":terms})).unwrap();
    let open = MempoolAction::Market { act };
    let before = s.t.state.ledger.root();
    let created = s.t.batch(&[], vec![open.clone()], &[]);
    assert_eq!(created.results[0].as_ref().unwrap(), &preview);
    assert_ne!(before, s.t.state.ledger.root());
    assert!(created.batch.claims().is_empty());
    assert!(quote(&s, &terms).is_err());
    let mut draft = Draft::new(&mut s.t.sequencer, &s.t.state, &[]).unwrap();
    assert!(draft.offer(&mut s.t.sequencer, open.into()).is_err());

    let view = markets::view(&s.t.member, &s.t.state);
    let row = &view["bearerPartitions"][1];
    for k in ["address","cut","q","deadline","failurePrices","publicationSlot","proofMode"] {
        assert_eq!(row[k], preview[k], "{k}");
    }
    assert_eq!(row["proofMode"], "l1_proof");
    assert_eq!(row["hall"]["proofMode"], "l1_proof");
    assert_eq!(row["hall"]["address"], preview["hall"]);
    assert_eq!(row["participantOpened"], true);
    let market = row["address"].as_str().unwrap();
    let hall = row["hall"]["address"].as_str().unwrap();
    let issuer = key_of(&decode_hex_exact("issuer", market).unwrap());
    let mut altered = s.t.state.clone();
    altered.markets.as_mut().unwrap().bearer.get_mut(&issuer).unwrap().terms.as_mut().unwrap().cut += 1;
    assert!(DeskState::from_bytes(&s.t.member, &altered.to_bytes()).is_err());

    order(&mut s, 0, market, Action::Mint { units: 1 });
    order(&mut s, 0, hall, Action::Offer { mask: 2, lots: 1, limit: 40 });
    order(&mut s, 1, hall, Action::Bid { mask: 2, lots: 1, limit: 60 });
    assert_eq!(s.t.state.ledger.slot, 8);
    s.t.batch(&[], vec![], &[]);
    order(&mut s, 0, hall, Action::Clear { prices: [51,50], allocations: vec![0,1] });
    order(&mut s, 1, hall, Action::Take { index: 1 });
    order(&mut s, 0, hall, Action::Take { index: 0 });
    let right = OwingPort { home: issuer, kind: 1, owner: s.at[1] };
    assert_eq!(right.balance(&s.t.state.ledger).unwrap(), 1);

    // Six wins the high leg on the original cut of one, low on the new cut of seven.
    let q = markets::quote(&s.t.member, &s.t.state, &MarketQuote::PublishFeed { issuer, pair: 0, value: 6 }).unwrap();
    let signatures = [0usize,1].map(|i| {
        let a = &q["signers"][i];
        let msg = key_of(&decode_hex_exact("digest", a["message_hex"].as_str().unwrap()).unwrap());
        hex::encode(s.keys[i].sign(a["nonce"].as_str().unwrap().parse().unwrap(), &msg).unwrap().to_bytes())
    });
    let act = MarketAct::PublishFeed { issuer, pair: 0, value: 6, signatures };
    let b = s.t.batch(&[], vec![MempoolAction::Market { act }], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);
    let published = markets::view(&s.t.member, &s.t.state);
    for i in [0,1] { assert_eq!(published["bearerPartitions"][i]["feed"]["value"], "6"); }
    let mut proofs = 0;
    for _ in 14..=17 {
        let b = s.t.batch(&[], vec![], &[]);
        proofs += b.proofs.iter().filter(|p| matches!(p, Proof::Proven(_))).count();
        if proofs == 4 { break; }
    }
    assert_eq!(proofs, 4, "each issuer needs its own paired resolution and feed read");
    let resolved = markets::view(&s.t.member, &s.t.state);
    assert_eq!(resolved["bearerPartitions"][0]["prices"], json!(["0","100000000"]));
    assert_eq!(resolved["bearerPartitions"][1]["prices"], json!(["101","0"]));
    let cash = s.has(0)[0];
    order(&mut s, 0, market, Action::Redeem { kind: 0, units: 1 });
    assert_eq!(s.has(0)[0], cash + 101 - i128::from(FEE));
}
