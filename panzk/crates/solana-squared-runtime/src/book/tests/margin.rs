// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public orders of two different wallets on the proof network. Two
//! independently replaying nodes take the same bytes, including at pickup.

use super::*;
use crate::core;
use crate::markets::{MarketQuote, margin::{Action, Order, Side}};
use panzk_zkvm::solana_squared::{
    step::closing::{Companion, ProgramRefusal},
    venue_circuit::general::{margin_plan as vault, partition},
};
use serde_json::{Value, json};

fn at(k: &Root) -> String { hex::encode(address_of(k)) }
fn addr(v: &Value) -> Root { key_of(&decode_hex_exact("address", v.as_str().unwrap()).unwrap()) }

fn open(s: &mut Street, cut: u64, q: u64) -> String {
    let feed = markets::view(&s.t.member, &s.t.state)["bearerPartitions"][0]["feed"]["address"].clone();
    let terms = markets::creation::Terms { feed: feed.as_str().unwrap().into(), cut, q, closes: 10, deadline: 18 };
    let act = MarketAct::OpenPartition { terms };
    let b = s.t.batch(&[], vec![MempoolAction::Market { act }], &[]);
    b.results[0].as_ref().unwrap()["address"].as_str().unwrap().into()
}

fn quote(s: &Street, order: &Order) -> Result<Value, String> {
    let req = serde_json::from_value(json!({"venue":"margin", "order":order})).unwrap();
    markets::quote(&s.t.member, &s.t.state, &req)
}

fn signed(s: &Street, order: &Order, q: &Value) -> MempoolAction {
    let i = s.at.iter().position(|k| *k == order.owner_key).unwrap();
    let nonce = s.t.state.ledger.get(&s.at[i]).unwrap().as_vk().unwrap().nonce;
    assert_eq!(q["holder"], at(&s.at[i]));
    assert_eq!(q["nonce"], nonce.to_string());
    assert_eq!(q["until"], order.until.to_string());
    assert_eq!(q["proofMode"], "l1_proof");
    let keys = q["keys"].as_array().unwrap().iter().map(addr).collect::<Vec<_>>();
    assert_eq!(keys.last(), Some(&s.at[i]));
    let tx = tx_of(&addr(&q["salt"]), &[], keys.into_iter());
    assert_eq!(at(&tx), q["tx"].as_str().unwrap());
    let delta = q["lamports"].as_str().unwrap().parse().unwrap();
    let claim = Claim::Leg { tx, key: s.at[i], commitment: PLAIN, moves: Moves::lamports(delta),
        before: PLAIN, vk: s.keys[i].vk(), nonce, slot: order.until };
    let digest = claim.digest(&s.t.member.inst).unwrap();
    assert_eq!(digest, addr(&q["message_hex"]));
    let sig = s.keys[i].sign(nonce, &digest).unwrap();
    let act = serde_json::from_value(json!({"act":"margin","order":order,"signature_hex":hex::encode(sig.to_bytes())})).unwrap();
    MempoolAction::Market { act }
}

fn accepted(s: &mut Street, action: MempoolAction, n: usize) -> Assembled {
    let b = s.t.batch(&[], vec![action], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);
    assert_eq!(b.tape.claims.len(), n);
    assert_eq!(b.proofs.len(), n);
    assert!(b.proofs.iter().all(|p| matches!(p, Proof::Proven(_))));
    assert!(OnL1::of(&s.t.member, b.batch.claims(), &b.proofs).unwrap().is_none());
    let keys = core::tree_keys().unwrap();
    let shown = taken_in(&b.proofs).collect::<Vec<_>>();
    let placement = core::plan::preflight(inside(&shown).unwrap(), &b.tape.inst, &b.tape.claims, core::SPAN_ROOM, &keys).unwrap();
    assert_eq!(placement.programs.len(), n);
    for (i, p) in placement.programs.iter().enumerate() {
        assert_eq!((p.at, p.left), (i, n - 1 - i));
        assert_eq!(p.demand.companion, if i == 0 { Companion::Raw } else { Companion::Closing });
        assert!(!p.demand.first);
        if i > 0 {
            let Claim::Leg { key, vk, .. } = &b.tape.claims[i] else { panic!("expected issuer leg") };
            let e = s.t.member.markets.as_ref().unwrap();
            let m = s.t.state.markets.as_ref().unwrap();
            let x = markets::bearer::visible(e, m).into_iter().find(|x| x.issuer == *key).unwrap();
            let desc = core::bearer_descriptor(vault::PARTITION_SHAPE).unwrap();
            let mut registration = partition::registration(&x.key, desc.digest()).unwrap();
            assert_eq!(registration.bound_vk(), *vk);
            let book = vault::partition_book();
            let (predicted, wire) = registration.rights_after_closing(book, &desc, &keys).unwrap();
            assert_eq!(p.demand.program, predicted);
            assert_eq!(p.demand.wire.min, p.demand.wire.max);
            assert!((wire.min..=wire.max).contains(&p.demand.wire.min));
            registration.shapes.reverse();
            assert_eq!(registration.rights_after_closing(book, &desc, &keys), Err(ProgramRefusal::Registry));
            registration.shapes.reverse();
            registration.shapes.pop();
            assert_eq!(registration.rights_after_closing(book, &desc, &keys), Err(ProgramRefusal::Registry));
        }
    }
    let saved = DeskState::from_bytes(&s.t.member, &s.t.state.to_bytes()).unwrap();
    assert_eq!(saved.markets, s.t.state.markets);
    b
}

fn order(s: &Street, markets: [String; 2], salt: u64, posted: u64) -> Order {
    Order { owner_key: s.at[0], until: 10, action: Action::Fund {
        markets, coef: [[-1, 0], [0, -1]], claimant: at(&s.at[1]), salt: [salt; 4], fee: FEE, posted,
    }}
}

fn release(s: &Street, home: &str, side: Side) -> Order {
    Order { owner_key: s.at[usize::from(side == Side::Claim)], until: 30,
        action: Action::Release { escrow_hex: home.into(), only: side } }
}

fn position(s: &Street, home: &str) -> Value {
    markets::view(&s.t.member, &s.t.state)["marginPositions"].as_array().unwrap()
        .iter().find(|x| x["address"] == home).unwrap().clone()
}

fn refuse(s: &mut Street, action: MempoolAction) {
    let mut draft = Draft::new(&mut s.t.sequencer, &s.t.state, &[]).unwrap();
    assert!(draft.offer(&mut s.t.sequencer, action.into()).is_err());
}

#[test]
fn joint_funding_release_and_pickup_close_under_the_registered_proofs() {
    let mut s = Street::configured(true);
    let first = markets::view(&s.t.member, &s.t.state)["bearerPartitions"][0]["address"].as_str().unwrap().to_owned();
    let second = open(&mut s, 7, 100_000_000);
    let issuers = [first, second];
    let start = [s.has(0)[0], s.has(1)[0]];
    // The short legs cannot both win. If just one issuer fails, that
    // issuer pays half even when the other pays the entire set.
    let preview = order(&s, issuers.clone(), 44, 0);
    let q = quote(&s, &preview).unwrap();
    assert_eq!(q["separableCollateral"], "200000000");
    assert_eq!(q["posted"], "150000000");
    assert_eq!(q["savings"], "50000000");
    assert_eq!(q["lamports"], "-150005000");
    assert!(quote(&s, &order(&s, issuers.clone(), 44, 149_999_999)).is_err());
    assert!(quote(&s, &order(&s, [issuers[0].clone(), issuers[0].clone()], 44, 0)).is_err());
    let mut overflow = preview.clone();
    let Action::Fund { fee, .. } = &mut overflow.action else { unreachable!() };
    *fee = u64::MAX;
    assert_eq!(quote(&s, &overflow).unwrap_err(), "margin debit overflow");
    let mut expired = preview.clone();
    expired.until = s.t.state.ledger.slot;
    assert_eq!(quote(&s, &expired).unwrap_err(), "expired margin order");
    s.t.member.venues = false;
    assert!(quote(&s, &preview).is_err());
    s.t.member.venues = true;
    let mut homes = vec![];
    for salt in [44, 45] {
        let exact = order(&s, issuers.clone(), salt, 150_000_000);
        let q = quote(&s, &exact).unwrap();
        let home = q["home"].as_str().unwrap().to_owned();
        let act = signed(&s, &exact, &q);
        let mut altered = act.clone();
        let MempoolAction::Market { act: MarketAct::Margin { order, .. } } = &mut altered else { unreachable!() };
        let Action::Fund { salt, .. } = &mut order.action else { unreachable!() };
        salt[0] ^= 1;
        refuse(&mut s, altered);
        // Fee is not a separate field of the signed leg. Increasing it
        // changes the signed native debit even with the same escrow key.
        let mut dearer = act.clone();
        let MempoolAction::Market { act: MarketAct::Margin { order, .. } } = &mut dearer else { unreachable!() };
        let Action::Fund { fee, .. } = &mut order.action else { unreachable!() };
        *fee += 1;
        refuse(&mut s, dearer);
        let b = accepted(&mut s, act.clone(), 1);
        assert_eq!(b.results[0].as_ref().unwrap()["home"], home);
        refuse(&mut s, act);
        assert!(quote(&s, &release(&s, &home, Side::Claim)).is_err());
        let record = position(&s, &home);
        assert_eq!(record["proofMode"], "l1_proof");
        assert_eq!(record["lockedLamports"], "150000000");
        let mut bad = s.t.state.clone();
        let records = &mut bad.markets.as_mut().unwrap().margin_positions;
        let r = records.remove(&addr(&q["home"])).unwrap();
        records.insert([5; 4], r);
        assert!(DeskState::from_bytes(&s.t.member, &bad.to_bytes()).is_err());
        homes.push(home);
    }
    // Exercise just the quote's capacity guard on a private copy. Use
    // the stage of an actual funded position for all occupied slots.
    let next = order(&s, issuers.clone(), 46, 150_000_000);
    let mut full = s.t.state.markets.clone().unwrap();
    let rows = &mut full.margin_positions;
    let funded = rows.values().next().unwrap().clone();
    for n in 0..(crate::claims::MOST_COVERS - rows.len()) {
        assert!(rows.insert([n as u64; 4], funded.clone()).is_none());
    }
    let preview = |m: &markets::Markets| markets::margin::quote(&s.t.member, m, &s.t.state.ledger, &next);
    assert_eq!(preview(&full).unwrap_err(), "all margin positions are live");
    full.margin_positions.remove(&[0; 4]).unwrap();
    assert_eq!(preview(&full).unwrap()["posted"], "150000000");
    assert_eq!(start[0] - s.has(0)[0], 300_010_000);
    assert_eq!(s.has(1)[0], start[1]);
    while s.t.state.ledger.slot < 12 { s.t.batch(&[], vec![], &[]); }
    let issuer = addr(&json!(issuers[0]));
    let q = markets::quote(&s.t.member, &s.t.state, &MarketQuote::PublishFeed { issuer, pair: 0, value: 7 }).unwrap();
    let signatures = [0usize, 1].map(|i| {
        let a = &q["signers"][i];
        let nonce = a["nonce"].as_str().unwrap().parse().unwrap();
        hex::encode(s.keys[i].sign(nonce, &addr(&a["message_hex"])).unwrap().to_bytes())
    });
    let act = MarketAct::PublishFeed { issuer, pair: 0, value: 7, signatures };
    let b = s.t.batch(&[], vec![MempoolAction::Market { act }], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);
    assert!(quote(&s, &release(&s, &homes[0], Side::Claim)).is_err());
    let mut proofs = 0;
    for _ in 14..=17 {
        let b = s.t.batch(&[], vec![], &[]);
        proofs += b.proofs.iter().filter(|p| matches!(p, Proof::Proven(_))).count();
        if proofs == 4 { break; }
    }
    assert_eq!(proofs, 4);
    for (i, home) in homes.iter().enumerate() {
        let mut sides = [Side::Claim, Side::Refund];
        if i == 1 { sides.reverse(); }
        for (j, side) in sides.into_iter().enumerate() {
            let req = release(&s, home, side);
            let other = Order { owner_key: s.at[usize::from(side == Side::Refund)], ..req.clone() };
            assert_eq!(quote(&s, &other).unwrap_err(), "not the named beneficiary");
            let q = quote(&s, &req).unwrap();
            let amount = if side == Side::Claim { 100_000_000 } else { 50_000_000 };
            assert_eq!(q["lamports"], amount.to_string());
            assert_eq!(q["liabilityOwed"], "100000000");
            assert_eq!(q["excessCollateralRefund"], "50000000");
            assert_eq!(q["closes"], j == 1);
            let act = signed(&s, &req, &q);
            let who = usize::from(side == Side::Claim);
            let balance = s.has(who)[0];
            let other = s.has(1 - who)[0];
            let b = accepted(&mut s, act.clone(), if j == 0 { 3 } else { 1 });
            assert_eq!(s.has(who)[0] - balance, amount);
            assert_eq!(s.has(1 - who)[0], other);
            assert_eq!(position(&s, home)["lockedLamports"], if j == 0 { (150_000_000 - amount).to_string() } else { "0".into() });
            assert_eq!(position(&s, home)["settled"], j == 1);
            refuse(&mut s, act);
            assert!(quote(&s, &req).is_err());
            if i == 0 && j == 0 {
                let mut wrong = b.proofs.clone();
                wrong.swap(1, 2);
                assert!(all_shown(&mut s.t.member, b.batch.claims(), &wrong).is_err());
                let span = core::prove_span(&b.tape, core::SPAN_ROOM, &taken_in(&b.proofs).collect::<Vec<_>>(), false).unwrap();
                core::check_venue_root(&b.tape, &span);
            }
        }
    }
    assert_eq!(s.has(1)[0] - start[1], 200_000_000);
    assert_eq!(start[0] - s.has(0)[0], 200_010_000);
}

#[test]
fn expiry_proves_both_odd_failure_rows_and_leaves_a_pickup() {
    let mut s = Street::configured(true);
    let issuers = [open(&mut s, 3, 101), open(&mut s, 7, 101)];
    let exact = order(&s, issuers, 46, 152);
    let q = quote(&s, &exact).unwrap();
    let home = q["home"].as_str().unwrap();
    let act = signed(&s, &exact, &q);
    accepted(&mut s, act, 1);
    while s.t.state.ledger.slot < 16 { s.t.batch(&[], vec![], &[]); }
    let refund = release(&s, home, Side::Refund);
    assert!(quote(&s, &refund).is_err());
    s.t.batch(&[], vec![], &[]);
    let payout = quote(&s, &refund).unwrap();
    assert_eq!(payout["liabilityOwed"], "101");
    assert_eq!(payout["lamports"], "51");
    let act = signed(&s, &refund, &payout);
    accepted(&mut s, act, 3);
    let view = markets::view(&s.t.member, &s.t.state);
    for x in &view["bearerPartitions"].as_array().unwrap()[1..] {
        assert_eq!(x["prices"], json!(["50","51"]));
    }
    let claim = release(&s, home, Side::Claim);
    let payout = quote(&s, &claim).unwrap();
    assert_eq!(payout["keys"].as_array().unwrap().len(), 2);
    assert_eq!(payout["lamports"], "101");
    let act = signed(&s, &claim, &payout);
    accepted(&mut s, act, 1);
    assert_eq!(position(&s, home)["lockedLamports"], "0");
}
