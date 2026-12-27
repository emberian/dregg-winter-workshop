// SPDX-License-Identifier: AGPL-3.0-or-later
//! How the maker knows its order, and on which side it stands next. The whole of it over a network is in `tests/multi_node/maker.rs`.

use super::*;
use serde_json::json;

fn ours() -> String {
    "0a".repeat(32)
}

fn order(side: Side, waited: bool) -> Order {
    Order { side, limit: if side == Side::SellTusd { 32 } else { 96 }, intent: ours(), change: "left".into(), until: 100, sent: 1_000, waited, over: false, cap: "c0".into(), payout: json!({ "body": "b" }) }
}

fn state(window: Value, leaves: Value) -> Value {
    json!({ "slot": "50", "window": window, "of": { "leaves": leaves } })
}

#[test]
fn an_order_is_known_by_its_notes() {
    let o = order(Side::SellTusd, true);
    let two = json!([{ "intent": "other", "until": "300" }, { "intent": ours(), "until": "100" }]);
    let stands = |o: &Order, s: &Value, slot: u64, now: u64| o.stands(s, slot, now).unwrap();
    assert_eq!(stands(&o, &state(two.clone(), json!([])), 60, 2_000), Stands::Rests(2));
    // In its last slot it can still be summed; after it not, also where no batch has said so.
    assert_eq!(stands(&o, &state(two.clone(), json!([])), 100, 2_000), Stands::Rests(2));
    assert_eq!(stands(&o, &state(two, json!([])), 101, 2_000), Stands::Gone);
    // As many orders as before, and ours is not among them.
    let others = json!([{ "intent": "other", "until": "300" }, { "intent": "third", "until": "300" }]);
    assert_eq!(stands(&o, &state(others.clone(), json!(["x"])), 60, 2_000), Stands::Unmet);
    assert_eq!(stands(&o, &state(others.clone(), json!(["x", "left"])), 60, 2_000), Stands::Cleared);
    assert_eq!(stands(&o, &state(json!([{ "intent": ours(), "until": "100", "shut": "not opened" }]), json!([])), 60, 2_000), Stands::Gone);
    // Cleared at a tick, beside its escrow: with a share, or with none because nobody was on the other side.
    let at = |side: Side, tick: u64, buy: u64, sell: u64| {
        let mut s = state(json!([]), json!(["left"]));
        s["pendingFlowSettles"] = json!([{ "escrowCm": ours(), "tick": tick, "price": "7", "size": "4096", "kBuy": buy.to_string(), "kSell": sell.to_string() }]);
        stands(&order(side, true), &s, 60, 2_000)
    };
    assert_eq!([at(Side::SellTusd, 80, 256, 256), at(Side::SellTusd, 32, 0, 1), at(Side::BuyTusd, 80, 0, 0)], [Stands::Cleared; 3]);
    assert_eq!([at(Side::SellTusd, 0, 0, 0), at(Side::SellTusd, 32, 0, 0), at(Side::BuyTusd, 96, 0, 0), at(Side::BuyTusd, 127, 0, 0)], [Stands::Nothing; 4]);
    // One that nobody has seen yet is on its way, for a while.
    let sent = order(Side::SellTusd, false);
    assert_eq!(stands(&sent, &state(others.clone(), json!([])), 60, 1_000 + ON_ITS_WAY_S - 1), Stands::Sent);
    assert_eq!(stands(&sent, &state(others, json!([])), 60, 1_000 + ON_ITS_WAY_S), Stands::Gone);
    assert!(o.stands(&Value::Null, 60, 2_000).is_err());
}

#[test]
fn the_next_order_is_on_the_side_that_was_missing() {
    let after = |side: Side, s: Stands| Kept { order: Some(order(side, true)), ..Kept::default() }.next_side(Some(s));
    assert_eq!(Kept::default().next_side(None), Side::SellTusd);
    for (side, other) in [(Side::SellTusd, Side::BuyTusd), (Side::BuyTusd, Side::SellTusd)] {
        assert_eq!([after(side, Stands::Unmet), after(side, Stands::Nothing)], [other; 2]);
        assert_eq!(after(side, Stands::Gone), side);
        assert_eq!(after(side, Stands::Cleared), Side::SellTusd);
    }
}

/// What a day took is counted across restarts, and a new day begins at nothing. Two makers of one directory exclude each other, and a file that cannot be read is no licence to send another order.
#[test]
fn what_it_did_is_on_the_disk() {
    let dir = tempfile::tempdir().unwrap();
    let mut k = Kept::load(dir.path()).unwrap();
    k.on(20_000 * DAY + 5);
    (k.lamports, k.orders, k.order) = (7, 3, Some(order(Side::BuyTusd, false)));
    k.save(dir.path()).unwrap();
    // What opens an order is for nobody else to read.
    assert_eq!(std::os::unix::fs::PermissionsExt::mode(&std::fs::metadata(Kept::file(dir.path())).unwrap().permissions()) & 0o777, 0o600);
    let mut again = Kept::load(dir.path()).unwrap();
    assert_eq!(again, k);
    again.on(20_000 * DAY + DAY - 1);
    assert_eq!((again.lamports, again.orders), (7, 3));
    again.on(20_001 * DAY);
    assert_eq!((again.lamports, again.orders, &again.order), (0, 0, &k.order));

    // What was cleared is owed once, whoever looks how often; what was not spent is not.
    [Stands::Gone, Stands::Unmet].iter().for_each(|s| again.ended(*s));
    assert!(again.owed.is_empty());
    [Stands::Cleared, Stands::Nothing].iter().for_each(|s| again.ended(*s));
    assert_eq!(again.owed, [Order { sent: 0, over: true, ..k.order.clone().unwrap() }]);
    again.owed.clear();
    again.ended(Stands::Cleared);
    assert!(again.owed.is_empty(), "collected already");

    let one = alone(dir.path()).unwrap().unwrap();
    assert!(alone(dir.path()).unwrap().is_none());
    drop(one);
    assert!(alone(dir.path()).unwrap().is_some());
    std::fs::write(Kept::file(dir.path()), "{").unwrap();
    assert!(Kept::load(dir.path()).is_err());
}

/// It has a batch made when Solana settled none for half of the lease, once, and again when that did not come to anything; and none while something is on its way there anyway.
#[test]
fn it_asks_for_a_batch_when_the_network_is_quiet() {
    let v = |slot| Vault {
        slot, seq: 4, state: vec![], settled: vec![], last_settled_slot: 7_000, inbox: 2, waiting: vec![], window: 1_000, lease: 1_000, bonded: 0, convicted: false, supply: 0, frozen: false,
        freezes_after: Some(13_000),
    };
    let mut k = Kept::default();
    let at = |k: &Kept, v: Vault, unsettled, now| k.wants_a_batch(&v, unsettled, now);
    assert!(!at(&k, v(7_499), Some(0), 10_000) && at(&k, v(7_500), Some(0), 10_000) && at(&k, v(12_999), Some(0), 10_000));
    // A batch or an entry is on its way, nobody says whether one is, the vault is over, or nobody can ever freeze it.
    assert!(!at(&k, v(7_500), Some(1), 10_000) && !at(&k, v(7_500), None, 10_000));
    for v in [Vault { waiting: vec![(2, 7_400)], ..v(7_500) }, Vault { frozen: true, ..v(7_500) }, Vault { freezes_after: None, ..v(7_500) }] {
        assert!(!at(&k, v, Some(0), 10_000));
    }
    k.batch_asked = Some((4, 10_000));
    assert!(!at(&k, v(7_500), Some(0), 10_000 + ON_ITS_WAY_S - 1) && at(&k, v(7_500), Some(0), 10_000 + ON_ITS_WAY_S));
    // That one was settled, and there was none for half a lease again.
    assert!(at(&k, Vault { seq: 5, ..v(7_500) }, Some(0), 10_001));
    // What a maker of the release before kept is read.
    let old: Kept = serde_json::from_value(json!({ "order": null, "owed": [], "day": 3, "lamports": 5, "orders": 2 })).unwrap();
    assert_eq!((old.batch_asked, old.orders), (None, 2));
}
