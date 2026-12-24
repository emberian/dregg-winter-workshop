// SPDX-License-Identifier: AGPL-3.0-or-later
//! Markets of claims from the wallet's side: a request is read, the prover (`prover-wasm`) makes what it leaves, and each proof is checked against the
//! statement that the ledger makes of what the page is told.

use dsig_binfield::BinZkProfile;
use serde_json::{Value, json};
use solana2_prover::shielded_spend::Spend;
use solana2_prover::prove;
use solana2_wallet::engine::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
use solana2_wallet::engine::partition_key::{Basis, MarketKey, Payout, To, leave_binding, leg_asset, pay_binding, spend_salt};
use solana2_wallet::engine::shielded_note::{Hash, NoteRecord, scope};
use solana2_wallet::engine::step::short;
use solana2_wallet::json::hex;
use solana2_wallet::{call, open, take_job};

const MARKET: [u8; 32] = [0xe1; 32];
const INSTANCE: [u8; 32] = [10; 32];
const Q: u64 = 1_000_000;
const FEE: u64 = 5_000;

fn ask(v: Value) -> Result<Value, String> {
    call(v.to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn un(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap();
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn pins() -> Value {
    json!({ "bridge": hex(&[97; 32]), "vault": hex(&[8; 32]), "chain": hex(&[11; 50]), "instance": hex(&INSTANCE) })
}

fn review(request: &Value) -> Value {
    ask(json!({ "review": { "request": request, "pins": pins() } })).unwrap()
}

fn text_of(r: &Value) -> String {
    r["effects"].as_array().unwrap().iter().map(|e| format!("{}: {}\n", e["label"].as_str().unwrap(), e["text"].as_str().unwrap())).collect()
}

/// What the wallet refuses, and that it leaves nothing to prove.
fn refused(request: &Value) -> String {
    let r = review(request);
    let made = ask(json!({ "authorize": { "request": request, "pins": pins(), "shown": r["shown"], "random": hex(&[1; 32]) } }));
    assert!(made.is_err() && take_job().is_none());
    r["refused"].as_str().unwrap_or_else(|| panic!("{r}")).to_string()
}

/// The proofs of `request`, and what the page is told beside them.
fn proved(request: &Value) -> (Vec<Vec<u8>>, Value) {
    let r = review(request);
    assert_eq!(r["refused"], Value::Null, "{r}");
    let told = ask(json!({ "authorize": { "request": request, "pins": pins(), "shown": r["shown"], "random": hex(&[5; 32]) } })).unwrap();
    let out = prove(&take_job().expect("a job")).unwrap();
    let (mut b, mut parts) = (&out[..], vec![]);
    while let Some((n, rest)) = b.split_first_chunk::<4>() {
        let (one, rest) = rest.split_at(u32::from_le_bytes(*n) as usize);
        parts.push(one.to_vec());
        b = rest;
    }
    (parts, told)
}

/// Whether the price is at 100 or over it, by the mean of three slots.
fn key() -> MarketKey {
    let feed = Feed::Ledger { inst: Feed::HERE, key: [7; 4], block: 4, way: vec![false, false, true] };
    let read = Read::Square { a: Bits { lo: 0, n: 128 }, cut: 32, shift: 64, unit: 1_000_000 };
    let rule = Rule::Path(Path { feed, read, window: Window { start: 5, every: 1, count: 3 }, stat: Stat::Mean });
    MarketKey { basis: Basis::Ranges { cuts: vec![100] }, q: Q, rule, opens: 5, deadline: 90, epoch_slots: 1_000, hall: None }
}

fn market(k: &MarketKey) -> Value {
    let mut rule = vec![];
    k.rule.write(&mut rule);
    json!({ "address": hex(&MARKET), "shape": { "ranges": { "cuts": ["100"] } }, "legs": ["Under", "Over"], "q": Q.to_string(), "opens": "5", "deadline": "90", "epochSlots": "1000",
        "rule": hex(&rule), "profile": "everyday80", "leaves": [], "spent": [], "records": [] })
}

/// The ledger takes the notes of an act: their commitments are the next leaves, and everybody has the records.
fn publish(of: &mut Value, records: &Value) {
    for r in records.as_array().unwrap() {
        let mut r = r.clone();
        r["leafIndex"] = json!(of["leaves"].as_array().unwrap().len().to_string());
        of["leaves"].as_array_mut().unwrap().push(r["commitment"].clone());
        of["records"].as_array_mut().unwrap().push(r);
    }
}

fn records(told: &Value) -> Vec<NoteRecord> {
    let one = |r: &Value| NoteRecord { kem: un(&r["ciphertext"]).try_into().unwrap(), body: un(&r["body"]).try_into().unwrap(), cm: un(&r["commitment"]).try_into().unwrap() };
    told["records"].as_array().unwrap().iter().map(one).collect()
}

/// The legs and amounts of what the open wallet has there.
fn has(of: &Value) -> Vec<(u64, String)> {
    let l = ask(json!({ "claimHoldings": { "of": of, "pins": pins() } })).unwrap();
    let mut l: Vec<_> = l.as_array().unwrap().iter().map(|h| (h["leg"].as_u64().unwrap(), h["amount"].as_str().unwrap().to_string())).collect();
    l.sort();
    l
}

/// As the market's receiver checks a spend that `out` of the leg `leg` leaves by.
fn check(proof: &[u8], at: &Hash, (leg, out): (usize, u64), binding: &Hash) -> Result<Spend, String> {
    let s = Spend::from_bytes(proof).ok_or("not a spend")?;
    s.check_of(at, (&leg_asset(at, leg), out), binding, BinZkProfile::Everyday80, false).map(|()| s)
}

#[test]
fn a_set_is_made_paid_on_and_redeemed_and_each_proof_is_of_what_the_ledger_checks() {
    let (mut alice, mut bob) = ([7; 32], [9; 32]);
    open(&mut bob);
    let to_bob = ask(json!({ "address": { "nonce": "1" } })).unwrap()["address"].clone();
    open(&mut alice);
    let (k, mut of) = (key(), market(&key()));
    // The key of the ledger's account comes of the numbers, so a node cannot show one market and mean another.
    assert_eq!(un(&ask(json!({ "claimsKey": { "of": of } })).unwrap()), k.digest()[..32]);
    let mut other = of.clone();
    other["q"] = json!("2000000");
    assert_ne!(ask(json!({ "claimsKey": { "of": other } })).unwrap(), ask(json!({ "claimsKey": { "of": of } })).unwrap());

    let at = json!({ "nonce": "0", "slot": "9" });
    let split = |to: Value| json!({ "claimsSplit": { "of": of, "sets": "10", "to": [null, to], "fee": FEE.to_string(), "random": hex(&[3; 32]), "from": { "account": at } } });
    let request = split(to_bob.clone());
    let text = text_of(&review(&request));
    for says in ["Pays: 0.01 SOL for 10 sets", "You get: 10 of \"Under\"", "Somebody else gets: 10 of \"Over\""] {
        assert!(text.contains(says), "{says}: {text}");
    }
    let (proofs, told) = proved(&request);
    // The prover checks a split's proof before it gives it; its account signs for the lamports.
    assert_eq!((proofs.len(), told["signatures"].as_array().unwrap().len()), (1, 1));
    publish(&mut of, &told["records"]);
    assert_eq!(has(&of), [(0, "10".to_string())]);

    // Bob has the other leg, and pays four of it to Alice.
    let to_alice = ask(json!({ "address": { "nonce": "2" } })).unwrap()["address"].clone();
    open(&mut [9; 32]);
    assert_eq!(has(&of), [(1, "10".to_string())]);
    let pay = |n: &str| json!({ "claimsPay": { "of": of, "leg": 1, "amount": n, "to": to_alice } });
    assert!(refused(&pay("11")).contains("no unspent note"));
    let (proofs, told) = proved(&pay("4"));
    let there = scope(&short(&INSTANCE), &short(&MARKET));
    let bound = pay_binding(&there, &spend_salt(&records(&told)));
    let spend = check(&proofs[0], &there, (1, 0), &bound).unwrap();
    assert!(check(&proofs[0], &there, (1, 0), &[1; 32]).is_err(), "it is of these records");
    of["spent"].as_array_mut().unwrap().extend(spend.nullifiers.map(|n| json!(hex(&n))));
    publish(&mut of, &told["records"]);
    assert_eq!(has(&of), [(1, "6".to_string())]);

    // Alice gives four whole sets back, and what is left of the first leg is worth nothing over 100.
    open(&mut [7; 32]);
    assert_eq!(has(&of), [(0, "10".to_string()), (1, "4".to_string())]);
    let home: [u8; 32] = un(&ask(json!({ "holding": { "number": "0" } })).unwrap()).try_into().unwrap();
    let me = short(&home);
    let payout = |told: &Value| Payout { to: To::Here(me), fee: FEE, salt: spend_salt(&records(told)) };
    let merge = json!({ "claimsMerge": { "of": of, "sets": "4", "fee": FEE.to_string(), "at": at } });
    assert!(text_of(&review(&merge)).contains("You get: 0.003995 SOL"));
    let (proofs, told) = proved(&merge);
    assert_eq!(proofs.len(), 2);
    for (leg, p) in proofs.iter().enumerate() {
        check(p, &there, (leg, 4), &leave_binding(&there, b"merge", &[4], &payout(&told), &[])).unwrap();
    }

    let redeem = |leg: u32, number: Value| json!({ "claimsRedeem": { "of": of, "leg": leg, "amount": "4", "number": number, "fee": FEE.to_string(), "at": at } });
    assert!(refused(&redeem(1, json!("99"))).contains("no more than the fee"));
    // At no number each leg has an even part.
    assert!(text_of(&review(&redeem(1, Value::Null))).contains("4 of \"Over\", at 0.0005 SOL each"));
    let (proofs, told) = proved(&redeem(1, json!("100")));
    let says = |leg: u64| leave_binding(&there, b"redeem", &[leg, 4], &payout(&told), &[]);
    check(&proofs[0], &there, (1, 4), &says(1)).unwrap();
    for (of, bound) in [((1, 4), says(0)), ((1, 5), says(1)), ((0, 4), says(1))] {
        assert!(check(&proofs[0], &there, of, &bound).is_err());
    }
}
