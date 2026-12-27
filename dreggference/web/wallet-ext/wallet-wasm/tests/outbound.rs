// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lamports of a note for a payment on another chain, called as a page calls the wallet: the account that they go to is one that pays this wallet back.

use serde_json::{Value, json};
use solana2_prover::prove;
use solana2_prover::shielded_note::Job;
use solana2_prover::shielded_spend::Spend;
use solana2_wallet::engine::reverse_terms::{Stage, Terms, memo_digest};
use solana2_wallet::engine::shielded_note::{bytes, pay_binding, scope};
use solana2_wallet::engine::step::{short, tx_of, wide};
use solana2_wallet::json::hex;
use solana2_wallet::{call, open, take_job};

const INSTANCE: [u8; 32] = [10; 32];
const NOTES: [u8; 32] = [0xc5; 32];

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

/// Notes as everybody sees them, one of which has two SOL for the open wallet.
fn notes() -> Value {
    let to = ask(json!({ "address": { "nonce": "1" } })).unwrap()["address"].clone();
    let r = ask(json!({ "pay": { "address": to, "note": { "asset": "0", "amount": "2000000000" }, "random": hex(&[40; 32]) } })).unwrap();
    json!({ "account": hex(&NOTES), "asset": "7", "pool": hex(&[&[0xb0; 32][..], &[0; 18]].concat()), "slack": ["4096", "4096"], "floor": "1000", "epochSlots": "16", "exit": null,
        "profile": "everyday80", "leaves": [hex(&[1; 32]), r["commitment"]], "spent": [], "records": [r] })
}

fn order(of: &Value) -> Value {
    json!({ "of": of, "chainId": "8453", "delivery": hex(&[0xd1; 20]), "recipient": hex(&[0x22; 20]), "asset": hex(&[0; 20]), "amount": "1000000", "expiry": "1800000000",
        "lamports": "500000000", "fee": "5000", "lockFee": "7000", "random": hex(&[9; 32]) })
}

fn review(o: &Value) -> Value {
    ask(json!({ "review": { "request": { "reverseOrder": o }, "pins": pins() } })).unwrap()
}

fn approved(o: &Value) -> Value {
    let r = review(o);
    assert_eq!(r["refused"], Value::Null, "{r}");
    ask(json!({ "authorize": { "request": { "reverseOrder": o }, "pins": pins(), "shown": r["shown"], "random": hex(&[1; 32]) } })).unwrap()
}

fn locked(told: &Value) -> Terms {
    Terms::from_bytes(&un(&told["locked"]["terms"]).try_into().unwrap())
}

#[test]
fn lamports_are_locked_under_terms_that_pay_this_wallet_back() {
    open(&mut [7; 32]);
    let mut of = notes();
    let o = order(&of);
    let text: String = review(&o)["effects"].as_array().unwrap().iter().map(|e| format!("{} {}: {}\n", e["level"].as_str().unwrap(), e["label"].as_str().unwrap(), e["text"].as_str().unwrap())).collect();
    for says in ["pay Locks: 0.5 SOL", &format!("0x{}", hex(&[0x22; 20])), "on chain 8453", "0.499995 SOL comes back", &format!("danger Can take the lamports: the contract 0x{}", hex(&[0xd1; 20]))] {
        assert!(text.contains(says), "{says}: {text}");
    }
    let told = approved(&o);
    let job = take_job().expect("a job");
    let (t, l, inst) = (locked(&told), &told["locked"], short(&INSTANCE));

    // The terms are the ones asked for, and the refund is a note that this wallet finds by its record.
    assert_eq!((t.chain_id, t.delivery, t.recipient, t.asset, t.amount, t.expiry, t.lamports, t.fee), (8453, [0xd1; 20], [0x22; 20], [0; 20], 1_000_000, 1_800_000_000, 500_000_000, 5_000));
    assert_eq!(bytes(&t.notes), NOTES);
    let record = &l["record"];
    assert_eq!(un(&record["commitment"]), t.refund);
    assert_eq!(memo_digest(&un(&record["ciphertext"]), &un(&record["body"]).try_into().unwrap()), t.memo);
    of["leaves"].as_array_mut().unwrap().push(record["commitment"].clone());
    let mut found = record.clone();
    found["leafIndex"] = json!("2");
    of["records"].as_array_mut().unwrap().push(found);
    let has = |of: &Value| ask(json!({ "holdings": { "of": of, "pins": pins() } })).unwrap().as_array().unwrap().iter().map(|h| h["amount"].as_str().unwrap().to_string()).collect::<Vec<_>>();
    assert_eq!(has(&of), ["2000000000", "499995000"]);

    // What the page asks the network and the other chain by.
    assert_eq!((un(&l["account"]), un(&l["funded"])), (bytes(&t.address()).to_vec(), wide(&t.commitment(Stage::Funded)).to_vec()));
    assert_eq!((un(&l["order"]), un(&l["slot"])), (t.order(&inst).to_vec(), t.slot(&inst).to_vec()));
    assert_eq!([un(&l["call"]), vec![0x77; 32]].concat(), t.deliver_call(&inst, &[0x77; 32]));

    // The spend pays into that account, in that transaction, and nowhere else.
    let at = scope(&inst, &short(&NOTES));
    let salt = short(&un(&l["salt"]));
    let bound = |t: &Terms| pay_binding(&at, &tx_of(&salt, &[], &[t.notes, t.address()]), 500_007_000);
    let (job_, spend) = (Job::from_bytes(&job).unwrap(), Spend::from_bytes(&prove(&job).unwrap()).unwrap());
    spend.check(&at, 500_007_000, &bound(&t), job_.profile).unwrap();
    for other in [Terms { recipient: [0x23; 20], ..t }, Terms { refund: [3; 32], ..t }, Terms { delivery: [0xd2; 20], ..t }] {
        assert!(spend.check(&at, 500_007_000, &bound(&other), job_.profile).is_err());
    }

    // Another wallet does not find the refund.
    open(&mut [8; 32]);
    assert!(has(&of).is_empty());
}

#[test]
fn no_two_orders_have_one_refund_note() {
    open(&mut [7; 32]);
    let o = order(&notes());
    let first = locked(&approved(&o));
    assert_eq!(locked(&approved(&o)), first, "a request has one reading");
    for (field, value) in [("random", json!(hex(&[10; 32]))), ("amount", json!("1000001")), ("expiry", json!("1800000001"))] {
        let mut x = o.clone();
        x[field] = value;
        let t = locked(&approved(&x));
        assert!(t.refund != first.refund && t.address() != first.address(), "{field}");
    }
    take_job();
}

#[test]
fn what_is_no_payment_is_refused() {
    open(&mut [7; 32]);
    let o = order(&notes());
    for (field, value) in [("amount", json!("0")), ("recipient", json!(hex(&[0; 20]))), ("delivery", json!(hex(&[0; 20]))), ("recipient", json!(hex(&[0xd1; 20]))), ("lamports", json!("5000")),
        ("expiry", json!("1800000000000")), ("lamports", json!("3000000000"))] {
        let mut x = o.clone();
        x[field] = value;
        let r = review(&x);
        assert!(r["refused"].is_string(), "{field}");
        assert!(ask(json!({ "authorize": { "request": { "reverseOrder": x }, "pins": pins(), "shown": r["shown"], "random": hex(&[1; 32]) } })).is_err() && take_job().is_none());
    }
}
