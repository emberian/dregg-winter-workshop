// SPDX-License-Identifier: AGPL-3.0-or-later
//! The note that an order from another chain names is the one that the wallet pays into when the order is filled.

use serde_json::{Value, json};
use solana2_wallet::{call, open};

fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

fn ask(op: &str, v: Value) -> Result<Value, String> {
    call(json!({ op: v }).to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn note(order: u8, lamports: &str) -> Value {
    ask("orderNote", json!({ "order": hex(&[order; 32]), "lamports": lamports })).unwrap()
}

/// What the wallet signs to pay `lamports` into a note, at the account's `nonce`.
fn paid(order: Option<u8>, lamports: &str, nonce: u64) -> Value {
    let pins = json!({ "bridge": hex(&[97; 32]), "vault": hex(&[8; 32]), "chain": hex(&[11; 50]), "instance": hex(&[10; 32]) });
    let mut shield = json!({ "account": hex(&[5; 32]) });
    if let Some(o) = order {
        shield["order"] = json!(hex(&[o; 32]));
    }
    let signed: Vec<String> = (0..nonce).map(|n| n.to_string()).collect();
    let request = json!({ "update": { "nonce": nonce.to_string(), "commitment": hex(&[&[1][..], &[0; 49]].concat()), "lamports": lamports, "fee": "5000", "what": { "shield": shield }, "until": "4", "salt": hex(&[1; 32]), "signed": signed } });
    let shown = ask("review", json!({ "request": request, "pins": pins })).unwrap();
    assert_eq!(shown["refused"], Value::Null);
    ask("authorize", json!({ "request": request, "pins": pins, "shown": shown["shown"], "random": hex(&[1; 32]) })).unwrap()["paid"].clone()
}

#[test]
fn an_order_names_the_note_that_is_paid_into_later() {
    open(&mut [7; 32]);
    let named = note(3, "500000000");
    // Whatever the account did meanwhile.
    for nonce in [0, 3] {
        assert_eq!(paid(Some(3), "500000000", nonce)["record"], named);
    }
    // It is this wallet's: whoever opens the wallet with nothing but its seed finds it.
    let mine = ask("scan", json!({ "records": [named], "scope": hex(&[9; 32]) })).unwrap();
    assert_eq!((mine[0]["commitment"].clone(), mine[0]["amount"].clone()), (named["commitment"].clone(), json!("500000000")));
    // Another order, amount or wallet is another note, and so is a payment that is for no order.
    for other in [note(4, "500000000"), note(3, "500000001"), paid(None, "500000000", 3)["record"].clone()] {
        assert_ne!(other["commitment"], named["commitment"]);
    }
    open(&mut [8; 32]);
    assert_ne!(note(3, "500000000")["commitment"], named["commitment"]);
}
