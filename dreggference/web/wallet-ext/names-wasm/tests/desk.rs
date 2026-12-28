// SPDX-License-Identifier: AGPL-3.0-or-later
//! The desk, called as the wallet's page calls it (`src/names.ts`): whose directory it takes, and what it says of a saved name that is not what it was.
mod shown;
use serde_json::{Value, json};
use shown::{INSTANCE, LEASE, Network, call, v2};
use solana2_names::Desk;

fn book(d: &mut Desk, what: &str, petname: &str) -> Result<Value, String> {
    call(d, json!({ what: { "petname": petname } }), &[]).map(|(v, _)| v)
}

/// A handle that was found can be pinned; then the desk says who it is, and when it is somebody else's, and when it is gone.
#[test]
fn a_saved_name_that_is_not_what_it_was_is_said() {
    a_saved_name(|n, d, s, name| n.finds(d, s, name));
    // From the snapshot alone, as the page looks: the same is said, with nothing asked of the node.
    a_saved_name(|n, d, s, name| {
        let mut v = n.walks(d, s, name)?;
        if v["ended"]["why"] == "absent" {
            return Ok(json!({ "step": "absent" }));
        }
        let place = v["place"].take();
        for (to, from) in [("principal", "owner"), ("payment", "payment"), ("account", "account"), ("solana", "solana")] {
            v[to] = place[from].clone();
        }
        (v["step"], v["pinned"]) = (json!("opened"), json!(true));
        Ok(v)
    });
}

fn a_saved_name(finds: impl Fn(&Network, &mut Desk, &shown::Shown, &str) -> Result<Value, String>) {
    let n = Network::new();
    let (alice, bob) = (n.record("alice", 1, 1, 3), n.record("bob", 2, 2, 1));
    let d = &mut Desk::default();
    let s = n.shows(&[alice, bob.clone()], 1);
    n.takes(d, &s);
    assert!(book(d, "pin", "Mum").unwrap_err().contains("Look the name up first"));
    let found = finds(&n, d, &s, "alice").unwrap();
    assert_eq!((&found["step"], &found["pinned"], &found["petname"], &found["warning"]), (&json!("opened"), &json!(true), &Value::Null, &Value::Null));
    // The whole address that a private payment is made to, and nobody's label of themselves.
    assert_eq!((&found["payment"], &found["account"], &found["solana"], &found["edgeLabel"]), (&json!("01".repeat(1584)), &json!("01".repeat(32)), &json!("65".repeat(32)), &Value::Null));
    for hidden in ["", "Mum\u{202e}", "M\u{200b}um"] {
        assert!(book(d, "pin", hidden).is_err(), "{hidden:?}");
    }
    let pins = book(d, "pin", "Mum").unwrap();
    assert_eq!(pins["pins"], json!([{ "petname": "Mum", "name": "alice", "owner": found["principal"] }]));
    assert!(book(d, "pin", "Mother").unwrap_err().contains("“Mum”"), "the same person twice");
    assert_eq!(finds(&n, d, &s, "bob").unwrap()["petname"], Value::Null);
    // With a Cyrillic letter for the M.
    assert!(book(d, "pin", "\u{41c}um").unwrap_err().contains("“Mum”"), "a name that looks like one there is");
    let mum = finds(&n, d, &s, "alice").unwrap();
    assert_eq!((&mum["petname"], &mum["warning"]), (&json!("Mum"), &Value::Null));
    // A name that nobody has is nobody, and is not pinned.
    assert_eq!(finds(&n, d, &s, "carol").unwrap()["step"], "absent");
    assert!(book(d, "pin", "Carol").unwrap_err().contains("Look the name up first"));

    // The book is the same after it was put away, and is none with another digest.
    let (kept, bytes) = d.call(b"\"pins\"", &[]).unwrap();
    assert!(call(&mut Desk::default(), json!({ "book": { "digest": "00".repeat(32) } }), &bytes).is_err());
    let d = &mut Desk::default();
    assert_eq!(call(d, json!({ "book": { "digest": kept["digest"] } }), &bytes).unwrap().0, kept);

    // Her record of before: whoever shows it is behind what the user has seen.
    let s = n.shows(&[n.record("alice", 1, 1, 2), bob.clone()], 2);
    n.takes(d, &s);
    let older = finds(&n, d, &s, "alice").unwrap();
    assert!(older["petname"].is_null() && older["warning"].as_str().unwrap().contains("older state of “Mum”"), "{older}");

    // Her lease ran out, and somebody else registered the name, whose first record is number one. Whoever pays "Mum" is told, and she is Mum again only when the user says so.
    let s = n.shows(&[n.record("alice", 1, 5, 1), bob.clone()], 3);
    n.takes(d, &s);
    let changed = finds(&n, d, &s, "alice").unwrap();
    assert_eq!((&changed["petname"], &changed["account"]), (&Value::Null, &json!("05".repeat(32))));
    assert!(changed["warning"].as_str().unwrap().contains("another owner"), "{changed}");
    finds(&n, d, &s, "bob").unwrap();
    assert!(book(d, "repin", "Mum").unwrap_err().contains("another name"), "bob is not who was saved");
    finds(&n, d, &s, "alice").unwrap();
    book(d, "repin", "Mum").unwrap();
    let again = finds(&n, d, &s, "alice").unwrap();
    assert_eq!((&again["petname"], &again["warning"]), (&json!("Mum"), &Value::Null));

    // A directory without a saved name is said to be one, not a name that nobody has.
    let s = n.shows(&[bob], 4);
    n.takes(d, &s);
    assert!(finds(&n, d, &s, "alice").unwrap_err().contains("“Mum”"));
    assert!(book(d, "repin", "Mum").unwrap_err().contains("Look the name up first"), "nothing is left of whoever was found before");
    book(d, "unpin", "Mum").unwrap();
    assert_eq!(finds(&n, d, &s, "alice").unwrap()["step"], "absent");
}

#[test]
fn a_directory_is_the_ledgers_own() {
    let n = Network::new();
    let s = n.shows(&[], 0);
    let d = &mut Desk::default();
    // Each part of the state, and the account: anybody can have one with a state of their choice.
    for at in ["/account", "/state", "/boundFrame/directory", "/boundFrame/studio", "/boundFrame/doors", "/boundFrame/config", "/boundFrame/authority", "/boundFrame/dirAuthority",
        "/boundFrame/credShape", "/boundFrame/editPin", "/boundFrame/gatePin", "/boundFrame/studioPin"] {
        let mut r = s.root.clone();
        *r.pointer_mut(at).unwrap() = json!("0a".repeat(32));
        assert!(call(d, json!({ "root": r }), &[]).unwrap_err().contains("is not the ledger's"), "{at}");
    }
    assert!(v2(d, json!({ "terms": s.terms }), &n.params).is_err(), "nothing was taken");
    // The state of another ledger's directory has its own scope in it.
    let mut other = s.root.clone();
    other["instance"] = json!("0a".repeat(32));
    call(d, json!({ "root": other }), &[]).unwrap();
    assert!(v2(d, json!({ "terms": s.terms }), &n.params).is_err());

    let (treasury, price, most, grace) = LEASE;
    let said = n.takes(d, &s);
    assert_eq!((&said["treasury"], &said["lamports"], &said["slots"], &said["graceSlots"]), (&json!(hex::encode(treasury)), &json!(price.to_string()), &json!(most.to_string()), &json!(grace.to_string())));
    assert_eq!((&said["committee"], &said["total"], &said["threshold"], &said["nextSlot"], &said["web"]), (&json!(n.top()), &json!(3), &json!(2), &json!("1"), &json!(true)));
}

#[test]
fn root_ignores_unknown_node_fields_while_commands_stay_strict() {
    let s = Network::new().shows(&[], 0);
    let d = &mut Desk::default();
    let mut extended = s.root.clone();
    extended["proofMode"] = json!("l1_proof");
    extended["boundFrame"]["futureMeta"] = json!({ "rate": -0.25, "v": [1, 2] });
    call(d, json!({ "root": extended }), &[]).unwrap();

    for missing in ["account", "state", "instance", "boundFrame"] {
        let mut bad = s.root.clone();
        bad.as_object_mut().unwrap().remove(missing);
        let err = call(d, json!({ "root": bad }), &[]).unwrap_err();
        assert!(err.starts_with("Not a request:"), "missing {missing}: {err}");
    }
    let mut number = s.root.clone();
    number["boundFrame"]["liveCount"] = json!(0);
    assert!(call(d, json!({ "root": number }), &[]).unwrap_err().starts_with("Not a request:"));

    for bad in [
        json!({ "pin": { "petname": "Mum", "extra": 1 } }),
        json!({ "repin": { "petname": "Mum", "extra": 1 } }),
        json!({ "unpin": { "petname": "Mum", "extra": 1 } }),
        json!({ "book": { "digest": null, "extra": 1 } }),
        json!({ "v2": { "terms": { "v2": {}, "boundFrame": s.root["boundFrame"], "instance": hex::encode(INSTANCE) } } }),
        json!({ "find": { "name": "alice" } }),
        json!("whole"),
    ] {
        let err = call(d, bad.clone(), &[]).unwrap_err();
        assert!(err.starts_with("Not a request:"), "{bad} should fail to parse, and says {err}");
    }
}
