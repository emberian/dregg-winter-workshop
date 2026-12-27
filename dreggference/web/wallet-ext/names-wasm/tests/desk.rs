// SPDX-License-Identifier: AGPL-3.0-or-later
//! The desk, called as the wallet's page calls it (`src/names.ts`): whose directory it takes, and what it says of a saved name that is not what it was.
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::Wallet;
use oblivious_naming::job::Job;
use oblivious_naming::{DirectoryRoot, ObliviousDirectory, ZeroRevealProofBackend, ZeroRevealTx, ledger};
use serde_json::{Value, json};
use solana2_names::Desk;

const INSTANCE: [u8; 32] = [7; 32];
const STUDIO: [u8; 50] = [9; 50];
const DOORS: [u8; 32] = [8; 32];
const LETTERS: [u8; 32] = [3; 32];

/// Whoever has `secret` registers `name`.
fn registers(d: &mut ObliviousDirectory, name: &str, secret: u8) {
    let wallet = Wallet::from_seed(&[secret; 32], &[secret; 32]);
    let payment = wallet.address(&wallet.index(&[secret; 8])).0;
    let secret = [secret; 32];
    let job = Job { secret, random: secret, scope: ledger::scope(&INSTANCE), guardians: [0; 32], replaces: None, account: secret, solana: secret, payment, name: name.into() };
    let by = ZeroRevealProofBackend::UniformPlan(BinZkProfile::Everyday80);
    d.apply_tx(&ZeroRevealTx::of_job(&job, by).unwrap(), &[by]).unwrap();
}

/// What a node publishes in `epoch` of a directory with these names and their owners.
fn published(names: &[(&str, u8)], epoch: u64) -> (DirectoryRoot, Vec<u8>) {
    let mut d = ObliviousDirectory::new(ledger::scope(&INSTANCE), ledger::DEPTH, 50).unwrap();
    names.iter().for_each(|(name, owner)| registers(&mut d, name, *owner));
    let root = (0..epoch).map(|k| d.finalize_epoch(k + 1).unwrap()).last().unwrap();
    assert_eq!(root.epoch, epoch);
    (root, d.published())
}

/// The call that shows `r` as what the ledger's own account says.
fn shows(r: &DirectoryRoot) -> Value {
    let state = ledger::state(&ledger::names(r, &LETTERS, 4), &STUDIO, &DOORS);
    json!({ "root": hex::encode(r.to_bytes()), "lettersChain": hex::encode(LETTERS), "letters": "4", "studio": hex::encode(STUDIO), "doors": hex::encode(DOORS), "account": hex::encode(ledger::ACCOUNT),
        "state": hex::encode(state), "instance": hex::encode(INSTANCE) })
}

fn call(d: &mut Desk, request: Value, blob: &[u8]) -> Result<Value, String> {
    d.call(request.to_string().as_bytes(), blob).map(|(v, _)| v)
}

fn finds(d: &mut Desk, name: &str) -> Result<Value, String> {
    call(d, json!({ "find": { "name": name } }), &[])
}

/// The desk takes this directory, all of it.
fn takes(d: &mut Desk, (root, all): &(DirectoryRoot, Vec<u8>)) {
    call(d, json!({ "root": shows(root) }), &[]).unwrap();
    call(d, json!("whole"), all).unwrap();
}

#[test]
fn a_directory_is_the_ledgers_own_and_no_older_than_the_last() {
    let (early, late) = (published(&[("alice", 1)], 2), published(&[("alice", 1), ("bob", 2)], 3));
    let d = &mut Desk::default();
    let mut refused = |field: &str, value: String, why: &str| {
        let mut r = shows(&late.0);
        r[field] = value.into();
        let e = call(d, json!({ "root": r }), &[]).unwrap_err();
        assert!(e.contains(why), "{field}: {e}");
    };
    refused("instance", hex::encode([8; 32]), "another ledger's");
    for (field, value) in [
        ("root", hex::encode(early.0.to_bytes())),
        ("lettersChain", hex::encode([4; 32])),
        ("letters", "5".into()),
        ("studio", hex::encode([8; 50])),
        ("doors", hex::encode([7; 32])),
        ("state", hex::encode([0; 32])),
        // Anybody can have an account with a state of their choice.
        ("account", hex::encode([1; 32])),
    ] {
        refused(field, value, "is not the ledger's");
    }
    assert!(finds(d, "alice").is_err(), "nothing was taken");

    call(d, json!({ "root": shows(&late.0) }), &[]).unwrap();
    assert!(call(d, json!("whole"), &early.1).is_err(), "the names of another root");
    let mut other = late.1.clone();
    *other.last_mut().unwrap() ^= 1;
    assert!(call(d, json!("whole"), &other).is_err(), "a record that is not under the root");
    call(d, json!("whole"), &late.1).unwrap();
    assert_eq!(finds(d, "bob").unwrap()["account"], hex::encode([2; 32]));
    assert_eq!(finds(d, "carol"), Ok(Value::Null));
    assert!(call(d, json!({ "root": shows(&early.0) }), &[]).unwrap_err().contains("older directory"));
    assert_eq!(finds(d, "bob").unwrap()["name"], "bob", "it keeps the one it had");
}

#[test]
fn a_saved_name_that_is_not_what_it_was_is_said() {
    let d = &mut Desk::default();
    takes(d, &published(&[("alice", 1), ("bob", 2)], 1));
    let pin = |d: &mut Desk, what: &str, petname: &str| call(d, json!({ what: { "petname": petname } }), &[]);
    assert!(pin(d, "pin", "Mum").is_err(), "nobody was looked up");
    finds(d, "alice").unwrap();
    for hidden in ["", "Mum\u{202e}", "M\u{200b}um"] {
        assert!(pin(d, "pin", hidden).is_err(), "{hidden:?}");
    }
    pin(d, "pin", "Mum").unwrap();
    assert!(pin(d, "pin", "Mother").unwrap_err().contains("“Mum”"), "the same person twice");
    finds(d, "bob").unwrap();
    // With a Cyrillic letter for the M.
    assert!(pin(d, "pin", "\u{41c}um").unwrap_err().contains("“Mum”"), "a name that looks like one there is");
    let mum = finds(d, "alice").unwrap();
    assert_eq!((&mum["petname"], &mum["warning"]), (&json!("Mum"), &Value::Null));

    // The book is the same after it was put away, and is none with another digest.
    let (book, bytes) = d.call(b"\"pins\"", &[]).unwrap();
    assert!(call(&mut Desk::default(), json!({ "book": { "digest": hex::encode([0; 32]) } }), &bytes).is_err());
    let d = &mut Desk::default();
    assert_eq!(call(d, json!({ "book": { "digest": book["digest"] } }), &bytes).unwrap(), book);

    // The name has another owner: whoever pays "Mum" is told, and she is Mum again only when the user says so.
    takes(d, &published(&[("alice", 5), ("bob", 2)], 2));
    let changed = finds(d, "alice").unwrap();
    assert_eq!((&changed["petname"], &changed["account"]), (&Value::Null, &json!(hex::encode([5; 32]))));
    assert!(changed["warning"].as_str().unwrap().contains("another owner"), "{changed}");
    finds(d, "bob").unwrap();
    assert!(pin(d, "repin", "Mum").unwrap_err().contains("another name"), "bob is not who was saved");
    finds(d, "alice").unwrap();
    pin(d, "repin", "Mum").unwrap();
    assert_eq!(finds(d, "alice").unwrap()["petname"], "Mum");

    // A directory without a saved name is said to be one, not a name nobody has.
    takes(d, &published(&[("bob", 2)], 3));
    assert!(finds(d, "alice").unwrap_err().contains("“Mum”"));
    pin(d, "unpin", "Mum").unwrap();
    assert_eq!(finds(d, "alice"), Ok(Value::Null));
}

#[test]
fn root_ignores_unknown_node_fields_while_commands_stay_strict() {
    let dir = published(&[("alice", 1)], 2);
    let mut d = Desk::default();
    let expected = call(&mut d, json!({ "root": shows(&dir.0) }), &[]).unwrap();

    // Unknown future node fields on `root` (e.g. `proofMode`, nested metadata) are ignored.
    let mut extended = shows(&dir.0);
    extended["proofMode"] = json!("l1_proof");
    extended["l1Proved"] = json!(true);
    extended["futureMeta"] = json!({ "rate": -0.25, "v": [1, 2] });
    assert_eq!(call(&mut d, json!({ "root": extended }), &[]).unwrap(), expected);

    // Missing or malformed required fields on `root` still fail.
    for missing in ["root", "lettersChain", "letters", "studio", "doors", "account", "state", "instance"] {
        let mut bad = shows(&dir.0);
        bad.as_object_mut().unwrap().remove(missing);
        let err = call(&mut d, json!({ "root": bad }), &[]).unwrap_err();
        assert!(err.starts_with("Not a request:"), "missing {missing}: {err}");
    }
    let mut bad_type = shows(&dir.0);
    bad_type["letters"] = json!(4);
    assert!(call(&mut d, json!({ "root": bad_type }), &[]).unwrap_err().starts_with("Not a request:"));

    // Page-to-worker command envelopes stay strict and refuse unknown fields.
    for bad_cmd in [
        json!({ "find": { "name": "alice", "extra": 1 } }),
        json!({ "pin": { "petname": "Mum", "extra": 1 } }),
        json!({ "repin": { "petname": "Mum", "extra": 1 } }),
        json!({ "unpin": { "petname": "Mum", "extra": 1 } }),
        json!({ "keys": { "random": hex::encode([1; 32]), "extra": 1 } }),
        json!({ "ask": { "name": "alice", "extra": 1 } }),
        json!({ "book": { "digest": null, "extra": 1 } }),
        json!({ "seal": { "to": "00", "seed": "00", "random": "00", "extra": 1 } }),
        json!({ "unknownCommand": {} }),
    ] {
        let err = call(&mut d, bad_cmd.clone(), &[]).unwrap_err();
        assert!(err.starts_with("Not a request:"), "command {bad_cmd} should fail parse, got {err}");
    }
}
