// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the wallet signs in a token launch. The pocket's leaf and the launch's commitment are built here by the ledger's formulas
//! (`step/closing/launchpad.rs`: `Pocket::leaf`, `Venue::commitment`), from what the wallet tells of the pocket.
use dsig_field::keccak::TurboShake256;
use serde_json::{Value, json};
use solana2_wallet::engine::step::{GENERATION, Root, chain, short, wide};
use solana2_wallet::json::hex;
use solana2_wallet::{call, open};

fn ask(op: &str, v: Value) -> Result<Value, String> {
    call(json!({ op: v }).to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}
fn root(r: &Root) -> Value {
    json!(hex(&wide(r)[..32]))
}
fn of(v: &Value) -> Root {
    let s = v.as_str().unwrap();
    let b: [u8; 32] = std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap());
    short(&b)
}
fn pins() -> Value {
    json!({ "instance": root(&[1; 4]), "vault": root(&[2; 4]) })
}
const PLACE: [u64; 2] = [5, 9];
fn place() -> Value {
    json!({ "home": root(&[3; 4]), "index": PLACE[0].to_string(), "opened": PLACE[1].to_string() })
}

/// A pocket of 1000 lamports and no tokens that made two turns, last in slot 70: the launch that has it.
fn before(mine: &Value, parts: &[Root], path: &[Root]) -> Root {
    let mut h = TurboShake256::new(0x1f);
    h.absorb(b"DRGSESS1");
    for w in of(&mine["publicKey"]).into_iter().chain([1000, 0, 2]).chain([60; 4]) {
        h.absorb_u64(w);
    }
    let session = short(&h.digest32());
    let mut node = chain(&[session, of(&mine["owner"]), of(&mine["signer"]), of(&mine["exitKey"]), [PLACE[1], 0, 0, 0], [61; 4], [0, 70, 0, 0]]);
    let pair = |a: Root, b: Root| dsig_solana_wire::ledger_run::compress(&a, &b);
    for (level, side) in path.iter().enumerate() {
        node = if PLACE[0] >> level & 1 == 1 { pair(*side, node) } else { pair(node, *side) };
    }
    let mut all = parts.to_vec();
    all.insert(6, node);
    chain(&all)
}

/// Ten tokens for at most 50 lamports, as an honest node shows them for 40.
fn honest(count: u64, key: Option<&Value>, signed: Option<&[u64]>) -> (Value, Value) {
    let mine = ask("launchPlace", json!({ "place": place(), "pins": pins() })).unwrap();
    let mut symbol = [0; 32];
    symbol[..3].copy_from_slice(b"SKY");
    let parts: Vec<Root> = (20..27).map(|n| if n == 23 { short(&symbol) } else { [n; 4] }).collect();
    let path: Vec<Root> = (40..47).map(|n| [n; 4]).collect();
    let list = |l: &[Root]| l.iter().map(root).collect::<Vec<_>>();
    let state = json!({
        "slot": "71", "nonce": "12", "before": root(&before(&mine, &parts, &path)), "old": list(&parts), "state": list(&parts), "path": list(&path),
        "tape": root(&[62; 4]), "tapeWas": root(&[61; 4]), "saltWas": root(&[60; 4]), "slotWas": "70", "was": ["1000", "0", "2"], "now": ["960", "10", "3"],
        "signerNonce": count.to_string(), "signerKey": key.unwrap_or(&mine["signerKey"]), "salt": root(&[63; 4]),
        "signed": signed.map(|l| l.iter().map(u64::to_string).collect::<Vec<_>>()),
    });
    (turn(json!(["1000", "0", "2"])), state)
}
fn turn(pocket: Value) -> Value {
    json!({ "place": place(), "symbol": "SKY", "cash": pocket[0], "tokens": pocket[1], "turns": pocket[2], "act": { "trade": { "tokens": "10", "limit": "50" } } })
}
fn sign(turn: &Value, state: &Value) -> Result<Value, String> {
    let shown = ask("review", json!({ "request": { "launchTurn": turn }, "pins": pins() })).unwrap();
    assert_eq!(shown["refused"], Value::Null, "{shown}");
    let mut whole = turn.clone();
    whole["state"] = state.clone();
    ask("authorize", json!({ "request": { "launchTurn": whole }, "pins": pins(), "shown": shown["shown"], "random": hex(&[9; 32]) }))
}

#[test]
fn a_node_cannot_have_more_signed_than_was_approved() {
    open(&mut [0x37; 32]);
    let (approved, state) = honest(0, None, Some(&[]));
    let good = sign(&approved, &state).unwrap();
    assert!(good["auth"].is_string() && good["change"].is_null(), "{good}");
    let with = |l: &[(&str, Value)]| {
        let mut s = state.clone();
        l.iter().for_each(|(k, v)| s[*k] = v.clone());
        s
    };
    // Five hundred tokens for nine hundred, with a balance made up so that it looks like ten for fifty.
    let lie = with(&[("was", json!(["150", "490", "2"])), ("now", json!(["100", "500", "3"]))]);
    assert!(sign(&approved, &lie).unwrap_err().contains("not as you saw it"));
    // The page was shown that balance too: then the launch before is another one.
    assert!(sign(&turn(json!(["150", "490", "2"])), &lie).unwrap_err().contains("another pocket"));
    let mut other = state["state"].clone();
    other[3] = root(&[23; 4]);
    for bad in [with(&[("now", json!(["949", "10", "3"]))]), with(&[("now", json!(["960", "9", "3"]))]), with(&[("state", other)]), with(&[("slotWas", json!("69"))])] {
        assert!(sign(&approved, &bad).is_err());
    }
    // An approval is for one turn of the pocket.
    assert!(sign(&turn(json!(["1000", "0", "3"])), &state).is_err());
}

#[test]
fn a_device_without_a_list_changes_the_key_before_it_signs() {
    open(&mut [0x37; 32]);
    let (mut count, mut key, mut list, mut changes) = (4, None::<Value>, None::<Vec<u64>>, 0);
    let go = |count: u64, key: &Option<Value>, list: &mut Option<Vec<u64>>| {
        let (t, state) = honest(count, key.as_ref(), list.as_deref());
        let s = sign(&t, &state).unwrap();
        let all = list.get_or_insert_with(Vec::new);
        for u in s["uses"].as_array().unwrap() {
            let n = u["nonce"].as_str().unwrap().parse().unwrap();
            assert!(!all.contains(&n), "the key {n} signs twice");
            all.push(n);
        }
        s
    };
    loop {
        let s = go(count, &key, &mut list);
        if s["change"].is_null() {
            assert!(s["auth"].is_string());
            break;
        }
        assert!(s["auth"].is_null());
        changes += 1;
        assert!(changes <= 3, "more changes than the wallet makes");
        (key, count) = (Some(s["change"]["next"].clone()), (count / GENERATION + 1) * GENERATION);
    }
    assert!(changes > 0);
    // With its list it goes on, without another change.
    assert!(go(count, &key, &mut list)["auth"].is_string());
}
