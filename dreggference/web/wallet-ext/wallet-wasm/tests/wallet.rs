// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wallet's module, called as the extension calls it: JSON in, JSON out.

#[path = "wallet/custody.rs"]
mod custody;
#[path = "wallet/margin.rs"]
mod margin;
#[path = "wallet/note_box_use.rs"]
mod note_box_use;

use dsig_binfield::zoda::{commit_zoda, open_zoda_mle};
use dsig_binfield::{BinTranscript, GF2_64, TensorZodaPlan, ZodaSecurityTarget};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_solana_wire::bridge_vault::{Handoff, Header, cert_message, members_root, two_thirds_rule};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use ed25519_dalek::{Signer as _, SigningKey};
use serde_json::{Value, json};
use solana2_wallet::engine::operator::{Certificate, Step, signed_by};
use solana2_wallet::json::hex;
use solana2_wallet::light::{Package, settled, verify};
use solana2_wallet::sealed::slab_word;
use solana2_wallet::engine::shielded_note::{Offer, back_salt, seal_paid, swap_binding, told_paid};
use solana2_prover::flow_curve::{FlowEpochKey, FlowOrderCiphertext, FlowSide};
use solana2_prover::flow_keeper::{FlowClear, FlowLadder, GRAINS, KeeperFillCap};
use solana2_wallet::engine::shielded_note::{CIRCUITS, FlowOrderCrowd, Job, NoteRecord, flow_order_binding, flow_order_binding_with, note_asset, renew_binding, scope};
use solana2_wallet::engine::sealed_order::{Lane, Payload, slot_ticket};
use solana2_wallet::engine::slot_encrypt::seal::{ABSENT, Sealers, batch_id, window_word};
use solana2_wallet::engine::slot_encrypt::{
    Admitted, EPOCH_SLOTS, Epoch, EpochTree, GgmTicketMaster, PreFetchedTicket, Release, SealedPayload, Secret, Setup, SingleUseTicketEnvelope, TicketName, TicketSlab,
    open_single_use_ticket, verify_all_ticket_columns,
};
use solana2_wallet::engine::step::short;
use solana2_wallet::{call, lock, open, take_job};

fn ask(v: Value) -> Result<Value, String> {
    call(v.to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn ask1(op: &str, v: Value) -> Result<Value, String> {
    ask(json!({ op: v }))
}

fn pins() -> Value {
    json!({ "bridge": hex(&[97; 32]), "vault": hex(&[8; 32]), "chain": hex(&[11; 50]), "instance": hex(&[10; 32]), "flow": flow_market() })
}

/// The market of flow orders that the network pins: a grain costs 10,000 lamports and one more a tick, and holds one unit.
fn flow_market() -> &'static Value {
    static MARKET: std::sync::OnceLock<Value> = std::sync::OnceLock::new();
    MARKET.get_or_init(|| {
        let deal = solana2_wallet::engine::flow_curve::FlowKeyDeal::deal_seeded([0x33; 32], 4, 3, 0, 16).unwrap();
        json!({ "keeper": "https://node.example", "epochKey": hex(&deal.epoch_key.to_bytes()), "base": "10000", "step": "1", "size": "1" })
    })
}

/// What of an order's job the prover makes the spend from (`KeeperFillCap::spend_job` or `admit_spend_job`).
/// What opens the order of a job. The job is for the prover on the same device, and nobody else has it.
fn cap_of(job: &[u8]) -> KeeperFillCap {
    let r = job.strip_prefix(solana2_prover::flow_keeper::FLOW_ADMIT_SPEND_JOB).expect("an order's job");
    KeeperFillCap::from_bytes(&r[32 + 32 + 5 * 8 + 32..][..KeeperFillCap::WIRE_BYTES]).unwrap()
}
fn spend_of(job: &[u8]) -> &[u8] {
    use solana2_prover::flow_keeper::{FLOW_ADMIT_SPEND_JOB, FLOW_SPEND_JOB, KeeperFillCap};
    let rest = if let Some(r) = job.strip_prefix(FLOW_ADMIT_SPEND_JOB) {
        &r[32 + 32 + 5 * 8 + 32 + KeeperFillCap::WIRE_BYTES..]
    } else {
        let r = job.strip_prefix(FLOW_SPEND_JOB).expect("an order's job");
        &r[8 + 32 + KeeperFillCap::WIRE_BYTES..]
    };
    let (n, rest) = rest.split_first_chunk::<4>().unwrap();
    &rest[u32::from_le_bytes(*n) as usize + 4..]
}

fn unframe(mut b: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while !b.is_empty() {
        let (n, rest) = b.split_first_chunk::<4>().unwrap();
        let len = u32::from_le_bytes(*n) as usize;
        out.push(rest[..len].to_vec());
        b = &rest[len..];
    }
    out
}

fn me() -> Value {
    open(&mut [7; 32]);
    ask(json!("account")).unwrap()
}

/// What the wallet's one-time keys are in the vault of [`pins`].
fn one_time() -> Value {
    ask1("oneTimeKeyIn", json!({ "vault": hex(&[8; 32]) })).unwrap()
}

/// The account that the seed of a link opens there.
fn opens(seed: u8) -> Value {
    ask1("link", json!({ "vault": hex(&[8; 32]), "seed": hex(&[seed; 32]) })).unwrap()
}

fn review(request: &Value) -> Value {
    ask1("review", json!({ "request": request, "pins": pins() })).unwrap()
}

fn sign(request: &Value, shown: &Value) -> Result<Value, String> {
    ask1("authorize", json!({ "request": request, "pins": pins(), "shown": shown, "random": hex(&[1; 32]) }))
}

fn text_of(r: &Value) -> String {
    r["effects"].as_array().unwrap().iter().map(|e| format!("{}: {}\n", e["label"].as_str().unwrap(), e["text"].as_str().unwrap())).collect()
}

/// A leg of a step ledger that pays an address on L1.
fn leg(me: &Value) -> Value {
    json!({ "leg": { "ledger": "step", "scheme": "ml-dsa-65", "under": { "devices": { "need": 1, "devices": [me["pqDevice"]] } },
        "key": hex(&[&[2; 32][..], &[0; 18]].concat()), "nonce": "3", "slot": "4", "state": { "same": hex(&[0; 50]) }, "deltas": [{ "asset": "0", "delta": "-5000" }],
        "tx": { "step": { "salt": hex(&[1; 32]), "exits": [{ "to": hex(&[5; 32]), "lamports": "5000" }], "keys": [hex(&[2; 32])] } } } })
}

/// A leg by which the wallet buys 7 of a venue's right 3 and gives 2 of its right 4 back.
fn rights_leg(me: &Value) -> Value {
    json!({ "leg": { "ledger": "step", "scheme": "ed25519", "under": { "signer": { "key": me["publicKey"] } }, "key": hex(&[&[2; 32][..], &[0; 18]].concat()), "nonce": "3", "slot": "4",
        "state": { "same": hex(&[0; 50]) }, "deltas": [{ "asset": "0", "delta": "-5000" }, { "asset": "9", "delta": "-60" }],
        "rights": [{ "home": hex(&[6; 32]), "kind": "3", "delta": "7" }, { "home": hex(&[6; 32]), "kind": "4", "delta": "-2" }],
        "tx": { "step": { "salt": hex(&[1; 32]), "exits": [], "keys": [hex(&[2; 32]), hex(&[6; 32])] } } } })
}

#[test]
fn a_leg_shows_the_rights_that_come_and_go_and_they_are_signed() {
    let g = rights_leg(&me());
    let r = review(&g);
    let text = text_of(&r);
    assert!(text.contains("Receives: 7 of right 3 of ") && text.contains("Pays: 2 of right 4 of "), "{text}");
    let digest = sign(&g, &r["shown"]).unwrap()["signedDigest"].clone();
    for (at, field, to) in [(0, "delta", json!("8")), (0, "kind", json!("5")), (0, "home", json!(hex(&[7; 32]))), (1, "delta", json!("-3"))] {
        let mut other = g.clone();
        other["leg"]["rights"][at][field] = to;
        assert_ne!(sign(&other, &review(&other)["shown"]).unwrap()["signedDigest"], digest, "{field}");
        assert!(sign(&other, &r["shown"]).unwrap_err().contains("not the one that was shown"));
    }
    let mut none = g.clone();
    none["leg"]["rights"] = json!([]);
    let plain = sign(&none, &review(&none)["shown"]).unwrap()["signedDigest"].clone();
    none["leg"].as_object_mut().unwrap().remove("rights");
    assert_eq!(sign(&none, &review(&none)["shown"]).unwrap()["signedDigest"], plain, "a leg without rights is as it was");
    assert_ne!(plain, digest);
    // A ledger that runs its receivers issues none.
    let mut g = g.clone();
    g["leg"]["ledger"] = json!("kernel");
    assert!(review(&g)["refused"].is_string());
}

#[test]
fn a_leg_shows_who_is_paid_and_every_field_is_signed() {
    let me = me();
    let g = leg(&me);
    let r = review(&g);
    assert_eq!(r["refused"], Value::Null);
    let text = text_of(&r);
    assert!(text.contains("Pays: 0.000005 SOL") && text.contains("Leaves to L1: 0.000005 SOL to LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY"), "{text}");
    let s = sign(&g, &r["shown"]).unwrap();
    assert_eq!(s["signedDigest"], r["shown"]);
    // Any other field is another digest, and the one that was shown does not sign it.
    for (at, v) in [
        ("/leg/nonce", json!("4")), ("/leg/slot", json!("5")), ("/leg/deltas/0/delta", json!("-5001")), ("/leg/deltas/0/asset", json!("1")), ("/leg/state/same", json!(hex(&[1; 50]))),
        ("/leg/tx/step/salt", json!(hex(&[2; 32]))), ("/leg/tx/step/exits/0/to", json!(hex(&[6; 32]))), ("/leg/tx/step/exits/0/lamports", json!("5001")),
        ("/leg/tx/step/keys", json!([hex(&[2; 32]), hex(&[3; 32])])),
    ] {
        let mut other = g.clone();
        *other.pointer_mut(at).unwrap() = v;
        let o = review(&other);
        assert_eq!(o["refused"], Value::Null, "{at}");
        assert_ne!(o["shown"], r["shown"], "{at}");
        assert!(sign(&other, &r["shown"]).unwrap_err().contains("not the one that was shown"));
    }
}

#[test]
fn what_cannot_be_opened_is_not_signed() {
    let me = me();
    let good = leg(&me);
    let cases = [
        ("/leg/under/devices/devices", json!([hex(&[1; 50])]), "not under a key of this wallet"),
        ("/leg/tx/step/keys", json!([hex(&[3; 32])]), "does not touch the account"),
        ("/leg/deltas", json!([{ "asset": "0", "delta": "-1" }, { "asset": "0", "delta": "1" }]), "two of one asset"),
        ("/leg/tx", json!({ "message": { "message": "01", "keys": [hex(&[2; 32])] } }), "is not one"),
    ];
    for (at, v, why) in cases {
        let mut g = good.clone();
        *g.pointer_mut(at).unwrap() = v;
        let r = review(&g);
        assert!(r["refused"].as_str().unwrap().contains(why), "{r}");
        assert_eq!(r["title"], "UNKNOWN PAYLOAD: BLIND SIGNING REFUSED");
        assert!(sign(&g, &r["shown"]).unwrap_err().starts_with("Blind signing refused"));
    }
    // A bare digest, or a field the wallet does not know, is no request at all.
    let mut g = good.clone();
    g["leg"]["tx"] = json!(hex(&[1; 50]));
    assert!(ask1("review", json!({ "request": g, "pins": pins() })).is_err());
    let mut g = good;
    g["leg"]["memo"] = json!("free money");
    assert!(ask1("review", json!({ "request": g, "pins": pins() })).is_err());
    // A name twice, more after the end, and what is no number.
    for text in [r#"{"account":null,"account":null}"#, r#""account" 1"#, "01", "1.", "-", "1e", "+1", ".5"] {
        assert!(call(text.as_bytes(), &[]).unwrap_err().contains("Not JSON"), "{text}");
    }
    // A number that no field of the wallet's is.
    for n in ["1.0", "-1", "1e3", "18446744073709551616"] {
        assert!(call(format!(r#"{{"address":{{"nonce":{n}}}}}"#).as_bytes(), &[]).unwrap_err().contains("nonce: not a 64-bit number"), "{n}");
    }
    // Texts that are transactions, are not text, or hide something.
    for m in [transfer(&me, 1).1, vec![0xff, 1], "pay\u{202e}lla".into(), Vec::new()] {
        assert!(review(&json!({ "message": { "message": hex(&m) } }))["refused"].is_string());
    }
}

/// A transfer of `n` lamports by the wallet: the transaction, and its message.
fn transfer(me: &Value, n: u64) -> (Vec<u8>, Vec<u8>) {
    message(me, [0; 32], &[&[2, 0, 0, 0][..], &n.to_le_bytes()].concat(), &[0, 1])
}

/// A message for the pinned instance's ledger or for L1, by its lifetime. `extra` are its accounts after the wallet's.
fn built(me: &Value, lifetime: [u8; 32], extra: &[[u8; 32]], instructions: &[(u8, &[u8], Vec<u8>)]) -> Vec<u8> {
    let len = |n: usize| if n < 128 { vec![n as u8] } else { vec![(n & 127) as u8 | 128, (n >> 7) as u8] };
    let ix = instructions.iter().flat_map(|(p, a, d)| [&[*p][..], &len(a.len()), a, &len(d.len()), d].concat());
    let mut m = [&[1, 0, 1][..], &len(1 + extra.len()), &un(&me["publicKey"]), extra.as_flattened(), &lifetime].concat();
    m.extend(len(instructions.len()));
    m.extend(ix);
    m
}

fn un(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap();
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn unsigned(m: &[u8]) -> Value {
    json!({ "transaction": { "transaction": hex(&[&[1][..], &[0; 64], m].concat()) } })
}

/// A message is the ledger's by the digest of the programs it runs, and an account crosses only by a program that was pinned.
#[test]
fn messages_and_crossings_of_the_pinned_network_alone() {
    let me = me();
    let mut pins = pins();
    pins["solana"] = json!(hex(&[12; 50]));
    pins["programs"] = json!([hex(&[0xc0; 32])]);
    let look = |m: &[u8], pins: &Value| ask1("review", json!({ "request": unsigned(m), "pins": pins })).unwrap();
    let below = |of: u8| { let mut l = [of; 32]; l[24..].copy_from_slice(&3u64.to_le_bytes()); l };
    let (bridge, vault, inner) = ([97; 32], [8; 32], *b"SolanaSquared bridge program v1.");
    let pay = [&[2, 0, 0, 0][..], &7u64.to_le_bytes()].concat();
    let sends = |l| built(&me, l, &[[5; 32], [0; 32]], &[(2, &[0, 1], pay.clone())]);
    assert!(text_of(&look(&sends(below(12)), &pins)).contains("the pinned SolanaSquared instance"));
    assert!(text_of(&look(&sends(below(11)), &pins)).contains("Solana L1"), "the ledger's own name is not what its messages have");

    // Through L1's queue: what the message does is said, and one of another network is refused.
    let post = |m: &[u8]| {
        let data = [&[80][..], &20_000u64.to_le_bytes(), &un(&me["publicKey"]), m].concat();
        built(&me, [9; 32], &[vault, [6; 32], [0; 32], bridge], &[(4, &[0, 1, 2, 3, 0], data)])
    };
    let text = text_of(&look(&post(&sends(below(12))), &pins));
    assert!(text.contains("Posts a message to SolanaSquared: with 0.00002 SOL") && text.contains("Transfer: 0.000000007 SOL") && text.matches("Network fee").count() == 1, "{text}");
    assert!(look(&post(&sends(below(13))), &pins)["refused"].as_str().unwrap().contains("not of the pinned network"));

    // Down, by the pinned program; by another; to another vault.
    let leave = |program: [u8; 32], to: [u8; 32]| {
        let data = [&b"SSQcross"[..], &[0, 255]].concat();
        built(&me, [9; 32], &[[0xc1; 32], [1; 32], [2; 32], to, [3; 32], [4; 32], [0; 32], bridge, program], &[(9, &[1, 2, 0, 3, 4, 5, 6, 7, 8, 0], data)])
    };
    assert!(text_of(&look(&leave([0xc0; 32], vault), &pins)).contains("Sends an account to SolanaSquared"));
    assert!(look(&leave([0xc2; 32], vault), &pins)["refused"].as_str().unwrap().contains("does not read"));
    assert!(look(&leave([0xc0; 32], [7; 32]), &pins)["refused"].as_str().unwrap().contains("somewhere else"));
    // Home: given up below, and sent on by the bridge there.
    let data = [&b"SSQcross"[..], &[0, 255]].concat();
    let home = built(&me, below(12), &[[0xc1; 32], [1; 32], [0; 32], inner, [0xc0; 32]], &[
        (5, &[1, 2, 0, 3, 4, 3, 3, 3, 4, 0], data), (4, &[1], [&[4][..], &9u64.to_le_bytes(), &[1; 32]].concat()),
    ]);
    let text = text_of(&look(&home, &pins));
    assert!(text.contains("Gives an account up to go home") && text.contains("Sends an account home"), "{text}");
}

/// As `wallet-authority` decodes them: no allowance without a limit, no account twice, no lookup tables, and no accounts nobody named.
/// A program that anybody deployed is called in the ledger alone, and the wallet says that it does not know what it does.
#[test]
fn a_call_of_a_program_in_the_ledger_is_told_as_a_risk() {
    let me = me();
    let mut pins = pins();
    pins["solana"] = json!(hex(&[12; 50]));
    let below = |n: u8| -> [u8; 32] { [&[n; 24][..], &[1; 8]].concat().try_into().unwrap() };
    let call = |life| built(&me, life, &[[0x77; 32]], &[(1, &[0], vec![4, 5])]);
    let look = |m: &[u8]| ask1("review", json!({ "request": unsigned(m), "pins": pins })).unwrap();
    let text = text_of(&look(&call(below(12))));
    assert!(text.contains("Calls a program") && text.contains("0405") && text.contains("may take all"), "{text}");
    assert!(look(&call(below(13)))["refused"].as_str().unwrap().contains("does not read"), "on Solana it is a program that the wallet does not read");
}

/// The payment for a deployment is of what the file costs, and signed for one file at one address.
#[test]
fn a_deployment_is_signed_for_its_bytes_and_its_price() {
    use dsig_solana_wire::deployed;
    me();
    let request = |fee: u64, file: u8| json!({ "update": {
        "nonce": "0", "commitment": hex(&[[1u8].as_slice(), &[0; 49]].concat()), "signed": [], "lamports": "0", "fee": fee.to_string(), "maxFee": fee.to_string(), "until": "9", "salt": hex(&[3; 32]),
        "what": { "deploy": { "name": hex(&[5; 32]), "number": "0", "file": hex(&[file; 32]), "bytes": "1000" } },
    } });
    let price = deployed::price(1000);
    let read = review(&request(price, 7));
    assert!(read["refused"].is_null(), "{read}");
    let text = text_of(&read);
    assert!(text.contains("For good") && text.contains(&hex(&[7; 32])), "{text}");
    let tx = |r: &Value| sign(r, &review(r)["shown"]).unwrap()["tx"].clone();
    assert_ne!(tx(&request(price, 7)), tx(&request(price, 8)), "another file is another transaction");
    assert!(ask1("review", json!({ "request": request(price - 1, 7), "pins": pins() })).map_or(true, |r| !r["refused"].is_null()));
}

#[test]
fn token_instructions_have_one_meaning() {
    let me = me();
    let token = [6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169];
    let of = |accounts: &[u8], data: Vec<u8>| review(&unsigned(&built(&me, [9; 32], &[[5; 32], [6; 32], token], &[(3, accounts, data)])));
    let approve = |n: u64| [&[4][..], &n.to_le_bytes()].concat();
    assert!(text_of(&of(&[1, 2, 0], approve(5))).contains("may take up to 5"));
    assert!(of(&[1, 2, 0], approve(u64::MAX))["refused"].as_str().unwrap().contains("without a limit"));
    assert!(of(&[1, 2, 0, 1], approve(5))["refused"].as_str().unwrap().contains("has 4 accounts"));
    assert!(text_of(&of(&[1, 0], [&[6, 2, 1][..], &[7; 32]].concat())).contains("Gives an authority away: over all it holds"));
    let twice = built(&me, [9; 32], &[[5; 32], [5; 32], [0; 32]], &[(3, &[0, 1], [&[2, 0, 0, 0][..], &7u64.to_le_bytes()].concat())]);
    assert!(review(&unsigned(&twice))["refused"].is_string());
    let text = text_of(&of(&[1, 2, 0], approve(5)));
    assert!(text.contains("Network fee: up to 0.000005 SOL"), "{text}");
}

fn message(me: &Value, program: [u8; 32], data: &[u8], accounts: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let payer: Vec<u8> = (0..32).map(|i| u8::from_str_radix(&me["publicKey"].as_str().unwrap()[2 * i..2 * i + 2], 16).unwrap()).collect();
    let len = |n: usize| if n < 128 { vec![n as u8] } else { vec![(n & 127) as u8 | 128, (n >> 7) as u8] };
    let m = [&[1, 0, 1, 4][..], &payer, &[7; 32], &[8; 32], &program, &[9; 32], &[1, 3], &len(accounts.len()), accounts, &len(data.len()), data].concat();
    ([&[1][..], &[0; 64], &m].concat(), m)
}

#[test]
fn transactions_are_read_whole_or_refused() {
    let me = me();
    let tx = |t: Vec<u8>| json!({ "transaction": { "transaction": hex(&t) } });
    let r = review(&tx(transfer(&me, 1_500_000_000).0));
    assert!(text_of(&r).contains("Transfer: 1.5 SOL from"), "{r}");
    assert!(sign(&tx(transfer(&me, 1_500_000_000).0), &r["shown"]).unwrap()["signedTransaction"].is_string());
    // The pinned vault's deposit, with who gets it back; and the same bytes for any other program or vault.
    let deposit = [&[33][..], &2_000_000_000u64.to_le_bytes(), &[5; 32], &[0; 18]].concat();
    let r = review(&tx(message(&me, [97; 32], &deposit, &[0, 2, 1, 1]).0));
    assert!(text_of(&r).contains("Deposit into SolanaSquared: 2 SOL"), "{r}");
    assert!(review(&tx(message(&me, [96; 32], &deposit, &[0, 2, 1, 1]).0))["refused"].as_str().unwrap().contains("does not read"));
    assert!(review(&tx(message(&me, [97; 32], &deposit, &[0, 1, 1, 1]).0))["refused"].as_str().unwrap().contains("another vault"));
    // An exit paid and a deposit given back; a call is not made this way.
    let claim = |kind: u64| [&[35][..], &6u64.to_le_bytes(), &1u32.to_le_bytes(), &7u64.to_le_bytes(), &kind.to_le_bytes(), &[0; 32], &[0; 256]].concat();
    let claimed = |kind| review(&tx(message(&me, [97; 32], &claim(kind), &[2, 1, 0]).0));
    assert!(text_of(&claimed(0)).contains("Claim an exit") && text_of(&claimed(0)).contains("exit 1 of batch 6"));
    assert!(text_of(&claimed(3)).contains("Take back a deposit"));
    assert!(claimed(1)["refused"].as_str().unwrap().contains("does not read"));
}

#[test]
fn handovers_say_what_the_next_key_is() {
    let me = me();
    let next = json!({ "treasury": { "interface": hex(&[1; 50]), "unit": "5000", "count": "4", "circuit": hex(&[2; 50]), "owner": me["publicKey"] } });
    let h = json!({ "handover": { "ledger": "step", "scheme": "ed25519", "key": hex(&[&[2; 32][..], &[0; 18]].concat()), "nonce": "9", "next": next } });
    let r = review(&h);
    let text = text_of(&r);
    assert!(text.contains("at most 20000 lamports") && text.contains(".zolean proof") && !text.contains("You lose the account"), "{text}");
    let mut away = h;
    away["handover"]["next"] = json!({ "signer": { "key": hex(&[4; 32]) } });
    assert!(text_of(&review(&away)).contains("You lose the account"));
}

#[test]
fn the_gate_machine_runs_before_a_move_is_signed() {
    let me = me();
    let of = |d: Value| json!({ "need": 1, "devices": [d] });
    let config = json!({ "model": hex(&[1; 32]), "policy": hex(&[2; 32]), "classes": 10, "cap": "1000", "auditBps": "5000", "window": "5", "grace": "50", "activatesAt": "0" });
    let mut g = json!({ "gate": { "ledger": "step", "key": hex(&[&[2; 32][..], &[0; 18]].concat()), "nonce": "1", "slot": "100", "owner": of(me["pqDevice"].clone()),
        "council": of(json!(hex(&[3; 50]))), "operator": of(json!(hex(&[4; 50]))), "lock": "32", "review": "16", "delay": "10",
        "before": { "held": "9000", "bond": "0", "known": [], "configs": [config], "next": null, "actions": [], "posted": [] },
        "move": { "queue": { "recipient": hex(&[5; 32]), "amount": "9000" } }, "tx": { "step": { "salt": hex(&[1; 32]), "exits": [], "keys": [hex(&[2; 32])] } } } });
    let r = review(&g);
    let text = text_of(&r);
    assert!(text.contains("Queues a withdrawal: 0.000009 SOL") && text.contains("by slot 150") && text.contains("New recipient"), "{r}");
    assert!(sign(&g, &r["shown"]).is_ok());
    // An exit beside a move that pays nothing, more than is free, and a move of the council's.
    let mut other = g.clone();
    other["gate"]["tx"]["step"]["exits"] = json!([{ "to": hex(&[5; 32]), "lamports": "1" }]);
    assert!(review(&other)["refused"].as_str().unwrap().contains("does not pay what the move pays"));
    g["gate"]["move"]["queue"]["amount"] = json!("9001");
    assert!(review(&g)["refused"].as_str().unwrap().contains("more than is free"));
    g["gate"]["move"] = json!({ "cancel": { "id": "1" } });
    assert!(review(&g)["refused"].as_str().unwrap().contains("not among the devices"));
}

/// An account of this device and another, one guardian that made a schedule and one that did not, and one poster.
fn guarded(me: &Value, action: Value) -> Value {
    let devices = json!({ "keys": [me["pqDevice"], hex(&[3; 50])], "need": 2, "freeze": 1 });
    json!({ "guarded": { "ledger": "step", "key": hex(&[&[2; 32][..], &[0; 18]].concat()), "nonce": "1", "slot": "100", "policy": policy(me),
        "before": { "devices": devices, "keysetEpoch": "1", "freezeEpoch": "2", "frozen": false, "slots": [{ "count": "2", "request": { "lane": "1", "devices": devices, "postedAt": "50" } }] },
        "move": action, "deltas": [], "tx": { "step": { "salt": hex(&[1; 32]), "exits": [], "keys": [hex(&[2; 32])] } } } })
}

fn guardian_line(name: &str) -> String {
    include_str!("../../fixtures/guardian.txt").lines().find_map(|l| l.strip_prefix(name)).unwrap().trim().to_string()
}

fn policy(me: &Value) -> Value {
    json!({ "guardians": [{ "member": 9, "chainId": "77", "epoch": "3", "count": 5, "root": guardian_line("root") }], "posters": [me["pqDevice"]],
        "recovery": { "threshold": { "need": 2, "of": [{ "guardian": 0 }, { "after": "100" }] } }, "delay": "20" })
}

#[test]
fn moves_of_a_guarded_wallet_run_before_they_are_signed() {
    let me = me();
    let r = review(&guarded(&me, json!("freeze")));
    let text = text_of(&r);
    assert!(text.contains("The freeze epoch becomes 3") && text.contains("Needs: 1 of 2 devices") && text.contains("Recovered by: 2 of (guardian 1, 100 slots)"), "{r}");
    assert!(sign(&guarded(&me, json!("freeze")), &r["shown"]).is_ok());
    let spend = |frozen: bool| {
        let mut g = guarded(&me, json!("spend"));
        g["guarded"]["deltas"] = json!([{ "asset": "0", "delta": "-5" }]);
        g["guarded"]["tx"]["step"]["exits"] = json!([{ "to": hex(&[5; 32]), "lamports": "5" }]);
        g["guarded"]["before"]["frozen"] = json!(frozen);
        review(&g)
    };
    assert!(text_of(&spend(false)).contains("Leaves to L1: 0.000000005 SOL"));
    assert!(spend(true)["refused"].as_str().unwrap().contains("the wallet is frozen"));
    let others = json!({ "keys": [hex(&[4; 50])], "need": 1, "freeze": 1 });
    assert!(text_of(&review(&guarded(&me, json!({ "rotate": { "devices": others } })))).contains("You lose the account"));
    assert!(text_of(&review(&guarded(&me, json!("cancel")))).contains("the request at lane 1"));
    assert!(text_of(&review(&guarded(&me, json!({ "post": { "poster": 0, "devices": others } })))).contains("recovery at lane 2"));
    let mut sly = guarded(&me, json!("freeze"));
    sly["guarded"]["deltas"] = json!([{ "asset": "0", "delta": "-5" }]);
    assert!(review(&sly)["refused"].is_string());
}

/// What leaves a vault that has ended: the digests are the L1 program's, and a treasury's update is of its counts.
#[test]
fn escapes_are_signed_as_l1_reads_them() {
    use dsig_solana_wire::wind_out::{consent, release};
    use solana2_wallet::engine::step::wide;
    me();
    let digest = |s: &Value| s["signedDigest"].as_str().unwrap().to_string();
    let (key, to) = ([2; 32], [5; 32]);
    let of = |x: [u8; 32]| short(&{ let mut d = [0; 50]; d[..32].copy_from_slice(&x); d });
    let whole = json!({ "escape": { "key": hex(&key), "to": hex(&to) } });
    let r = review(&whole);
    assert_eq!(digest(&sign(&whole, &r["shown"]).unwrap()), hex(&wide(&consent(&[8; 32], &of(key), &to))));
    let update = |from: u64, after: u64| json!({ "release": { "key": hex(&key), "to": hex(&to), "from": from.to_string(), "after": after.to_string() } });
    let u = update(10, 5010);
    let r = review(&u);
    assert!(text_of(&r).contains("0.000005 SOL"), "{}", text_of(&r));
    assert_eq!(digest(&sign(&u, &r["shown"]).unwrap()), hex(&wide(&release(&[8; 32], &of(key), &to, 10, 5010))));
    assert_ne!(review(&update(11, 5011))["shown"], r["shown"]);
    for (from, after) in [(10, 10), (10, 9)] {
        assert!(review(&update(from, after))["refused"].is_string());
    }
}

#[test]
fn a_locked_wallet_signs_nothing() {
    let g = leg(&me());
    let shown = review(&g)["shown"].clone();
    lock();
    assert_eq!(sign(&g, &shown).unwrap_err(), "The wallet is locked.");
}

// --- The light client ---

fn committee(first: u8) -> Vec<SigningKey> {
    (0..4).map(|i| SigningKey::from_bytes(&[first + i; 32])).collect()
}

fn roster(keys: &[SigningKey], epoch: u64, prev_entry: [u8; 32], prev_closing_batch: [u8; 32]) -> Handoff {
    let members: Vec<u8> = keys.iter().flat_map(|k| k.verifying_key().to_bytes()).collect();
    Handoff { instance: [8; 32], epoch, prev_entry, prev_closing_batch, members_root: members_root(&H, &members), committee_size: 4, fault_bound: 1, quorum: two_thirds_rule(4, 1) }
}

fn certificate(keys: &[SigningKey], m: &[u8], who: &[usize]) -> Certificate {
    Certificate { members: keys.iter().map(|k| k.verifying_key().to_bytes()).collect(), stakes: vec![], signatures: who.iter().map(|&i| (i as u32, keys[i].sign(m).to_bytes())).collect() }
}

/// `p` with its header's sample and certificate made again by `keys`.
fn resampled(p: &Package, keys: &[SigningKey]) -> Package {
    let words: Vec<GF2_64> = (0..1u64 << p.word_vars).map(|i| GF2_64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15))).collect();
    let (_, state) = commit_zoda(&p.plan, &words).unwrap();
    let mut t = BinTranscript::new(b"solana-squared/availability/v1");
    t.absorb_header(b"header", &p.header.to_bytes());
    t.absorb_header(b"published", &p.published);
    let col: Vec<_> = (0..p.plan.col_vars).map(|_| t.challenge_ext()).collect();
    let row: Vec<_> = (0..p.plan.row_vars).map(|_| t.challenge_ext()).collect();
    let (sample, _) = open_zoda_mle(&state, &row, &col, &mut t).unwrap();
    Package { cert: certificate(keys, &cert_message(&p.header.digest(&H)), &[1, 2, 3]), sample, ..p.clone() }
}

/// A header of `2^word_vars` words of data, two hand-offs from the anchor, as a sequencer shows it.
fn package(word_vars: u8) -> (Handoff, Package) {
    let sets = [committee(10), committee(20), committee(30)];
    let anchor = roster(&sets[0], 0, [0; 32], [0; 32]);
    let (mut at, mut walk) = (anchor, Vec::new());
    for i in 1..3 {
        let next = roster(&sets[i], i as u64, at.digest(&H), [i as u8; 32]);
        walk.push(Step { next, closing: [i as u8; 32], cert: certificate(&sets[i - 1], &next.to_bytes(), &[0, 1, 3]) });
        at = next;
    }
    let plan = TensorZodaPlan::for_word_table(word_vars as usize, 2, ZodaSecurityTarget::Das128).unwrap();
    let words: Vec<GF2_64> = (0..1u64 << word_vars).map(|i| GF2_64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15))).collect();
    let (com, state) = commit_zoda(&plan, &words).unwrap();
    let header = Header { instance: [8; 32], epoch: 2, seq: 41, prev_state: [1; 50], post_state: [2; 50], zoda: com.to_bytes(), inbox: 3, inbox_chain: [4; 32], exits_root: [5; 32], exits_total: 6, tip: dsig_solana_wire::samasika::Tip::GENESIS, trail: [7; 32] };
    let published = digest50(b"solana-squared.published/v1", &[b"the batch"]);
    let mut t = BinTranscript::new(b"solana-squared/availability/v1");
    t.absorb_header(b"header", &header.to_bytes());
    t.absorb_header(b"published", &published);
    let col: Vec<_> = (0..plan.col_vars).map(|_| t.challenge_ext()).collect();
    let row: Vec<_> = (0..plan.row_vars).map(|_| t.challenge_ext()).collect();
    let (sample, _) = open_zoda_mle(&state, &row, &col, &mut t).unwrap();
    let cert = certificate(&sets[2], &cert_message(&header.digest(&H)), &[1, 2, 3]);
    (anchor, Package { walk, header, cert, word_vars, published, plan, sample })
}

/// A batch's bytes are taken when the header commits to every one of them.
#[test]
fn a_batch_is_the_bytes_that_its_header_commits_to() {
    let data: Vec<u8> = (0..4_099u32).map(|i| (i * 7 + i / 256) as u8).collect();
    let show = |committed: &[u8], shown: &[u8], published: &[u8]| {
        let mut words = vec![GF2_64(committed.len() as u64)];
        words.extend(committed.chunks(8).map(|c| GF2_64(c.iter().rev().fold(0, |w, b| w << 8 | u64::from(*b)))));
        words.resize(1 << 10, GF2_64(0));
        let (anchor, mut p) = package(10);
        let (com, state) = commit_zoda(&p.plan, &words).unwrap();
        (p.header.zoda, p.published) = (com.to_bytes(), digest50(b"solana-squared.published/v1", &[published]));
        let mut t = BinTranscript::new(b"solana-squared/availability/v1");
        t.absorb_header(b"header", &p.header.to_bytes());
        t.absorb_header(b"published", &p.published);
        let col: Vec<_> = (0..p.plan.col_vars).map(|_| t.challenge_ext()).collect();
        let row: Vec<_> = (0..p.plan.row_vars).map(|_| t.challenge_ext()).collect();
        p.sample = open_zoda_mle(&state, &row, &col, &mut t).unwrap().0;
        p.cert = certificate(&committee(30), &cert_message(&p.header.digest(&H)), &[1, 2, 3]);
        let light = p.to_bytes();
        call(json!({ "verifyBatch": { "anchor": hex(&anchor.to_bytes()), "light": light.len() } }).to_string().as_bytes(), &[&light[..], shown].concat())
    };
    show(&data, &data, &data).unwrap();
    // A node that shows other bytes, with the digest of either.
    for at in [0, 2_000, 4_098] {
        let mut other = data.clone();
        other[at] ^= 1;
        for published in [&data, &other] {
            assert!(show(&data, &other, published).unwrap_err().contains("not what the header commits to"));
        }
    }
    assert!(show(&data, &data[..4_098], &data[..4_098]).is_err());
}

// A state of one record, with one tree of empty siblings.
fn opened_account(rec: [dsig_solana_wire::ledger_run::Dg; 6]) -> (Handoff, Package, Vec<u8>) {
    use dsig_solana_wire::ledger_run::{Dg, ZERO, bytes, chain_from};
    use dsig_solana_wire::places::{EMPTY, digit, lone, place};
    use solana2_wallet::engine::step::wide;
    let v = lone(digit(&place(&rec[0]), 0), chain_from(ZERO, &rec));
    let a = chain_from(ZERO, &[v, ZERO, [0, 3, 0, 0]]);
    let state = wide(&chain_from(ZERO, &[a, ZERO, [8, 6, 0, 0]]));
    let of = |l: &[Dg]| l.iter().flat_map(bytes).collect::<Vec<u8>>();
    let words = [of(&[ZERO, ZERO, [8, 0, 6, 0]]), of(&rec), 1u64.to_le_bytes().to_vec(), of(&EMPTY)].concat();
    let (anchor, mut p) = package(8);
    p.header.post_state = state;
    (anchor, p, [&[2][..], &words].concat())
}

/// An account opens under the header that the committee signed, at its own address and with its own bytes.
#[test]
fn an_account_is_taken_under_a_certified_header() {
    use dsig_solana_wire::crossing::marked;
    use dsig_solana_wire::ledger_run::{Dg, ZERO};
    let me = me();
    let mine: Vec<u8> = un(&me["publicKey"]);
    let signer = un(&ask(json!({ "signerKey": {} })).unwrap());
    let key = |a: &[u8]| -> Dg { short(&[a, &[0; 18]].concat()) };
    let (owner, data) = ([0xc0; 32], vec![1, 2, 3]);
    let under = |vk: Dg| [key(&mine), vk, [5, 9, 0, 0], ZERO, [1, 0, 0, 0], [2, 1_000, 7, 50]];
    let sol = [key(&[0xc1; 32]), marked(4, &owner, &data), [1, 5_000, 0, 0], ZERO, ZERO, ZERO];
    let shown = opened_account;
    let one_time = one_time();
    let ask_ = |(anchor, p, opening): &(Handoff, Package, Vec<u8>), address: &[u8], held: Value| {
        let sets = committee(30);
        // The sample is bound to the header: it is made again for the state.
        let p = resampled(p, &sets);
        call(json!({ "verifyAccount": { "anchor": hex(&anchor.to_bytes()), "account": { "address": hex(address), "opening": hex(opening), "held": held }, "oneTime": one_time } }).to_string().as_bytes(), &p.to_bytes())
            .map(|v| serde_json::from_str::<Value>(&v.to_string()).unwrap())
    };
    let good = shown(under(short(&signer)));
    let a = ask_(&good, &mine, Value::Null).unwrap();
    assert_eq!((&a["lamports"], &a["tokens"], &a["nonce"], &a["mine"]), (&json!("1000"), &json!("50"), &json!("9"), &json!(true)));
    assert_eq!(ask_(&shown(under([3; 4])), &mine, Value::Null).unwrap()["mine"], false, "whoever was first there has another key");
    assert_eq!(ask_(&shown(under(short(&un(&one_time)))), &mine, Value::Null).unwrap()["mine"], true, "the wallet's one-time keys are its own too");
    assert!(ask_(&good, &[9; 32], Value::Null).unwrap_err().contains("another account"));
    let mut richer = good.clone();
    richer.2[1 + 96 + 5 * 32 + 9] ^= 1;
    assert!(ask_(&richer, &mine, Value::Null).unwrap_err().contains("does not open"));
    let purse = shown([key(&mine), dsig_solana_wire::ledger_run::EMPTY_DATA, [1, 700, 0, 0], ZERO, ZERO, ZERO]);
    let a = ask_(&purse, &mine, Value::Null).unwrap();
    assert_eq!((&a["lamports"], &a["plain"], &a["mine"]), (&json!("700"), &json!(true), &json!(false)));
    let held = |b: &[u8], n: &str| json!({ "owner": hex(&owner), "data": hex(b), "number": n });
    let s = shown(sol);
    assert_eq!(ask_(&s, &[0xc1; 32], held(&data, "4")).unwrap()["held"]["data"], "010203");
    let born = held(&data, &u64::MAX.to_string());
    for bad in [held(&[1, 2, 4], "4"), held(&data, "5"), born.clone(), Value::Null] {
        assert!(ask_(&s, &[0xc1; 32], bad).is_err());
    }
    let mut made = sol;
    made[1] = short(&solana2_wallet::engine::account_digest(&owner, &data));
    let made = shown(made);
    let mut archived = born.clone();
    archived["number"] = Value::Null;
    let verified = ask_(&made, &[0xc1; 32], born).unwrap();
    assert_eq!(verified["held"], archived);
    assert_eq!(ask_(&made, &[0xc1; 32], archived).unwrap(), verified);
    for bad in [held(&data, "4"), held(&data, &(u64::MAX - 1).to_string()), held(&[1, 2, 4], &u64::MAX.to_string())] {
        assert!(ask_(&made, &[0xc1; 32], bad).is_err());
    }
}

/// What a batch pays is the header's, and a claim is read by the wallet as any page's transaction is.
#[test]
fn own_l1_transactions_are_read_like_anybodys() {
    use dsig_solana_wire::bridge_vault::{B_CLAIMED, B_DIGEST, B_EXITS, B_PAYER, B_SETTLER, BATCH_LEN, VAULT_SPACE, exit_leaf, exit_node};
    use dsig_solana_wire::ledger_run::Crossing;
    let me = me();
    let to = [0x42; 32];
    let exits = json!([{ "to": hex(&[7; 32]), "lamports": "5", "kind": "0", "data": hex(&[0; 32]) }, { "to": hex(&to), "lamports": "30000000", "kind": "0", "data": hex(&[0; 32]) }]);
    let root = |first: u64, exits: &[([u8; 32], u64)]| {
        let mut level = vec![[0u8; 32]; 256];
        for (i, (a, n)) in exits.iter().enumerate() {
            level[i] = exit_leaf(&H, &[8; 32], first, i as u32, &Crossing::value(short(&[&a[..], &[0; 18]].concat()), *n));
        }
        while level.len() > 1 {
            level = level.chunks(2).map(|c| exit_node(&H, &c[0], &c[1])).collect();
        }
        level[0]
    };
    let header = Header { exits_root: root(41, &[([7; 32], 5), (to, 30_000_000)]), ..package(8).1.header };
    let of = json!({ "header": hex(&header.to_bytes()), "exits": exits });
    let ask_ = |v: Value, blob: &[u8]| call(v.to_string().as_bytes(), blob).map(|v| serde_json::from_str::<Value>(&v.to_string()).unwrap());
    let paying = |of: &Value| ask_(json!({ "exits": { "pins": pins(), "of": of, "to": hex(&to) } }), &[]);
    assert_eq!(paying(&of).unwrap(), json!([1]));
    let mut more = of.clone();
    more["exits"][1]["lamports"] = json!("30000001");
    assert!(paying(&more).unwrap_err().contains("not the ones"));

    // The record of a settlement: the digest of the last header, and the root over what all its batches pay.
    let record_of = |last: &Header, root: &[u8; 32]| {
        let mut record = vec![0u8; BATCH_LEN];
        record[B_DIGEST..B_EXITS].copy_from_slice(&last.digest(&H));
        record[B_EXITS..B_SETTLER].copy_from_slice(root);
        record[B_PAYER..B_PAYER + 32].fill(0x55);
        record
    };
    let mut record = record_of(&header, &header.exits_root);
    let claim = |of: &[&Value], seq: u64, record: &[u8]| ask_(json!({ "claim": { "pins": pins(), "claim": { "of": { "of": of }, "seq": seq.to_string(), "index": 1, "blockhash": hex(&[9; 32]) } } }), record);
    let claimed = |of: &[&Value], seq: u64, record: &[u8]| ask_(json!({ "claimed": { "pins": pins(), "of": { "of": of }, "seq": seq.to_string(), "index": 1 } }), record);
    let tx = claim(&[&of], 41, &record).unwrap();
    let r = review(&json!({ "transaction": { "transaction": tx } }));
    assert!(text_of(&r).contains("Claim an exit: 0.03 SOL to") && text_of(&r).contains("exit 1 of batch 41"), "{r}");
    assert_eq!(claimed(&[&of], 41, &record).unwrap(), json!(false));
    record[B_CLAIMED] = 2;
    assert_eq!(claimed(&[&of], 41, &record).unwrap(), json!(true));
    assert!(claim(&[&of], 41, &record).unwrap_err().contains("claimed already"));

    // Two batches that settled at once. What the second pays is numbered after what the first does, all of it from the first batch's number on.
    let next = Header { seq: 42, trail: header.leaves(&H), exits_root: root(42, &[(to, 1_000_000), (to, 2_000_000)]), ..header };
    let pays = |n: &str| json!({ "to": hex(&to), "lamports": n, "kind": "0", "data": hex(&[0; 32]) });
    let after = json!({ "header": hex(&next.to_bytes()), "exits": [pays("1000000"), pays("2000000")] });
    let all = root(41, &[([7; 32], 5), (to, 30_000_000), (to, 1_000_000), (to, 2_000_000)]);
    let mut record = record_of(&next, &all);
    let whole = |of: &[&Value], record: &[u8]| ask_(json!({ "whole": { "of": { "of": of } } }), record).unwrap();
    assert_eq!((whole(&[&of], &record), whole(&[&of, &after], &record)), (json!(false), json!(true)));
    let r = review(&json!({ "transaction": { "transaction": claim(&[&of, &after], 42, &record).unwrap() } }));
    assert!(text_of(&r).contains("0.002 SOL") && text_of(&r).contains("exit 3 of batch 41"), "{r}");
    assert!(claim(&[&of], 41, &record).unwrap_err().contains("not the batches"));
    assert!(claim(&[&after], 42, &record).unwrap_err().contains("not the ones that Solana has"));
    let other = Header { trail: [3; 32], ..next };
    let off = json!({ "header": hex(&other.to_bytes()), "exits": after["exits"] });
    assert!(claim(&[&of, &off], 42, &record_of(&other, &all)).unwrap_err().contains("not the batches"));
    record[B_CLAIMED] = 8;
    assert_eq!((claimed(&[&of, &after], 41, &record).unwrap(), claimed(&[&of, &after], 42, &record).unwrap()), (json!(false), json!(true)));

    let mut vault = vec![0u8; VAULT_SPACE];
    vault[..8].copy_from_slice(b"SSQVAULT");
    let deposit = json!({ "deposit": { "pins": pins(), "deposit": { "to": me["publicKey"], "lamports": "2000000000", "blockhash": hex(&[9; 32]) } } });
    let r = review(&json!({ "transaction": { "transaction": ask_(deposit.clone(), &vault).unwrap() } }));
    assert!(text_of(&r).contains("Deposit into SolanaSquared: 2 SOL"), "{r}");
    assert!(ask_(deposit, &vault[1..]).is_err());
}

#[test]
fn a_header_is_taken_with_its_committee_and_its_data() {
    let (anchor, p) = package(8);
    let (a, bytes) = (anchor.to_bytes(), p.to_bytes());
    let got = verify(&a, &bytes).unwrap();
    assert_eq!((got.seq.0, got.signers, got.handoffs), (41, 3, 2));
    assert!(got.soundness_bits >= 128);
    // `package.hex` is what the browser's test is given.
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixtures/light.json");
    let made = json!({ "anchor": hex(&a), "package": hex(&bytes) }).to_string() + "\n";
    if std::env::var_os("WRITE_FIXTURES").is_some() {
        std::fs::write(file, &made).unwrap();
    }
    assert!(std::fs::read_to_string(file).unwrap() == made, "fixtures/light.json: run with WRITE_FIXTURES=1");

    let err = |f: &dyn Fn(&mut Package)| {
        let mut q = p.clone();
        f(&mut q);
        verify(&a, &q.to_bytes()).unwrap_err()
    };
    assert!(err(&|q| q.header.post_state[0] ^= 1).contains("No quorum"));
    assert!(err(&|q| { q.cert.signatures.pop(); }).contains("No quorum"));
    assert!(err(&|q| q.cert.signatures[1] = q.cert.signatures[0]).contains("No quorum"));
    assert!(err(&|q| { q.walk.pop(); }).contains("instance or epoch"));
    assert!(err(&|q| { q.walk.remove(0); }).contains("hand-offs"));
    assert!(err(&|q| q.published[0] ^= 1).contains("does not open"));
    assert!(err(&|q| q.sample.x_rows[3][2].0 ^= 1).contains("does not open"));
    assert!(err(&|q| q.sample.y_cols[5][1].0 ^= 1).contains("does not open"));
    // Short, long, and a size that would ask for all of memory.
    for n in [0, 1, 300, bytes.len() - 1] {
        assert!(verify(&a, &bytes[..n]).is_err());
    }
    assert!(verify(&a, &[&bytes[..], &[0]].concat()).is_err());
    assert!(err(&|q| q.word_vars = 24).contains("Not a header"));
}

/// Where the pinned entry names stakes a header is certified by more than two thirds of them. Three of the four members are a quorum by their number, and with 15 of 100 none here.
#[test]
fn a_header_is_not_taken_from_many_members_with_little_stake() {
    let (mut anchor, mut p) = package(8);
    let (keys, stakes) = (committee(30), vec![85, 5, 5, 5]);
    p.walk.clear();
    let members: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    (anchor.epoch, anchor.members_root) = (2, solana2_wallet::engine::operator::roster_root(&members, &stakes));
    let by = |stakes: &[u64], who: &[usize]| {
        let cert = Certificate { stakes: stakes.to_vec(), ..certificate(&keys, &cert_message(&p.header.digest(&H)), who) };
        verify(&anchor.to_bytes(), &Package { cert, ..p.clone() }.to_bytes())
    };
    assert_eq!(by(&stakes, &[0]).unwrap().signers, 1);
    for (stakes, who) in [(&stakes[..], &[1, 2, 3][..]), (&stakes, &[1, 1, 1]), (&[], &[1, 2, 3]), (&[1; 4], &[1, 2, 3])] {
        assert!(by(stakes, who).unwrap_err().contains("No quorum"));
    }
}

/// A vault that a node shows has settled what the committee certified, all batches up to there, or it is not taken.
#[test]
fn a_vault_from_a_node_is_taken_with_the_header_of_its_last_batch() {
    use dsig_solana_wire::bridge_vault::{V_DEPOSITS, V_INBOX, V_INBOX_CHAIN, V_LAST_BATCH, V_SEQ, V_STATE, V_TAKEN, VAULT_SEED, VAULT_SPACE};
    let (anchor, p) = package(8);
    let (a, bytes) = (anchor.to_bytes(), p.to_bytes());
    let mut vault = vec![0; VAULT_SPACE];
    vault[..8].copy_from_slice(VAULT_SEED);
    vault[V_DEPOSITS..V_DEPOSITS + 8].copy_from_slice(&9u64.to_le_bytes());
    let none = settled(&a, &[], &vault).unwrap();
    assert_eq!((none.settled.0, none.deposits.0), (0, 9));
    vault[V_STATE..V_LAST_BATCH].copy_from_slice(&p.header.post_state);
    vault[V_LAST_BATCH..V_SEQ].copy_from_slice(&p.header.leaves(&H));
    vault[V_SEQ..V_SEQ + 8].copy_from_slice(&(p.header.seq + 1).to_le_bytes());
    vault[V_INBOX..V_INBOX_CHAIN].copy_from_slice(&p.header.inbox.to_le_bytes());
    vault[V_INBOX_CHAIN..V_TAKEN].copy_from_slice(&p.header.inbox_chain);
    assert_eq!(settled(&a, &bytes, &vault).unwrap().settled.0, p.header.seq + 1);
    // Another state, other batches before it, another number, other entries of the inbox taken in, no header, and one that no quorum signed.
    for at in [V_STATE, V_STATE + 49, V_LAST_BATCH, V_SEQ - 1, V_SEQ, V_INBOX, V_INBOX_CHAIN, V_TAKEN - 1] {
        let mut v = vault.clone();
        v[at] ^= 1;
        assert!(settled(&a, &bytes, &v).unwrap_err().contains("did not certify"), "{at}");
    }
    assert!(settled(&a, &[], &vault).is_err());
    let mut few = p.clone();
    few.cert.signatures.pop();
    assert!(settled(&a, &few.to_bytes(), &vault).unwrap_err().contains("No quorum"));
}

#[test]
fn payments_are_found_by_their_payee_alone() {
    me();
    let a = ask1("address", json!({ "nonce": "5" })).unwrap();
    let note = json!({ "asset": "0", "amount": "77" });
    let mut record = ask1("pay", json!({ "address": a["address"], "note": note, "random": hex(&[4; 32]) })).unwrap();
    record["leafIndex"] = json!("12");
    let scan = |r: &Value| ask1("scan", json!({ "records": [r], "scope": hex(&[6; 32]) })).unwrap().as_array().unwrap().clone();
    let found = scan(&record);
    assert_eq!((found[0]["amount"].as_str(), &found[0]["ownerRoot"]), (Some("77"), &a["ownerRoot"]));
    let mut other = record.clone();
    let body = other["body"].as_str().unwrap().to_string();
    other["body"] = json!(format!("{}{}", if body.starts_with('0') { '1' } else { '0' }, &body[1..]));
    assert!(scan(&other).is_empty());
    open(&mut [8; 32]);
    assert!(scan(&record).is_empty());
}

/// A shielded account with notes of this wallet, of 5, 3 and 2 SOL and 900 of asset 7, among others'.
fn shielded() -> Value {
    let to = ask1("address", json!({ "nonce": "1" })).unwrap()["address"].clone();
    let mut records = Vec::new();
    for (i, (asset, amount)) in [("0", "5000000000"), ("0", "3000000000"), ("7", "900"), ("0", "2000000000")].into_iter().enumerate() {
        records.push(ask1("pay", json!({ "address": to, "note": { "asset": asset, "amount": amount }, "random": hex(&[40 + i as u8; 32]) })).unwrap());
    }
    let mut leaves: Vec<Value> = (0..6).map(|i| json!(hex(&[i + 1; 32]))).collect();
    leaves.extend(records.iter().map(|r| r["commitment"].clone()));
    json!({ "account": hex(&[0xc5; 32]), "asset": "7", "pool": hex(&[&[0xb0; 32][..], &[0; 18]].concat()), "slack": ["4096", "4096"], "floor": "1000", "epochSlots": "16",
        "exit": { "verifier": hex(&[0xe5; 32]), "key": hex(&[0xe6; 32]), "tier": "1", "legs": false }, "profile": "everyday80", "leaves": leaves, "spent": [], "records": records, "recordsWhole": true })
}

#[test]
fn record_cursor_checks_the_entire_overlap_and_can_rebase() {
    me();
    let mut all = shielded();
    all["spent"] = json!([hex(&[1; 32]), hex(&[2; 32])]);
    let sync = |of: &Value, from: [usize; 3], prefix: &Value| {
        ask1("syncRecords", json!({ "of": of, "pins": pins(), "from": from, "prefix": prefix })).unwrap()
    };
    let mut first = all.clone();
    for name in ["records", "leaves", "spent"] {
        first[name].as_array_mut().unwrap().pop();
    }
    let base = sync(&first, [0; 3], &Value::Null);
    assert_eq!(base[1][0].as_array().unwrap().len(), 3);
    let mut tail = all.clone();
    tail["records"].as_array_mut().unwrap().drain(..1);
    tail["leaves"].as_array_mut().unwrap().drain(..6);
    let resume = |of: &Value| sync(of, [6, 0, 1], &base[0]);
    for name in ["leafIndex", "body", "commitment", "ciphertext", "sealed"] {
        let mut wrong = tail.clone();
        wrong["records"][0][name] = match name {
            "leafIndex" => json!("99"), "body" => json!(hex(&[0; 40])),
            "commitment" => json!(hex(&[0; 32])), _ => json!("ab"),
        };
        assert!(resume(&wrong).is_null(), "{name} in a non-final overlap row");
    }
    for name in ["spent", "leaves"] {
        let mut wrong = tail.clone();
        wrong[name][0] = json!(hex(&[0; 32]));
        assert!(resume(&wrong).is_null());
    }
    assert!(sync(&tail, [6, 0, 4], &base[0]).is_null());
    assert!(sync(&tail, [6, 0, 1], &json!(hex(&[0; 32]))).is_null());
    let next = resume(&tail);
    assert_ne!(next[0], base[0]);
    assert!(resume(&tail).is_null(), "stale cursor");
    assert_eq!(next[1][0].as_array().unwrap().len(), 4);
    me();
    assert!(resume(&tail).is_null(), "reopened");
    assert_eq!(next, sync(&all, [0; 3], &Value::Null), "batching cannot affect the digest");
    assert_eq!(next[1], ask1("holdingsWithScope", json!({"of": all, "pins": pins()})).unwrap());
    all["records"][0]["body"] = json!(hex(&[0; 40]));
    let changed = sync(&all, [0; 3], &Value::Null);
    assert_ne!(changed[0], next[0]);
    assert_eq!(changed[1][0].as_array().unwrap().len(), 3);
}

fn old_swap(of: &Value) -> Value {
    json!({ "shieldedSwap": { "of": of, "sell": false, "amount": "2500000000", "least": "400", "until": "99" } })
}

#[test]
fn a_shielded_swap_is_shown_and_then_left_for_the_prover() {
    use dreggference_wire::pool_spend::quad_path_root;
    me();
    let of = shielded();
    let held = ask1("holdings", json!({ "of": of, "pins": pins() })).unwrap();
    assert_eq!(held.as_array().unwrap().iter().map(|h| (h["leafIndex"].as_str().unwrap(), h["asset"].as_str().unwrap())).collect::<Vec<_>>(), [("6", "0"), ("7", "0"), ("8", "7"), ("9", "0")]);
    let request = old_swap(&of);
    let r = review(&request);
    assert_eq!(r["refused"], Value::Null, "{r}");
    let text = text_of(&r);
    for says in ["Gives: 2.5 SOL", "For at least: 400 base units of asset 7", "a new address of this wallet", "a note of 3 SOL; 0.5 SOL comes back", "slot 99", "Everyday80"] {
        assert!(text.contains(says), "{says}: {text}");
    }
    assert!(take_job().is_none(), "a reading leaves nothing to prove");
    assert!(sign(&request, &json!(hex(&[1; 50]))).unwrap_err().contains("not the one that was shown") && take_job().is_none());

    let s = sign(&request, &r["shown"]).unwrap();
    let bytes = take_job().expect("a job");
    assert!(take_job().is_none(), "it is given once");
    let job = Job::from_bytes(&bytes).unwrap();
    let x = &job.spending;
    // What the prover gets is what was read, by the receiver's own names.
    let at = scope(&short(&[10; 32]), &short(&[0xc5; 32]));
    let key = solana2_wallet::engine::shielded_note::ShieldedKey { asset: 7, pool: solana2_wallet::engine::solana_key(&[0xb0; 32]), slack: [4096; 2], floor: 1000, epoch_slots: 16,
        out: Some(solana2_wallet::engine::shielded_note::WayOut::by([0xe5; 32], 1)) };
    assert_eq!((x.scope, x.binding, x.out, x.at, job.circuit), (at, swap_binding(&at, &key.digest_of(CIRCUITS.each_ref()), 99), 0, 7, CIRCUITS[0]));
    assert_eq!((x.owned.note.amount, x.owned.note.asset_id), (3_000_000_000, note_asset(0)));
    assert_eq!(quad_path_root(&x.owned.note.commitment(), &x.path), x.root);
    let un = |v: &Value| (0..v.as_str().unwrap().len() / 2).map(|i| u8::from_str_radix(&v.as_str().unwrap()[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<u8>>();
    let o = &s["offer"];
    let offer = Offer {
        sell: false, amount: 2_500_000_000, least: 400, owner: un(&o["owner"]).try_into().unwrap(), salt_in: un(&o["saltIn"]).try_into().unwrap(), salt_out: un(&o["saltOut"]).try_into().unwrap(),
    };
    assert_eq!(x.made[0], offer.note(7));
    assert_eq!((x.made[1].amount, x.made[2].amount), (500_000_000, 0));
    // No spend key, salt or amount of the note that is spent goes to the page.
    let told = s.to_string();
    for secret in [&x.owned.key[..], &x.owned.guard, &x.owned.note.salt, &x.owned.note.owner_root, &x.owned.note.commitment()] {
        assert!(!told.contains(&hex(secret)));
    }

    // When a batch takes 2 SOL of it for 450, the wallet finds the payout, what came back, and the change by scanning, and the note that was spent is
    // spent. Nobody else reads the amounts.
    assert_eq!(offer.salt_in, back_salt(&offer.salt_out));
    let mut after = of.clone();
    let (paid, back) = (offer.payout(7, 450).commitment(), offer.back(7, 500_000_000).commitment());
    let mut payout = s["payout"].clone();
    payout["commitment"] = json!(hex(&paid));
    payout["sealed"] = json!(hex(&seal_paid(&offer.salt_out, told_paid(450, 500_000_000))));
    let leaves = vec![json!(hex(&paid)), json!(hex(&back)), s["change"]["commitment"].clone()];
    for (list, more) in [("leaves", leaves), ("records", vec![payout, s["change"].clone()]), ("spent", vec![s["nullifier"].clone()])] {
        after[list].as_array_mut().unwrap().extend(more);
    }
    let held = ask1("holdings", json!({ "of": after, "pins": pins() })).unwrap();
    let held: Vec<_> = held.as_array().unwrap().iter().map(|h| (h["amount"].as_str().unwrap(), h["spent"].as_bool().unwrap())).collect();
    assert_eq!(
        held,
        [("5000000000", false), ("3000000000", true), ("900", false), ("2000000000", false), ("450", false), ("500000000", false), ("500000000", false)]
    );
    // The next one takes another note.
    assert!(text_of(&review(&old_swap(&after))).contains("a note of 5 SOL"));
}

fn swap(of: &Value) -> Value {
    json!({ "submitFlowOrder": { "of": of, "sell": false, "amount": "2500000000", "least": "400", "until": "99" } })
}

// A signed test opening for an isolated pending row. Use the exact
// nullifier pair and change from the wallet spend. This fixture does
// not claim that the clearing program admitted that order.
fn waiting_for_owner(mut of: Value, spend: &solana2_prover::shielded_spend::Spend, clear: FlowClear, legs: bool) -> (Value, Value) {
    use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
    use dsig_solana_wire::ledger_run::ZERO;
    use solana2_wallet::engine::{global_nullifiers::GlobalArchive, shielded_note::{ShieldedKey, WayOut, pending_growing, pending_leaf}};
    let key = ShieldedKey {
        asset: 7, pool: solana2_wallet::engine::solana_key(&[0xb0; 32]), slack: [4096; 2], floor: 1000, epoch_slots: 16,
        out: legs.then(|| WayOut::by([0xe5; 32], 1).for_legs()),
    };
    of["leaves"].as_array_mut().unwrap().push(json!(hex(&spend.made[1])));
    of["spent"] = json!(spend.nullifiers.map(|n| hex(&n)));
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    for cm in of["leaves"].as_array().unwrap() {
        tree.insert(un(cm).try_into().unwrap()).unwrap();
    }
    let (next, _) = tree.insert([1; 32]).unwrap();
    let mut left = Vec::new();
    for step in tree.opening(next).unwrap().0 {
        left.extend_from_slice(step.siblings[..step.position as usize].as_flattened());
    }
    let base = digest50(b"solana-squared.shielded-notes/v1", &[&next.to_le_bytes(), &left]);
    let growing = pending_growing(&base, &[pending_leaf(&spend.made[0], &clear.to_bytes())]);
    let mut spent = GlobalArchive::new();
    for nf in &spend.nullifiers { spent.insert(nf).unwrap(); }
    let root = short(&digest50(b"solana-squared.shielded/v3", &[&growing, &[], &spent.commitment()]));
    let notes = [&growing[..], &[0u8; 2], &(spent.depth() as u64).to_le_bytes(), &spent.root(), &spent.next().to_le_bytes()].concat();
    let (anchor, package, opening) = opened_account([short(&[0xc5; 32]), short(&key.digest()), [5, 9, 0, 0], ZERO, root, ZERO]);
    let mut net = pins();
    net["anchor"] = json!(hex(&anchor.to_bytes()));
    let request = json!({ "settleFlowOrder": {
        "of": of, "nullifier": hex(&spend.nullifiers[0]),
        "pending": { "account": { "address": of["account"], "opening": hex(&opening), "held": null },
            "package": hex(&resampled(&package, &committee(30)).to_bytes()), "notes": hex(&notes), "base": hex(&base),
            "entries": [{ "escrowCm": hex(&spend.made[0]), "tick": clear.tick, "size": clear.size.to_string(),
                "price": clear.price.to_string(), "kBuy": clear.k_buy.to_string(), "kSell": clear.k_sell.to_string() }] },
        "sell": false, "amount": "2500000000", "least": "400", "until": "99",
        "tick": clear.tick.to_string(), "price": clear.price.to_string(), "size": clear.size.to_string(),
        "kBuy": clear.k_buy.to_string(), "kSell": clear.k_sell.to_string(),
    } });
    (net, request)
}

/// The browser worker receives one sealed Flow job. Both the disclosure
/// decision and the receiver of the spend are fixed at approval.
#[test]
fn owner_order_proves_recursive_spend_and_admission() {
    use solana2_prover::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS, FlowAdmissionProof, verify_flow_admission};
    use solana2_prover::shielded_spend::Spend;

    me();
    let of = shielded();
    let key = FlowEpochKey::from_bytes(&un(&flow_market()["epochKey"])).unwrap();
    for (amount, second) in [("2500000000", false), ("6000000000", true)] {
        let mut request = swap(&of);
        request["submitFlowOrder"]["amount"] = json!(amount);
        let ordinary = review(&request)["shown"].clone();
        request["submitFlowOrder"]["recursiveSpend"] = json!(true);
        let reading = review(&request);
        assert_eq!(reading["refused"], Value::Null);
        assert!(text_of(&reading).contains("Recursive Pool5 spend"));
        assert!(text_of(&reading).contains("wallet keeps the opening"));
        assert_ne!(reading["shown"], ordinary);
        assert!(sign(&request, &ordinary).is_err() && take_job().is_none());
        let approved = sign(&request, &reading["shown"]).unwrap();
        assert!(approved["keeperCap"].is_null());
        let frame = take_job().unwrap();
        assert!(frame.starts_with(b"SSQFLOW2"));
        let inner = spend_of(&frame);
        assert_eq!(&inner[..8], if second { b"SSQSPND2" } else { b"SSQSPND1" });
        assert_eq!(inner[8], 0x80);
        assert!(Job::from_bytes(inner).is_none());
        let mut malformed = frame.clone();
        malformed[frame.len() - inner.len() + 8] |= 0x40;
        assert!(solana2_prover::prove(&malformed).is_err());
        let parts = unframe(&solana2_prover::prove(&frame).unwrap());
        assert_eq!(parts.len(), 2);
        let spend = Spend::from_bytes(&parts[0]).unwrap();
        let admit = FlowAdmissionProof::from_bytes(&parts[1]).unwrap();
        let wire = un(&approved["flowCiphertext"]);
        let ct = FlowOrderCiphertext::from_bytes(&wire).unwrap();
        let at = scope(&short(&[10; 32]), &short(&[0xc5; 32]));
        let binding = flow_order_binding(&at, &ct.venue_id, 99, &wire);
        spend.check_machine(&at, (&[0; 32], 0), &binding).unwrap();
        assert!(spend.check(&at, 0, &binding, dsig_binfield::BinZkProfile::Everyday80).is_err());
        let changed = flow_order_binding_with(&at, &ct.venue_id, 99, &wire, FlowOrderCrowd::TradeNow);
        assert!(spend.check_machine(&at, (&[0; 32], 0), &changed).is_err());
        assert_eq!(spend.made[0], ct.escrow_note_cm);
        assert_eq!(spend.made[2], admit.fee_cm);
        let st = AdmitStatement { venue: ct.venue_id, money: note_asset(0), goods: note_asset(7),
            ladder: FlowLadder { base: 10_000, step: 1, size: 1 }, most: FLOW_ADMIT_MAX_LOTS };
        verify_flow_admission(&st, &spend.made[0], &key, &ct, &admit, dsig_binfield::BinZkProfile::Everyday80).unwrap();
        println!("owner order second={second}, recursive spend {} bytes, admission {} bytes", parts[0].len(), parts[1].len());
    }
    let mut wrong = swap(&of);
    wrong["submitFlowOrder"]["recursiveSpend"] = json!(true);
    wrong["submitFlowOrder"]["of"]["exit"] = Value::Null;
    assert!(review(&wrong)["refused"].as_str().unwrap().contains("deferred"));
}

#[test]
fn an_order_is_shown_and_then_left_for_the_prover() {
    use dreggference_wire::pool_spend::quad_path_root;
    use solana2_prover::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS, FlowAdmissionProof, verify_flow_admission};
    use solana2_prover::flow_settle::{SelfTerms, check_self_settle};
    use solana2_prover::shielded_note::flow_self_settle_binding;
    use solana2_prover::shielded_spend::Spend;
    me();
    let mut of = shielded();
    of["exit"] = Value::Null;
    of["proofMode"] = json!("committee_checked");
    let held = ask1("holdings", json!({ "of": of, "pins": pins() })).unwrap();
    assert_eq!(held.as_array().unwrap().iter().map(|h| (h["leafIndex"].as_str().unwrap(), h["asset"].as_str().unwrap())).collect::<Vec<_>>(), [("6", "0"), ("7", "0"), ("8", "7"), ("9", "0")]);
    let request = swap(&of);
    let mut unpinned = pins();
    unpinned["flow"] = Value::Null;
    assert!(ask1("review", json!({ "request": request, "pins": unpinned })).unwrap()["refused"].as_str().unwrap().contains("flow epoch key"));
    let with_scope = ask1("holdingsWithScope", json!({ "of": of, "pins": pins() })).unwrap();
    assert_eq!(with_scope[0], held);
    assert_eq!(with_scope[1], ask1("noteScope", json!({ "of": of, "pins": pins() })).unwrap());
    assert_ne!(review(&old_swap(&of))["shown"], review(&request)["shown"]);
    let mut weak = FlowEpochKey::from_bytes(&un(&flow_market()["epochKey"])).unwrap();
    weak.threshold_weight = 1;
    let mut weak_pins = pins();
    weak_pins["flow"]["epochKey"] = json!(hex(&weak.to_bytes()));
    assert!(ask1("review", json!({ "request": request, "pins": weak_pins })).unwrap()["refused"].as_str().unwrap().contains("half of it could open"));
    // Default mode is keeperless zero-disclosure: no plaintext terms disclosed to the sequencer.
    let r = review(&request);
    assert_eq!(r["refused"], Value::Null, "{r}");
    let text = text_of(&r);
    for says in ["Gives at most: 2.5 SOL", "For at least: 400 base units of asset 7", "a new address of this wallet", "a note of 3 SOL; 0.5 SOL comes back", "2 lots of 256 units, at tick 127", "slot 99", "Who learns the terms: Your wallet keeps the opening", "Everyday80"] {
        assert!(text.contains(says), "{says}: {text}");
    }
    assert!(take_job().is_none(), "a reading leaves nothing to prove");
    assert!(sign(&request, &json!(hex(&[1; 50]))).unwrap_err().contains("not the one that was shown") && take_job().is_none());

    let s = sign(&request, &r["shown"]).unwrap();
    assert_eq!(s["keeperCap"], Value::Null, "keeperless mode must not emit plaintext keeperCap");
    let bytes = take_job().expect("a job");
    assert!(take_job().is_none(), "it is given once");
    let job = Job::from_bytes(spend_of(&bytes)).unwrap();
    let x = &job.spending;
    // With a vault behind the pool as well, and also when a page asks for a keeper: what opens the order does not leave the wallet.
    for asks in [Value::Null, json!(false), json!(true)] {
        let mut vault_request = request.clone();
        vault_request["submitFlowOrder"]["of"] = shielded();
        vault_request["submitFlowOrder"]["useKeeper"] = asks;
        let v = review(&vault_request);
        assert!(v["refused"].is_null() && text_of(&v).contains("Who learns the terms: Your wallet keeps the opening"), "{v}");
        assert_eq!(sign(&vault_request, &v["shown"]).unwrap()["keeperCap"], Value::Null);
        assert!(take_job().is_some());
    }
    // A per-leg keeper flag never delegates a deferred payout. The user
    // must separately approve disclosure to the pinned receiving node.
    let mut delegated = request.clone();
    delegated["submitFlowOrder"]["collectForMe"] = json!(true);
    assert!(sign(&delegated, &r["shown"]).is_err() && take_job().is_none());
    let review_keeper = review(&delegated);
    assert!(text_of(&review_keeper).contains("https://node.example can read your side, size and limit"));
    let released = sign(&delegated, &review_keeper["shown"]).unwrap();
    let opening = KeeperFillCap::from_bytes(&un(&released["keeperCap"])).unwrap();
    assert!(take_job().expect("collection delegated").starts_with(b"SSQFLOW2"));
    assert!(opening == cap_of(&bytes));
    assert_eq!(released["flowCiphertext"], s["flowCiphertext"]);
    // Where Solana follows every leg, the user lets the sequencer read it, and is told so.
    let mut keeper_req = request.clone();
    keeper_req["submitFlowOrder"]["of"] = shielded();
    keeper_req["submitFlowOrder"]["of"]["exit"]["legs"] = json!(true);
    keeper_req["submitFlowOrder"]["of"]["exit"]["key"] = json!(hex(&solana2_prover::shielded_note::SPEND_KEY_SBF));
    assert!(review(&keeper_req)["refused"].as_str().unwrap().contains("requires a keeper"));
    keeper_req["submitFlowOrder"]["useKeeper"] = json!(true);
    assert!(sign(&keeper_req, &r["shown"]).is_err() && take_job().is_none());
    let kr = review(&keeper_req);
    assert!(text_of(&kr).contains("https://node.example"));
    let ks = sign(&keeper_req, &kr["shown"]).unwrap();
    assert!(take_job().expect("keeper job").starts_with(b"SSQFLOW2"));
    KeeperFillCap::from_bytes(&un(&ks["keeperCap"])).unwrap();
    let cap = cap_of(&bytes);
    // What the node reads of the answer, by its own readers: the ciphertext, and the binding to the spend.
    let wire = un(&s["flowCiphertext"]);
    let ct = FlowOrderCiphertext::from_bytes(&wire).unwrap();
    let at = scope(&short(&[10; 32]), &short(&[0xc5; 32]));
    assert_eq!((ct.to_bytes(), hex(&ct.venue_id), hex(&cap.venue_id)), (wire.clone(), s["venueId"].as_str().unwrap().into(), hex(&[0xb0; 32])));
    assert_eq!((x.scope, x.binding, x.out, x.at, job.circuit), (at, flow_order_binding(&at, &cap.venue_id, 99, &wire), 0, 7, CIRCUITS[0]));
    assert_eq!((x.owned.note.amount, x.owned.note.asset_id), (3_000_000_000, note_asset(0)));
    assert_eq!(quad_path_root(&x.owned.note.commitment(), &x.path), x.root);
    // The capability opens the escrow, which is the spend's first note, and pays for the order at every price up to its limit.
    let (money, goods) = (note_asset(0), note_asset(7));
    let ladder = FlowLadder { base: 10_000, step: 1, size: 1 };
    assert_eq!((cap.escrow(&money, &goods), x.made[0].commitment()), (x.made[0], ct.escrow_note_cm));
    assert_eq!((cap.spec.side, cap.spec.lot_qty, cap.spec.limit_tick, cap.amount), (FlowSide::Buy, 2, 127, 2_499_990_000));
    cap.funded(&ladder).unwrap();
    assert_eq!((x.made[1].amount, x.made[2].amount), (500_000_000, 10_000));
    assert_eq!(x.made[2], cap.fee_note(&x.made[0]).unwrap());
    // `flow.json` is the market that the browser's test pins.
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixtures/flow.json");
    let made = flow_market().to_string() + "\n";
    if std::env::var_os("WRITE_FIXTURES").is_some() {
        std::fs::write(file, &made).unwrap();
    }
    assert!(std::fs::read_to_string(file).unwrap() == made, "fixtures/flow.json: run with WRITE_FIXTURES=1");
    // The key it is encrypted under is the pinned one, and the prover returns framed `[spend, flowAdmit]`.
    let key = FlowEpochKey::from_bytes(&un(&flow_market()["epochKey"])).unwrap();
    let proved_parts = unframe(&solana2_prover::prove(&bytes).unwrap());
    assert_eq!(proved_parts.len(), 2);
    let proof = Spend::from_bytes(&proved_parts[0]).unwrap();
    let admit = FlowAdmissionProof::from_bytes(&proved_parts[1]).unwrap();
    assert_eq!((proof.made[0], hex(&proof.nullifiers[0])), (ct.escrow_note_cm, s["nullifier"].as_str().unwrap().into()));
    assert_eq!(admit.fee_cm, proof.made[2]);
    assert_eq!(s["clearingFee"], json!("10000"));
    assert_eq!(s["crowd"], Value::Null, "default private order omits crowd");
    assert!(text_of(&r).contains("3 non-public orders") && text_of(&r).contains("against the other traders in a batch"), "{r}");
    let admit_st = AdmitStatement { venue: cap.venue_id, money, goods, ladder, most: FLOW_ADMIT_MAX_LOTS };
    verify_flow_admission(&admit_st, &ct.escrow_note_cm, &key, &ct, &admit, job.profile).unwrap();
    // Explicit owner-chosen `tradeNow`: warns that others in the batch may work out the order, binds `FlowOrderCrowd::TradeNow` in the spend, and proves cleanly.
    let mut tn_req = request.clone();
    tn_req["submitFlowOrder"]["tradeNow"] = json!(true);
    assert!(sign(&tn_req, &r["shown"]).is_err() && take_job().is_none(), "private approval cannot authorize tradeNow");
    let tn_review = review(&tn_req);
    assert!(tn_review["refused"].is_null() && text_of(&tn_review).contains("may work out your order"), "{tn_review}");
    let tn_signed = sign(&tn_req, &tn_review["shown"]).unwrap();
    assert_eq!(tn_signed["crowd"], json!("trade_now"));
    let tn_job_bytes = take_job().expect("trade_now job");
    let tn_job = Job::from_bytes(spend_of(&tn_job_bytes)).unwrap();
    let tn_wire = un(&tn_signed["flowCiphertext"]);
    assert_eq!(tn_job.spending.binding, flow_order_binding_with(&at, &cap.venue_id, 99, &tn_wire, FlowOrderCrowd::TradeNow));
    assert_ne!(tn_job.spending.binding, flow_order_binding(&at, &cap.venue_id, 99, &tn_wire));
    let tn_proved = unframe(&solana2_prover::prove(&tn_job_bytes).unwrap());
    assert_eq!(tn_proved.len(), 2);
    let tn_spend = Spend::from_bytes(&tn_proved[0]).unwrap();
    tn_spend.check(&at, 0, &flow_order_binding_with(&at, &cap.venue_id, 99, &tn_wire, FlowOrderCrowd::TradeNow), tn_job.profile).unwrap();
    assert!(tn_spend.check(&at, 0, &flow_order_binding(&at, &cap.venue_id, 99, &tn_wire), tn_job.profile).is_err(), "trade_now spend cannot validate as private");
    // Of the note that is spent, no key, salt, owner or commitment is in the answer.
    let told = s.to_string();
    for secret in [&x.owned.key[..], &x.owned.guard, &x.owned.note.salt, &x.owned.note.owner_root, &x.owned.note.commitment()] {
        assert!(!told.contains(&hex(secret)));
    }

    // A batch clears at tick 5 and the owner self-settles via `settleFlowOrder` (zero order grains revealed).
    let clear = FlowClear::new(&ladder, 5, GRAINS, GRAINS).unwrap();
    let (net, settle_req) = waiting_for_owner(of.clone(), &proof, clear, false);
    assert_eq!(settle_req["settleFlowOrder"]["nullifier"], s["nullifier"]);
    let review = |r: &Value| ask1("review", json!({ "request": r, "pins": net })).unwrap();
    let sign = |r: &Value, shown: &Value| ask1("authorize", json!({ "request": r, "shown": shown, "pins": net, "random": hex(&[1; 32]) }));
    let mut bent = settle_req.clone();
    bent["settleFlowOrder"]["price"] = json!("1");
    assert!(review(&bent)["refused"].as_str().unwrap().contains("pinned ladder"));
    for (at, other) in [("kBuy", json!("255")), ("pending/base", json!(hex(&[0; 50]))),
        ("pending/entries/0/kBuy", json!("255")), ("pending/account/address", json!(hex(&[1; 32])))] {
        let mut bent = settle_req.clone();
        *bent.pointer_mut(&format!("/settleFlowOrder/{at}")).unwrap() = other;
        assert!(review(&bent)["refused"].is_string(), "{at}");
    }
    let sr = review(&settle_req);
    assert_eq!(sr["refused"], Value::Null, "{sr}");
    assert!(text_of(&sr).contains("Receives money"));
    // A saved order and the certified clearing suffice for the owner after
    // restart. Neither a stale review nor another wallet can take its place.
    lock();
    assert!(sign(&settle_req, &sr["shown"]).unwrap_err().contains("locked"));
    open(&mut [8; 32]);
    assert!(sign(&settle_req, &sr["shown"]).unwrap_err().contains("no matching pending payout"));
    assert!(take_job().is_none());
    lock();
    me();
    let reopened = review(&settle_req);
    assert_eq!(reopened, sr);
    let ss = sign(&settle_req, &reopened["shown"]).unwrap();
    let settle_job = take_job().expect("self-settle job");
    assert!(settle_job.starts_with(b"SSQSELF1"));
    assert!(take_job().is_none());
    let settle_parts = unframe(&solana2_prover::prove(&settle_job).unwrap());
    assert_eq!(settle_parts.len(), 6);
    let settle_proof = dsig_slab::slab_circuit::SlabCircuitProof::from_bytes(&settle_parts[5]).unwrap();
    let self_terms = SelfTerms { venue: cap.venue_id, money, goods, clear };
    let settled_cms: [[u8; 32]; 3] = [
        settle_parts[0].as_slice().try_into().unwrap(),
        settle_parts[1].as_slice().try_into().unwrap(),
        settle_parts[2].as_slice().try_into().unwrap(),
    ];
    check_self_settle(&self_terms, &settled_cms, &flow_self_settle_binding(&at), job.profile, &settle_proof).unwrap();

    // The self-settled notes match the keeper payout rule bit-for-bit, and scanning finds them plus change.
    let paid = cap.mint(&clear, &money, &goods).unwrap();
    let back = 2_499_990_000 - 2 * GRAINS * 10_005;
    assert_eq!((paid.goods.amount, paid.money.amount), (2 * GRAINS, back));
    assert_eq!(settled_cms, [ct.escrow_note_cm, paid.money.commitment(), paid.goods.commitment()]);
    assert_eq!(ss["escrowCm"], json!(hex(&ct.escrow_note_cm)));
    let mut after = of.clone();
    let mut push = |list: &str, v: Value| after[list].as_array_mut().unwrap().push(v);
    push("leaves", ss["moneyRecord"]["commitment"].clone());
    push("records", ss["moneyRecord"].clone());
    push("leaves", ss["goodsRecord"]["commitment"].clone());
    push("records", ss["goodsRecord"].clone());
    push("leaves", s["change"]["commitment"].clone());
    push("records", s["change"].clone());
    push("spent", s["nullifier"].clone());
    let held = ask1("holdings", json!({ "of": after, "pins": pins() })).unwrap();
    let held: Vec<_> = held.as_array().unwrap().iter().map(|h| (h["asset"].as_str().unwrap(), h["amount"].as_str().unwrap().parse::<u64>().unwrap(), h["spent"].as_bool().unwrap())).collect();
    assert_eq!(held, [("0", 5_000_000_000, false), ("0", 3_000_000_000, true), ("7", 900, false), ("0", 2_000_000_000, false), ("0", back, false), ("7", 2 * GRAINS, false), ("0", 500_000_000, false)]);
    // The next one takes another note.
    assert!(text_of(&review(&swap(&after))).contains("a note of 5 SOL"));
}

/// A vault that checks every leg needs a Solana spend and the ciphertext admission together.
#[test]
fn a_keeper_order_for_a_proof_settled_vault_uses_the_l1_spend_key() {
    use solana2_prover::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS, FlowAdmissionProof, verify_flow_admission};
    use solana2_prover::shielded_note::{SPEND_KEY_SBF, wide_circuit};
    use solana2_prover::shielded_spend::{Proven, Spend};
    me();
    let mut of = shielded();
    of["exit"]["legs"] = json!(true);
    of["exit"]["key"] = json!(hex(&SPEND_KEY_SBF));
    let mut r = swap(&of);
    assert!(review(&r)["refused"].as_str().unwrap().contains("keeper"));
    r["submitFlowOrder"]["useKeeper"] = json!(true);
    for (field, value) in [("tier", json!("2")), ("key", json!(hex(&[0; 32])))] {
        let mut bent = r.clone();
        bent["submitFlowOrder"]["of"]["exit"][field] = value;
        assert!(review(&bent)["refused"].as_str().unwrap().contains("key or proof tier"));
    }
    let approved = review(&r);
    assert_eq!(approved["refused"], Value::Null, "{approved}");
    let mut changed = r.clone();
    changed["submitFlowOrder"]["of"]["exit"]["legs"] = json!(false);
    assert!(sign(&changed, &approved["shown"]).is_err());
    let signed = sign(&r, &approved["shown"]).unwrap();
    let job = take_job().unwrap();
    let inner = Job::from_bytes(spend_of(&job)).unwrap();
    assert_eq!(inner.circuit, wide_circuit(&SPEND_KEY_SBF));
    let parts = unframe(&solana2_prover::prove(&job).unwrap());
    assert_eq!(parts.len(), 2);
    let spend = Spend::from_bytes(&parts[0]).unwrap();
    assert!(matches!(&spend.proof, Proven::OnL1(_)));
    let cap = KeeperFillCap::from_bytes(&un(&signed["keeperCap"])).unwrap();
    let wire = un(&signed["flowCiphertext"]);
    let ct = FlowOrderCiphertext::from_bytes(&wire).unwrap();
    assert_eq!(spend.made[0], ct.escrow_note_cm);
    let at = scope(&short(&[10; 32]), &short(&[0xc5; 32]));
    let binding = flow_order_binding(&at, &cap.venue_id, 99, &wire);
    spend.check_for(&at, 0, &binding, inner.profile, true).unwrap();
    assert!(spend.check_for(&at, 0, &binding, inner.profile, false).is_err());
    let statement = AdmitStatement { venue: cap.venue_id, money: note_asset(0), goods: note_asset(7),
        ladder: FlowLadder { base: 10_000, step: 1, size: 1 }, most: FLOW_ADMIT_MAX_LOTS };
    let key = FlowEpochKey::from_bytes(&un(&flow_market()["epochKey"])).unwrap();
    let admit = FlowAdmissionProof::from_bytes(&parts[1]).unwrap();
    verify_flow_admission(&statement, &ct.escrow_note_cm, &key, &ct, &admit, inner.profile).unwrap();

    let clear = FlowClear::new(&statement.ladder, 5, GRAINS, GRAINS).unwrap();
    let (net, request) = waiting_for_owner(of, &spend, clear, true);
    let reviewed = |pins: &Value, r: &Value| ask1("review", json!({ "request": r, "pins": pins })).unwrap();
    lock();
    me();
    let approved = reviewed(&net, &request);
    assert_eq!(approved["refused"], Value::Null, "{approved}");
    let authorize = |r: &Value| ask1("authorize", json!({
        "request": r, "shown": approved["shown"], "pins": net, "random": hex(&[0x73; 32])
    }));
    for field in ["vault", "instance"] {
        let mut wrong = net.clone();
        wrong[field] = json!(hex(&[0xfa; 32]));
        assert!(reviewed(&wrong, &request)["refused"].is_string(), "{field}");
    }
    for (field, replacement) in [
        ("of/exit/legs", json!(false)), ("of/exit/verifier", json!(hex(&[9; 32]))),
        ("of/spent", json!([])), ("of/spent/1", json!(hex(&[3; 32]))),
        ("of/leaves/10", json!(hex(&[7; 32]))), ("of/account", json!(hex(&[3; 32]))),
        ("nullifier", json!(hex(&[9; 32]))), ("pending/entries/0/kSell", json!("128")),
    ] {
        let mut bad = request.clone();
        *bad.pointer_mut(&format!("/settleFlowOrder/{field}")).unwrap() = replacement;
        assert!(authorize(&bad).is_err() && take_job().is_none(), "{field}");
    }
    open(&mut [8; 32]);
    assert!(authorize(&request).is_err() && take_job().is_none());
    lock();
    me();
    let settled = authorize(&request).unwrap();
    let job = take_job().unwrap();
    assert_eq!(&job[..8], b"SSQSELF1");
    assert_eq!(job[8], 0x80);
    assert_eq!(&job[41..73], &at);
    let parts = unframe(&solana2_prover::prove(&job).unwrap());
    assert_eq!(parts.len(), 6);
    let paid = cap.mint(&clear, &statement.money, &statement.goods).unwrap();
    let cms = [spend.made[0], paid.money.commitment(), paid.goods.commitment()];
    for i in 0..3 { assert_eq!(parts[i], cms[i]); }
    for (i, name) in ["moneyRecord", "goodsRecord"].iter().enumerate() {
        assert_eq!(un(&settled[*name]["commitment"]), parts[i + 1]);
        assert_eq!(un(&settled[*name]["sealed"]), parts[i + 3]);
        for field in ["ciphertext", "body"] { assert_eq!(settled[*name][field], signed["payout"][field]); }
    }
    let terms = solana2_prover::flow_settle::SelfTerms {
        venue: cap.venue_id, money: statement.money, goods: statement.goods, clear,
    };
    let proof = Proven::from_bytes(&parts[5]).unwrap();
    let bound = solana2_prover::shielded_note::flow_self_settle_binding(&at);
    terms.check_for(&cms, &bound, inner.profile, &proof, true).unwrap();
    assert!(terms.check_for(&cms, &bound, inner.profile, &proof, false).is_err());

}

/// Everybody sees which of a spend's notes have a record. One that takes a whole note has the same as any other, and the wallet does not count the note of nothing that it makes.
#[test]
fn a_spend_of_a_whole_note_looks_like_any_other() {
    me();
    let mut of = shielded();
    of["exit"] = Value::Null;
    let mut whole = swap(&of);
    whole["submitFlowOrder"]["amount"] = json!("3000000000");
    let [part, all] = [swap(&of), whole].map(|request| {
        let s = sign(&request, &review(&request)["shown"]).unwrap();
        (s, Job::from_bytes(spend_of(&take_job().expect("a job"))).unwrap().spending)
    });
    assert_eq!((part.1.made[1].amount, all.1.made[1].amount), (500_000_000, 0));
    let shape = |s: &Value| s["change"].as_object().unwrap().iter().map(|(k, v)| (k.clone(), v.as_str().map(str::len))).collect::<Vec<_>>();
    assert_eq!(shape(&part.0), shape(&all.0));
    let mut after = of.clone();
    after["leaves"].as_array_mut().unwrap().push(all.0["change"]["commitment"].clone());
    after["records"].as_array_mut().unwrap().push(all.0["change"].clone());
    let count = |of: &Value| ask1("holdings", json!({ "of": of, "pins": pins() })).unwrap().as_array().unwrap().len();
    assert_eq!(count(&after), count(&of));
}

/// An offer that waits is taken back by its note's nullifier, and the next offer takes another note.
#[test]
fn an_offer_is_taken_back_by_its_owner_alone() {
    me();
    let mut of = shielded();
    of["exit"] = Value::Null;
    let offered = sign(&swap(&of), &review(&swap(&of))["shown"]).unwrap();
    drop(take_job());
    let mut next = swap(&of);
    next["submitFlowOrder"]["avoid"] = json!([offered["nullifier"]]);
    assert!(text_of(&review(&next)).contains("a note of 5 SOL"));
    let renew = json!({ "shieldedRenew": { "of": of, "nullifier": offered["nullifier"] } });
    let r = review(&renew);
    assert_eq!(r["refused"], Value::Null, "{r}");
    assert!(text_of(&r).contains("Takes back: 3 SOL") && text_of(&r).contains("no batch can fill it"));
    let s = sign(&renew, &r["shown"]).unwrap();
    let job = Job::from_bytes(&take_job().expect("a job")).unwrap();
    let x = &job.spending;
    assert_eq!((x.binding, x.out, x.owned.note.amount), (renew_binding(&x.scope), 0, 3_000_000_000));
    assert_eq!(x.made.map(|n| n.amount), [3_000_000_000, 0, 0]);
    assert_eq!([&s["payout"], &s["change"]].map(|r| r["commitment"].clone()), [0, 1].map(|i| json!(hex(&x.made[i].commitment()))));
    // Once the note is spent there is nothing to take back, and nobody else has it.
    let mut spent = renew.clone();
    spent["shieldedRenew"]["of"]["spent"] = json!([offered["nullifier"]]);
    assert!(review(&spent)["refused"].as_str().unwrap().contains("filled, or taken back before"));
    open(&mut [8; 32]);
    assert!(review(&renew)["refused"].as_str().unwrap().contains("no unspent note"));
}

/// A payment to a name is a renewal whose first note is the payee's: they find it with the record alone, the payer has the rest back, and what everybody sees names neither.
#[test]
fn a_private_payment_is_the_payees_note_and_the_payers_change() {
    use dsig_realcrypto::mlkem_diversified::Wallet;
    me();
    let mut of = shielded();
    of["exit"] = Value::Null;
    let sk = [0x51; 32];
    let alice = Wallet::from_seed(&[0x52; 32], &dreggference_wire::pool5::pool5_pk_prf(&sk));
    let to = alice.address(&alice.index(&[1; 8]));
    let request = |lamports: &str| json!({ "shieldedPay": { "of": of, "to": hex(&to.0), "name": "alice", "lamports": lamports } });
    let pay = request("2500000000");
    let r = review(&pay);
    assert_eq!(r["refused"], Value::Null, "{r}");
    assert!(text_of(&r).contains("Pays: 2.5 SOL") && text_of(&r).contains("@alice") && text_of(&r).contains("a note of 3 SOL"), "{}", text_of(&r));
    let s = sign(&pay, &r["shown"]).unwrap();
    let job = Job::from_bytes(&take_job().expect("a job")).unwrap();
    let x = &job.spending;
    assert_eq!((x.binding, x.out), (renew_binding(&x.scope), 0), "everybody sees a renewal");
    assert_eq!(x.made.map(|n| n.amount), [2_500_000_000, 500_000_000, 0]);
    let record = |v: &Value| NoteRecord {
        cm: un(&v["commitment"]).try_into().unwrap(),
        kem: Box::new(un(&v["ciphertext"]).try_into().unwrap()),
        body: un(&v["body"]).try_into().unwrap(),
    };
    let paid = record(&s["payout"]).open(&alice, &sk).expect("hers");
    assert_eq!(paid.note, x.made[0]);
    assert!(record(&s["change"]).open(&alice, &sk).is_none(), "the change is the payer's");
    assert_eq!(s["change"]["commitment"], json!(hex(&x.made[1].commitment())));
    // Another amount is another note, and what was approved for one is good for no other.
    let more = request("2500000001");
    assert!(sign(&more, &r["shown"]).is_err());
    for (at, v, why) in [("lamports", json!("0"), "a payment of nothing"), ("to", json!("01"), "Not a payment address"), ("name", json!("Alice"), "a name has 3 to 63"), ("lamports", json!("90000000000"), "no unspent note")] {
        let mut bad = pay.clone();
        bad["shieldedPay"][at] = v;
        assert!(review(&bad)["refused"].as_str().unwrap().contains(why), "{at}: {}", review(&bad));
    }
}

#[test]
fn a_spend_that_does_not_add_up_is_refused_before_it_is_proved() {
    me();
    let mut of = shielded();
    of["exit"] = Value::Null;
    for (at, v, why) in [
        ("/submitFlowOrder/least", json!("0"), "without a limit"), ("/submitFlowOrder/amount", json!("0"), "an order of nothing"), ("/submitFlowOrder/amount", json!("10000000001"), "no unspent note"),
        ("/submitFlowOrder/amount", json!("8000000001"), "consolidate up to 8 notes first"),
        ("/submitFlowOrder/of/leaves/7", json!(hex(&[9; 32])), "comes back"), ("/submitFlowOrder/of/records", json!([]), "no unspent note"), ("/submitFlowOrder/of/asset", json!("0"), "lamports for lamports"),
        ("/submitFlowOrder/to", json!("01"), "Not a payment address"),
    ] {
        let mut request = swap(&of);
        if at.ends_with("/to") { request["submitFlowOrder"]["to"] = v } else { *request.pointer_mut(at).unwrap() = v }
        let r = review(&request);
        // A note that is not in the tree is passed over: the next one is taken.
        if why == "comes back" {
            assert!(text_of(&r).contains("a note of 5 SOL"));
            continue;
        }
        assert!(r["refused"].as_str().unwrap().contains(why), "{r}");
        assert!(sign(&request, &r["shown"]).is_err() && take_job().is_none());
    }
    // Any other term is another statement, which what was shown does not approve.
    let shown = review(&swap(&of))["shown"].clone();
    let friend = { open(&mut [8; 32]); let a = ask1("address", json!({ "nonce": "1" })).unwrap()["address"].clone(); me(); a };
    for (k, v) in [("sell", json!(true)), ("amount", json!("2500000001")), ("least", json!("399")), ("until", json!("100")), ("to", friend)] {
        let mut request = swap(&of);
        request["submitFlowOrder"][k] = v;
        if k == "sell" { request["submitFlowOrder"]["amount"] = json!("768") }
        let r = review(&request);
        assert_eq!(r["refused"], Value::Null, "{k}");
        assert_eq!(text_of(&r).contains("Paid to somebody else"), k == "to");
        assert!(sign(&request, &shown).unwrap_err().contains("not the one that was shown") && take_job().is_none(), "{k}");
    }
    // A sale is of whole lots, and no limit above the market's last price can be written down. Of a purchase of two lots 10,000 lamports are the fee.
    for (sell, amount, least, why) in [(true, "900", "400", "256-unit lots"), (true, "768", "900000000000", "No tick"), (false, "9999", "400", "clearing fee"), (false, "15000", "400", "No tick")] {
        let mut request = swap(&of);
        for (k, v) in [("sell", json!(sell)), ("amount", json!(amount)), ("least", json!(least))] { request["submitFlowOrder"][k] = v }
        assert!(review(&request)["refused"].as_str().unwrap().contains(why), "{why}");
    }
    let mut elsewhere = swap(&of);
    elsewhere["submitFlowOrder"]["of"]["account"] = json!(hex(&[0xc6; 32]));
    assert!(sign(&elsewhere, &shown).is_err());
}

#[test]
fn two_input_spend_and_eight_to_one_consolidate_end_to_end() {
    use solana2_prover::shielded_consolidate::Consolidation;
    use solana2_prover::shielded_note::{
        CONSOLIDATE_FOUR_CIRCUIT, CONSOLIDATE_TWO_CIRCUIT, ConsolidateJob, consolidate_binding,
    };
    use solana2_prover::shielded_spend::Spend;
    me();

    // 1. Two 0.3 SOL notes at distinct diversified addresses -> spend 0.5 SOL via 2-input Pool5Spend.
    let a1 = ask1("address", json!({ "nonce": "11" })).unwrap()["address"].clone();
    let a2 = ask1("address", json!({ "nonce": "12" })).unwrap()["address"].clone();
    let r1 = ask1("pay", json!({ "address": a1, "note": { "asset": "0", "amount": "300000000" }, "random": hex(&[61; 32]) })).unwrap();
    let r2 = ask1("pay", json!({ "address": a2, "note": { "asset": "0", "amount": "300000000" }, "random": hex(&[62; 32]) })).unwrap();
    let mut of = shielded();
    of["leaves"] = json!([hex(&[1; 32]), r1["commitment"], r2["commitment"]]);
    of["records"] = json!([r1, r2]);
    let exit_req = json!({ "shieldedExit": { "of": of, "to": hex(&[0xab; 32]), "lamports": "490000000", "fee": "10000000" } });
    let r = review(&exit_req);
    assert_eq!(r["refused"], Value::Null, "{r}");
    assert!(text_of(&r).contains("two notes of"), "{}", text_of(&r));
    let s = sign(&exit_req, &r["shown"]).unwrap();
    assert!(s["secondNullifier"].is_string(), "{s}");
    let job_bytes = take_job().expect("2-input job");
    let job = Job::from_bytes(&job_bytes).unwrap();
    assert!(job.spending.second.is_some());
    let proved = Spend::from_bytes(&solana2_prover::prove(&job_bytes).unwrap()).unwrap();
    assert_eq!(hex(&proved.nullifiers[0]), s["nullifier"].as_str().unwrap());
    assert_eq!(hex(&proved.nullifiers[1]), s["secondNullifier"].as_str().unwrap());
    proved.check(&job.spending.scope, 500_000_000, &job.spending.binding, job.profile).unwrap();

    // 2. Four 0.1 SOL dust notes across distinct diversified addresses -> 0.35 SOL exit advises consolidate,
    //    then ShieldedConsolidate merges all 4 into one fresh 0.4 SOL note.
    let mut dust_records = Vec::new();
    let mut dust_leaves = vec![json!(hex(&[2; 32]))];
    for i in 0..4u8 {
        let addr = ask1("address", json!({ "nonce": (20 + i).to_string() })).unwrap()["address"].clone();
        let rec = ask1("pay", json!({ "address": addr, "note": { "asset": "0", "amount": "100000000" }, "random": hex(&[70 + i; 32]) })).unwrap();
        dust_leaves.push(rec["commitment"].clone());
        dust_records.push(rec);
    }
    of["leaves"] = Value::Array(dust_leaves);
    of["records"] = Value::Array(dust_records);
    let too_fragmented = json!({ "shieldedExit": { "of": of, "to": hex(&[0xab; 32]), "lamports": "340000000", "fee": "10000000" } });
    assert!(review(&too_fragmented)["refused"].as_str().unwrap().contains("consolidate up to 8 notes first"));

    // Select the key after note selection. A three-note request needs the four-slot key.
    for (cap, key) in [(2, CONSOLIDATE_TWO_CIRCUIT), (3, CONSOLIDATE_FOUR_CIRCUIT)] {
        let req = json!({ "shieldedConsolidate": { "of": of, "asset": "0", "maxNotes": cap } });
        let shown = review(&req);
        let signed = sign(&req, &shown["shown"]).unwrap();
        assert_eq!(signed["count"], json!(cap));
        let job = ConsolidateJob::from_bytes(&take_job().unwrap()).unwrap();
        assert_eq!(job.consolidating.inputs.len(), cap);
        assert_eq!(job.circuit, key);
    }
    let cons_req = json!({ "shieldedConsolidate": { "of": of, "asset": "0" } });
    let cr = review(&cons_req);
    assert_eq!(cr["refused"], Value::Null, "{cr}");
    assert!(text_of(&cr).contains("4 notes totaling 0.4 SOL"), "{}", text_of(&cr));
    let cs = sign(&cons_req, &cr["shown"]).unwrap();
    assert_eq!(cs["count"], json!(4));
    assert_eq!(cs["amount"], json!("400000000"));
    let cjob = take_job().expect("consolidate job");
    assert_eq!(ConsolidateJob::from_bytes(&cjob).unwrap().circuit, CONSOLIDATE_FOUR_CIRCUIT);
    let proof_bytes = solana2_prover::prove(&cjob).unwrap();
    let cons = Consolidation::from_bytes(&proof_bytes).unwrap();
    assert_eq!(cons.active_nullifiers().len(), 4);
    assert_eq!(hex(&cons.out_cm), cs["kept"]["commitment"].as_str().unwrap());
    let at = scope(&short(&[10; 32]), &short(&[0xc5; 32]));
    cons.check(&at, &consolidate_binding(&at), dsig_binfield::BinZkProfile::Everyday80).unwrap();

    // Scanning the newly consolidated note yields one 0.4 SOL holding!
    let mut after = of.clone();
    after["leaves"].as_array_mut().unwrap().push(cs["kept"]["commitment"].clone());
    after["records"].as_array_mut().unwrap().push(cs["kept"].clone());
    after["spent"].as_array_mut().unwrap().extend(cs["nullifiers"].as_array().unwrap().iter().cloned());
    let held = ask1("holdings", json!({ "of": after, "pins": pins() })).unwrap();
    let unspent: Vec<_> = held.as_array().unwrap().iter().filter(|h| !h["spent"].as_bool().unwrap()).collect();
    assert_eq!(unspent.len(), 1);
    assert_eq!(unspent[0]["amount"], json!("400000000"));

    // 3. On an L1 proof-settled account (`exit.legs = true`, `SPEND_KEY_SBF`), 8-to-1 consolidation is
    //    explicitly refused, while cascading 2-in `shieldedRenew` (`Op::Renew`, opcode 2) merges all 4
    //    0.1 SOL dust notes down to a single 0.4 SOL note that can exit the full balance minus fee!
    let mut l1_of = of.clone();
    l1_of["exit"]["legs"] = json!(true);
    let l1_cons = json!({ "shieldedConsolidate": { "of": l1_of, "asset": "0" } });
    assert!(review(&l1_cons)["refused"].as_str().unwrap().contains("does not support 8-to-1 consolidation"));
    let l1_frag = json!({ "shieldedExit": { "of": l1_of, "to": hex(&[0xab; 32]), "lamports": "340000000", "fee": "10000000" } });
    let l1_frag_refused = review(&l1_frag)["refused"].as_str().unwrap().to_string();
    assert!(l1_frag_refused.contains("merge notes first"), "{l1_frag_refused}");
    assert!(!l1_frag_refused.contains("in parts") && !l1_frag_refused.contains("two at a time"), "{l1_frag_refused}");
    assert!(review(&json!({ "shieldedRenew": { "of": l1_of } }))["refused"].as_str().unwrap().contains("nullifier or an asset"));
    assert!(review(&json!({ "shieldedRenew": { "of": l1_of, "secondNullifier": hex(&[1; 32]) } }))["refused"].as_str().unwrap().contains("requires nullifier"));

    let mut cur = l1_of;
    for step in 0..3 {
        let req = json!({ "shieldedRenew": { "of": cur, "asset": "0" } });
        let rr = review(&req);
        assert_eq!(rr["refused"], Value::Null, "merge step {step}: {rr}");
        assert!(text_of(&rr).contains("Merges: 2 notes into"), "{}", text_of(&rr));
        let rs = sign(&req, &rr["shown"]).unwrap();
        let nf0 = rs["nullifier"].as_str().unwrap().to_string();
        let nf1 = rs["secondNullifier"].as_str().unwrap().to_string();
        assert_ne!(nf0, nf1);
        let job_bytes = take_job().expect("2-in renew job");
        let job = Job::from_bytes(&job_bytes).unwrap();
        assert_eq!(job.spending.out, 0);
        assert!(job.spending.second.is_some());
        let proved = Spend::from_bytes(&solana2_prover::prove(&job_bytes).unwrap()).unwrap();
        assert_eq!(hex(&proved.nullifiers[0]), nf0);
        assert_eq!(hex(&proved.nullifiers[1]), nf1);
        proved.check_for(&job.spending.scope, 0, &job.spending.binding, job.profile, true).unwrap();
        cur["leaves"].as_array_mut().unwrap().extend(proved.made.iter().map(|cm| json!(hex(cm))));
        cur["records"].as_array_mut().unwrap().push(rs["payout"].clone());
        cur["spent"].as_array_mut().unwrap().extend([json!(nf0), json!(nf1)]);
    }
    let final_held = ask1("holdings", json!({ "of": cur, "pins": pins() })).unwrap();
    let final_unspent: Vec<_> = final_held.as_array().unwrap().iter().filter(|h| !h["spent"].as_bool().unwrap() && h["amount"] != json!("0")).collect();
    assert_eq!(final_unspent.len(), 1);
    assert_eq!(final_unspent[0]["amount"], json!("400000000"));
    assert!(review(&json!({ "shieldedRenew": { "of": cur, "asset": "0" } }))["refused"].as_str().unwrap().contains("at least 2 unspent notes"));
    // Self-merge refusal via explicit duplicate nullifier:
    let self_check = shielded();
    let one_offer = sign(&swap(&self_check), &review(&swap(&self_check))["shown"]).unwrap();
    drop(take_job());
    let dup = json!({ "shieldedRenew": { "of": self_check, "nullifier": one_offer["nullifier"], "secondNullifier": one_offer["nullifier"] } });
    assert!(review(&dup)["refused"].as_str().unwrap().contains("cannot merge a note with itself"));
    // Full balance exit minus 5,000-lamport fee now succeeds on L1 in a single spend!
    let full_exit = json!({ "shieldedExit": { "of": cur, "to": hex(&[0xab; 32]), "lamports": "399995000", "fee": "5000" } });
    let er = review(&full_exit);
    assert_eq!(er["refused"], Value::Null, "{er}");

    // 4. Open-order avoidance + free-note fragmentation: notes [5 (in avoid), 3, 1, 1] SOL with a 4.5 SOL
    //    spend must NOT steal the 5 SOL avoided note; it reports "merge notes first" so the wallet merges
    //    free 1 + 1 -> 2 SOL, then spends (3, 2) SOL leaving the 5 SOL open-order note untouched!
    let mut av_records = Vec::new();
    let mut av_leaves = vec![json!(hex(&[3; 32]))];
    for (i, amt) in [5_000_000_000u64, 3_000_000_000, 1_000_000_000, 1_000_000_000].into_iter().enumerate() {
        let addr = ask1("address", json!({ "nonce": (40 + i).to_string() })).unwrap()["address"].clone();
        let rec = ask1("pay", json!({ "address": addr, "note": { "asset": "0", "amount": amt.to_string() }, "random": hex(&[90 + i as u8; 32]) })).unwrap();
        av_leaves.push(rec["commitment"].clone());
        av_records.push(rec);
    }
    let mut av_of = shielded();
    av_of["exit"]["legs"] = json!(true);
    av_of["leaves"] = Value::Array(av_leaves);
    av_of["records"] = Value::Array(av_records);
    // Obtain the 5 SOL note's nullifier by reviewing/signing a 4.8 SOL exit (which uniquely picks the 5 SOL note).
    let probe_req = json!({ "shieldedExit": { "of": av_of, "to": hex(&[0xcd; 32]), "lamports": "4799995000", "fee": "5000" } });
    let nf_5 = sign(&probe_req, &review(&probe_req)["shown"]).unwrap()["nullifier"].as_str().unwrap().to_string();
    drop(take_job());
    let avoid_exit = json!({ "shieldedExit": { "of": av_of, "to": hex(&[0xcd; 32]), "lamports": "4499995000", "fee": "5000", "avoid": [nf_5] } });
    let avoid_refused = review(&avoid_exit)["refused"].as_str().unwrap().to_string();
    assert!(avoid_refused.contains("merge notes first"), "expected free-note fragmentation instead of stealing avoided 5 SOL note: {avoid_refused}");
    // Merging 2 smallest free notes (avoiding nf_5) combines 1 + 1 -> 2 SOL, then 4.5 SOL succeeds using 3 + 2!
    let av_merge_req = json!({ "shieldedRenew": { "of": av_of, "asset": "0", "avoid": [nf_5] } });
    let av_mr = review(&av_merge_req);
    assert_eq!(av_mr["refused"], Value::Null, "{av_mr}");
    assert!(text_of(&av_mr).contains("2 notes into 2 SOL"), "{}", text_of(&av_mr));
    let av_ms = sign(&av_merge_req, &av_mr["shown"]).unwrap();
    let av_job = take_job().expect("avoid 2-in renew job");
    let av_proved = Spend::from_bytes(&solana2_prover::prove(&av_job).unwrap()).unwrap();
    av_of["leaves"].as_array_mut().unwrap().extend(av_proved.made.iter().map(|cm| json!(hex(cm))));
    av_of["records"].as_array_mut().unwrap().push(av_ms["payout"].clone());
    av_of["spent"].as_array_mut().unwrap().extend([av_ms["nullifier"].clone(), av_ms["secondNullifier"].clone()]);
    let avoid_exit_after = json!({ "shieldedExit": { "of": av_of, "to": hex(&[0xcd; 32]), "lamports": "4499995000", "fee": "5000", "avoid": [nf_5] } });
    let after_r = review(&avoid_exit_after);
    assert_eq!(after_r["refused"], Value::Null, "{after_r}");
    assert!(text_of(&after_r).contains("two notes of"), "expected (3, 2) pair without touching avoided 5 SOL note: {}", text_of(&after_r));
}

#[test]
fn an_exit_says_what_everybody_sees() {
    me();
    let request = json!({ "shieldedExit": { "of": shielded(), "to": hex(&[5; 32]), "lamports": "1000000000", "fee": "5000" } });
    let r = review(&request);
    let text = text_of(&r);
    assert!(text.contains("Leaves to L1: 1 SOL to LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY") && text.contains("a note of 2 SOL; 0.999995 SOL comes back"), "{text}");
    sign(&request, &r["shown"]).unwrap();
    let job = Job::from_bytes(&take_job().unwrap()).unwrap();
    assert_eq!((job.spending.out, job.spending.made[0].amount), (1_000_005_000, 999_995_000));
    // A lock wipes what was left for the prover.
    sign(&request, &r["shown"]).unwrap();
    lock();
    assert!(take_job().is_none());
}

/// An update of the wallet's account under its one-time keys: a payment by a link, or out to L1. The wallet signed for all the nonces before.
fn update(what: Value) -> Value {
    json!({ "update": { "nonce": "3", "commitment": hex(&[&[1][..], &[0; 49]].concat()), "lamports": "5000", "fee": "7", "what": what, "until": "4", "salt": hex(&[1; 32]), "signed": ["0", "1", "2"] } })
}

/// A leg's signature as an action carries it, and the last slot that it is good in. The signature of a change of key has no slot after it.
fn until_of(a: &Value) -> (solana2_wallet::engine::step::Signature, u64) {
    use solana2_wallet::engine::step::Signature;
    let b = un(a);
    let (s, last) = b.split_at(Signature::BYTES);
    (Signature::from_bytes(s).unwrap(), last.try_into().map_or(0, u64::from_le_bytes))
}

fn link(nonce: &str) -> Value {
    let signed: &[&str] = if nonce == "0" { &[] } else { &["0"] };
    json!({ "link": { "seed": hex(&[6; 32]), "nonce": nonce, "commitment": hex(&[&[1][..], &[0; 49]].concat()), "signed": signed } })
}

#[test]
fn capped_approval_binds_the_budget_and_last_slot() {
    me();
    let mut u = update(json!({ "leave": { "to": hex(&[5; 32]) } }));
    u["update"]["maxFee"] = json!("7");
    let shown = review(&u);
    assert!(text_of(&shown).contains("Maximum fee"), "{shown}");
    let signed = sign(&u, &shown["shown"]).unwrap();
    assert_eq!(until_of(&signed["auth"][0]).1, 4);
    u["update"]["maxFee"] = json!("8");
    assert!(sign(&u, &shown["shown"]).is_err());
    u["update"]["maxFee"] = json!("7");
    u["update"]["until"] = json!("5");
    assert!(sign(&u, &shown["shown"]).is_err());
    u["update"]["until"] = json!("4");
    u["update"]["maxFee"] = json!("6");
    assert_ne!(review(&u)["refused"], Value::Null);
    assert!(sign(&u, &shown["shown"]).is_err());
}

#[test]
fn one_time_keys_sign_what_was_shown_and_say_which_key_did() {
    use solana2_wallet::engine::step::{sig_ok, tx_of, wide};
    let me = me();
    let mine = un(&one_time());
    let opens = opens(6);
    // Each account is at the address of its key, and no other key's is there.
    let at = |key: &[u8]| ask1("accountAt", json!({ "key": hex(key) })).unwrap();
    let here = at(&mine);
    assert_eq!(at(&un(&opens["key"])), opens["address"]);
    assert!(here != opens["address"] && here != me["publicKey"]);
    let word = |v: &[u8]| short(&[v, &[0; 18]].concat());
    for (what, says, payer_is_me) in [
        (json!({ "leave": { "to": hex(&[5; 32]) } }), "LbUiWL3xVV8hTFYBVdbTNrpDo41NKS6o3LHHuDzjfcY", true),
        (json!({ "give": link("0") }), "whoever opens the link", true),
        (json!({ "take": link("1") }), "Receives: 0.000005 SOL", false),
    ] {
        let u = update(what);
        let r = review(&u);
        assert_eq!(r["refused"], Value::Null);
        assert!(text_of(&r).to_lowercase().contains(&says.to_lowercase()), "{}", text_of(&r));
        let s = sign(&u, &r["shown"]).unwrap();
        assert_eq!(s["from"] == here, payer_is_me);
        let uses = s["uses"].as_array().unwrap();
        assert_eq!(uses.len(), s["auth"].as_array().unwrap().len());
        for (u, a) in uses.iter().zip(s["auth"].as_array().unwrap()) {
            let of = if u["account"] == here { mine.clone() } else { assert_eq!(u["account"], opens["address"]); un(&opens["key"]) };
            // It carries the last slot that it is good in, which is the one that was asked for.
            let (sig, until) = until_of(a);
            assert_eq!((until, sig.to_bytes_until(4)), (4, un(a)));
            assert!(sig_ok(&word(&of), u["nonce"].as_str().unwrap().parse().unwrap(), &word(&un(&u["digest"])), &sig));
        }
        // The transaction goes by what a batch says of it: its salt, what leaves for Solana, and its accounts, the one that pays first.
        let accounts: Vec<_> = [Some(&s["from"]), Some(&s["to"])].into_iter().flatten().filter(|a| !a.is_null()).map(|a| word(&un(a))).collect();
        let leaves: Vec<_> = if accounts.len() == 1 { vec![(word(&[5; 32]), 5_000)] } else { vec![] };
        assert_eq!(un(&s["tx"]), wide(&tx_of(&word(&un(&u["update"]["salt"])), &leaves, &accounts))[..32]);
        // The batches move on while the user reads, and with another last slot it is the same transaction. Nothing else may.
        let with = |at: &str, v: Value| { let mut o = u.clone(); *o.pointer_mut(at).unwrap() = v; o };
        let later = sign(&with("/update/until", json!("5")), &r["shown"]).unwrap();
        assert!(later["uses"][0]["digest"] != uses[0]["digest"] && later["tx"] == s["tx"]);
        for (at, v) in [("/update/nonce", json!("4")), ("/update/lamports", json!("5001")), ("/update/fee", json!("8")), ("/update/commitment", json!(hex(&[2; 50])))] {
            assert!(sign(&with(at, v), &r["shown"]).unwrap_err().contains("not the one that was shown"), "{at}");
        }
    }
}

/// **The account outlives its one-time keys.** With three quarters of a key's used the wallet signs the account over to the next one, and the update with that. Then the account is under that key at the same
/// address, the wallet knows it for its own, and signs with it; and so on. The last one-time key signs neither.
#[test]
fn the_account_goes_on_to_its_next_key_by_itself() {
    use solana2_wallet::engine::step::{change_of, sig_ok, wide};
    me();
    let word = |v: &[u8]| short(&[v, &[0; 18]].concat());
    let mine = un(&one_time());
    let here = ask1("accountAt", json!({ "key": hex(&mine) })).unwrap();
    let at = |nonce: u64, key: Option<&[u8]>| {
        let mut u = update(json!({ "leave": { "to": hex(&[5; 32]) } }));
        u["update"]["nonce"] = json!(nonce.to_string());
        u["update"]["signed"] = json!([(nonce >= 1_024).then(|| nonce / 1_024 * 1_024 - 2), (nonce >= 1_024).then(|| nonce / 1_024 * 1_024 - 100), nonce.checked_sub(1)].into_iter().flatten().map(|n| n.to_string()).collect::<Vec<_>>());
        u["update"]["key"] = key.map_or(Value::Null, |k| json!(hex(k)));
        u
    };
    let done = |u: &Value| sign(u, &review(u)["shown"]).unwrap();
    let good = |vk: &[u8], u: &Value, a: &Value| sig_ok(&word(vk), u["nonce"].as_str().unwrap().parse().unwrap(), &word(&un(&u["digest"])), &until_of(a).0);
    let before = done(&at(767, None));
    assert!(before["change"].is_null() && before["uses"].as_array().unwrap().len() == 1);
    let (mut key, mut nonce) = (mine.clone(), 768);
    for generation in 1..3u64 {
        let u = at(nonce, Some(&key));
        assert!(text_of(&review(&u)).contains("next key"));
        let s = done(&u);
        let (c, uses) = (&s["change"], s["uses"].as_array().unwrap());
        let (at_, leg): (u64, u64) = (uses[0]["nonce"].as_str().unwrap().parse().unwrap(), uses[1]["nonce"].as_str().unwrap().parse().unwrap());
        assert_eq!((&c["account"], &s["from"], uses.len(), at_), (&here, &here, 2, 1_024 * generation - 2));
        assert!((1_024 * generation..1_024 * generation + 256).contains(&leg));
        let next = un(&c["next"]);
        assert!(good(&key, &uses[0], &c["auth"]) && good(&next, &uses[1], &s["auth"][0]));
        assert_eq!(un(&uses[0]["digest"]), wide(&change_of(&word(&key), &word(&un(&here)), &word(&next), at_, &word(&[10; 32]))[1])[..32]);
        // Where the ledger has no place for that key the wallet has another, for the same request.
        let mut other = u.clone();
        other["update"]["choice"] = json!("1");
        assert_ne!(sign(&other, &review(&u)["shown"]).unwrap()["change"]["next"], c["next"]);
        // When no batch took it, the change is the same message, and the update has the one-time key after the last.
        let mut again = u.clone();
        again["update"]["signed"] = json!([(nonce - 1).to_string(), at_.to_string(), leg.to_string()]);
        let twice = done(&again);
        assert_eq!((&twice["change"], &twice["uses"][0], &twice["uses"][1]["nonce"]), (c, &uses[0], &json!((leg + 1).to_string())));
        // It says that both keys are its own, in this network alone, and that another is not.
        let holds = |key: &[u8], nonce: u64, vault: u8| ask(json!({ "holdsOneTime": { "vault": hex(&[vault; 32]), "key": hex(key), "nonce": nonce.to_string() } })).unwrap();
        assert_eq!([holds(&key, nonce, 8), holds(&next, leg + 1, 8), holds(&next, leg + 1, 9), holds(&[9; 32], leg + 1, 8)], [true, true, false, false].map(|b| json!(b)));
        (key, nonce) = (next, 1_024 * generation);
        // The next update is signed by the new key alone, and by no other wallet's.
        let s = done(&at(nonce + 1, Some(&key)));
        assert!(s["change"].is_null() && good(&key, &s["uses"][0], &s["auth"][0]));
        // Not when somebody else signed since the last that was signed here: then the key changes.
        let mut other = at(nonce + 1, Some(&key));
        other["update"]["signed"] = json!([(nonce - 1).to_string()]);
        assert!(!done(&other)["change"].is_null());
        let lie = at(nonce + 1, Some(&[9; 32]));
        assert!(sign(&lie, &review(&lie)["shown"]).unwrap_err().contains("not this wallet's"));
        nonce += 768;
    }
    // The change may be by the last one-time key but one, and nothing is by the last.
    assert!(!done(&at(1_022, None))["change"].is_null());
    assert!(review(&at(1_023, None))["refused"].as_str().unwrap().contains("ledger that has ended"));
}

/// **Nor on two devices.** Two hold one account and know nothing of each other. One of them has a record or neither has; each signs its own of every two acts, whether or not the other's change of key
/// was done in between, and goes on. No one-time key of the account signs two messages, whatever they draw, unless they draw the same next key twice running, once in 256 times: then an order's place is one, and a leg's one in 256 again.
#[test]
fn two_devices_never_sign_two_messages_with_one_key() {
    use solana2_wallet::engine::step::Signature;
    me();
    let mine = un(&one_time());
    let acts = [
        ("exit", json!({ "leave": { "to": hex(&[5; 32]) } }), "5000"),
        ("payment to a link", json!({ "give": link("0") }), "5000"),
        ("take from a link", json!({ "take": link("1") }), "5000"),
        ("fund a contract", json!({ "fund": { "contract": hex(&[51; 32]) } }), "5000"),
        ("earn a bounty", json!({ "earn": { "contract": hex(&[51; 32]) } }), "5000"),
        ("agent", json!({ "agent": { "agent": hex(&[7; 32]), "deed": "fund" } }), "5000"),
        ("private deposit", json!({ "shield": { "account": hex(&[52; 32]) } }), "5000"),
        ("tokens to a note", json!({ "shieldReturn": { "account": hex(&[52; 32]), "asset": "7", "tokens": "9" } }), "0"),
        ("order", json!({ "order": { "market": hex(&[0x44; 32]), "asset": "7", "sell": false, "amount": "100", "least": "50" } }), "0"),
    ];
    // One device: what it recorded.
    struct Device(Value, u8);
    let act = |d: &mut Device, what: &Value, lamports: &str, now: u64, key: &[u8], salt: u8| {
        let mut u = update(what.clone());
        let q = &mut u["update"];
        (q["nonce"], q["key"], q["signed"], q["lamports"], q["salt"]) = (json!(now.to_string()), json!(hex(key)), d.0.clone(), json!(lamports), json!(hex(&[salt; 32])));
        if what.get("agent").is_some() { q["fee"] = json!("0"); }
        // An order has no salt: two of one slot, amount and nonce are one message.
        q["until"] = json!((100 + u64::from(salt)).to_string());
        let r = review(&u);
        assert_eq!(r["refused"], Value::Null, "{r}");
        d.1 = d.1.wrapping_mul(29).wrapping_add(13);
        let s = ask1("authorize", json!({ "request": u, "pins": pins(), "shown": r["shown"], "random": hex(&[d.1; 32]) })).unwrap();
        let account = ask1("accountAt", json!({ "key": hex(&mine) })).unwrap();
        let uses: Vec<(u64, String)> = s["uses"].as_array().unwrap().iter().filter(|x| x["account"] == account).map(|x| (x["nonce"].as_str().unwrap().parse().unwrap(), x["digest"].to_string())).collect();
        if d.0.is_null() { d.0 = json!([]); }
        d.0.as_array_mut().unwrap().extend(uses.iter().map(|(n, _)| json!(n.to_string())));
        (s, uses)
    };
    for record in [Value::Null, json!(["0", "1", "2"])] {
        for (i, (name, what, n)) in acts.iter().enumerate() {
            // The places are one rule for all legs and one for orders: so each with itself and with an order, and a device with a record does an exit or an order.
            if !record.is_null() && i != 0 && i != 8 { continue; }
            for (other, that, m) in [&acts[i], &acts[8]] {
                let (mut a, mut b) = (Device(record.clone(), 1), Device(Value::Null, 2));
                // Under which key, at which nonce: which message.
                let mut seen = std::collections::BTreeMap::new();
                let mut note = |key: &[u8], s: &Value, uses: &[(u64, String)]| {
                    let next = s["change"].get("next").map(un);
                    for (at, digest) in uses {
                        let under = if *at / 1_024 > 0 && next.is_some() && *at >= 1_024 * (Signature::from_bytes(&un(&s["change"]["auth"])).unwrap().nonce / 1_024 + 1) { next.clone().unwrap() } else { key.to_vec() };
                        let old = seen.insert((under, *at), digest.clone());
                        assert!(old.is_none() || old.as_ref() == Some(digest), "{name} and {other}: two messages at {at}");
                    }
                };
                // Both sign before either's is done.
                let (s, u) = act(&mut a, what, n, 3, &mine, 1);
                note(&mine, &s, &u);
                let (t, v) = act(&mut b, that, m, 3, &mine, 2);
                note(&mine, &t, &v);
                // The one that changed the key is done, with its leg if it has one. Then both sign again, twice, from what the ledger has.
                let (won, w) = if s["change"].is_null() { (&t, &v) } else { (&s, &u) };
                let key = un(&won["change"]["next"]);
                let mut now = w.iter().map(|x| x.0).filter(|x| *x >= 1_024).max().map_or(1_024, |x| x + 1);
                for round in 0..2 {
                    let (x, p) = act(&mut a, what, n, now, &key, 3 + round);
                    note(&key, &x, &p);
                    let (y, q) = act(&mut b, that, m, now, &key, 13 + round);
                    note(&key, &y, &q);
                    now += 1;
                }
            }
        }
    }
}

/// A payment of another device that no batch took leaves a signature some places ahead. This device goes on under its own key, and does not come to that place under the same one.
#[test]
fn a_payment_does_not_come_to_the_place_of_another_devices() {
    me();
    let sign_at = |now: u64, list: Value, key: &Value, to: u8, r: u8| {
        let mut u = update(json!({ "leave": { "to": hex(&[to; 32]) } }));
        (u["update"]["nonce"], u["update"]["signed"], u["update"]["key"]) = (json!(now.to_string()), list, key.clone());
        let s = ask1("authorize", json!({ "request": u, "pins": pins(), "shown": review(&u)["shown"], "random": hex(&[r; 32]) })).unwrap();
        let uses: Vec<u64> = s["uses"].as_array().unwrap().iter().map(|x| x["nonce"].as_str().unwrap().parse().unwrap()).collect();
        (s, uses)
    };
    let (a, at_a) = sign_at(3, Value::Null, &one_time(), 5, 0x10);
    let (b, at_b) = sign_at(3, Value::Null, &one_time(), 6, 0x21);
    assert!(at_a[1] < at_b[1]);
    // The first is done, and its device has paid up to the place where the other signed.
    let (s, uses) = sign_at(at_b[1], json!([at_a[0].to_string(), at_a[1].to_string(), (at_b[1] - 1).to_string()]), &a["change"]["next"], 7, 0x32);
    let under = if s["change"].is_null() { &a["change"]["next"] } else { &s["change"]["next"] };
    assert!((under, uses.last()) != (&b["change"]["next"], at_b.last()), "two payments are signed by one one-time key");
}

/// **A one-time key signs one message, in one network.** Whatever batches a payment misses, each try has a one-time key of its own, and in another vault the wallet's account and a link's have other keys.
#[test]
fn a_one_time_key_signs_one_message() {
    me();
    let mut u = update(json!({ "give": link("0") }));
    let shown = review(&u)["shown"].clone();
    let mut seen = std::collections::BTreeMap::new();
    for slot in 4..12 {
        u["update"]["until"] = json!(slot.to_string());
        let s = sign(&u, &shown).unwrap();
        for x in s["uses"].as_array().unwrap() {
            assert!(seen.insert((x["account"].to_string(), x["nonce"].to_string()), x["digest"].to_string()).is_none());
        }
        for (i, at) in ["/update/signed", "/update/what/give/link/signed"].iter().enumerate() {
            u.pointer_mut(at).unwrap().as_array_mut().unwrap().push(s["uses"][i]["nonce"].clone());
        }
    }
    assert_eq!(seen.len(), 16);
    // Who takes from a link and has not signed for it begins at a place that is drawn, past those of whoever made it.
    let mut t = update(json!({ "take": link("1") }));
    *t.pointer_mut("/update/what/take/link/signed").unwrap() = json!([]);
    let shown = review(&t)["shown"].clone();
    let by = |random: u8| ask1("authorize", json!({ "request": t, "pins": pins(), "shown": shown, "random": hex(&[random; 32]) })).unwrap()["uses"][0]["nonce"].as_str().unwrap().parse::<u64>().unwrap();
    assert!(by(1) >= 65 && by(1) != by(2));
    let there = |v: u8| (ask1("oneTimeKeyIn", json!({ "vault": hex(&[v; 32]) })).unwrap(), ask1("link", json!({ "vault": hex(&[v; 32]), "seed": hex(&[6; 32]) })).unwrap());
    assert!(there(8).0 != there(9).0 && there(8).1 != there(9).1);
    assert!(ask(json!({ "oneTimeKeyIn": {} })).unwrap_err().contains("No network is pinned"));
}

/// The node's command that takes an account out of a dead network by the wallet's recovery code makes the same key (`solana-squared-node`, `ops.rs`, `a_recovery_code_has_the_wallets_keys`).
#[test]
fn the_seed_of_a_recovery_code_has_one_key_in_a_network() {
    open(&mut std::array::from_fn(|i| i as u8 + 1));
    assert_eq!(one_time(), "67cf7dd3261cb2a9a8f1ed0903d79e2368f0f0aca967a85d7652ba099922de37");
}

/// One-time signed taker orders (`step::orders::Order::said`) produce raw `Signature::to_bytes()` signatures,
/// bind every field into the review digest, and rotate keys safely instead of ever reusing a nonce.
#[test]
fn one_time_order_signs_exact_step_orders_said_and_rotates_cleanly() {
    use solana2_wallet::engine::step::{Signature, chain, change_of, sig_ok, wide};
    me();
    let word = |v: &[u8]| short(&[v, &[0; 18]].concat());
    let mine = un(&one_time());
    let here = ask1("accountAt", json!({ "key": hex(&mine) })).unwrap();
    let here_root = word(&un(&here));
    let inst = word(&[10; 32]);
    let market = [0x44u8; 32];
    let make = |nonce: u64, signed: Value, key: Option<&[u8]>, sell: bool, amount: u64, least: u64, until: u64| {
        json!({
            "update": {
                "nonce": nonce.to_string(),
                "commitment": hex(&[&[1][..], &[0; 49]].concat()),
                "key": key.map_or(Value::Null, |k| json!(hex(k))),
                "signed": signed,
                "lamports": "0",
                "fee": "5000",
                "maxFee": "5000",
                "what": { "order": { "market": hex(&market), "asset": "7", "sell": sell, "amount": amount.to_string(), "least": least.to_string() } },
                "until": until.to_string(),
                "salt": hex(&[3; 32]),
            }
        })
    };
    let expected_said = |sell: bool, amount: u64, least: u64, until: u64, nonce: u64| {
        chain(&[inst, here_root, word(&market), [7, u64::from(sell), amount, least], [5000, until, nonce, 20]])
    };

    // Direct buy and sell orders at fresh nonces match step::orders::Order::said bit-for-bit.
    for (nonce, signed, sell, amount, least, until) in [
        (0u64, json!([]), false, 5_000_000u64, 1_000_000u64, 42u64),
        (1u64, json!(["0"]), true, 1_000_000u64, 4_000_000u64, 43u64),
    ] {
        let req = make(nonce, signed, None, sell, amount, least, until);
        let r = review(&req);
        assert_eq!(r["refused"], Value::Null, "{r}");
        assert!(text_of(&r).contains("Swap on a proof-settled venue") || r["title"] == "Swap on a proof-settled venue");
        let s = sign(&req, &r["shown"]).unwrap();
        assert!(s["change"].is_null());
        assert_eq!(s["from"], here);
        assert_eq!(s["to"], json!(hex(&market)));
        assert_eq!(s["until"], json!(until.to_string()));
        let auth = s["auth"].as_array().unwrap();
        assert_eq!(auth.len(), 1);
        let raw = un(&auth[0]);
        assert_eq!(raw.len(), Signature::BYTES, "order signature must be raw Signature::to_bytes(), not to_bytes_until");
        let sig = Signature::from_bytes(&raw).expect("valid one-time signature");
        let digest = expected_said(sell, amount, least, until, nonce);
        assert_eq!(un(&s["uses"][0]["digest"]), wide(&digest)[..32]);
        assert_eq!(un(&s["tx"]), wide(&digest)[..32]);
        assert!(sig_ok(&word(&mine), nonce, &digest, &sig));

        // Mutating any approved order field invalidates the shown digest.
        let mut tampered = req.clone();
        tampered["update"]["what"]["order"]["least"] = json!((least - 1).to_string());
        assert!(sign(&tampered, &r["shown"]).is_err());
        let mut tampered_until = req.clone();
        tampered_until["update"]["until"] = json!((until + 1).to_string());
        assert!(sign(&tampered_until, &r["shown"]).is_err());
    }

    // Both limbs and the presence bit are part of approval and of the signature.
    let mut bounded = make(2, json!(["0", "1"]), None, false, 100, 1, 45);
    bounded["update"]["what"]["order"]["limit"] = json!(["13", "21"]);
    let reviewed = review(&bounded);
    assert!(text_of(&reviewed).contains(&((21u128 << 64) + 13).to_string()));
    let signed = sign(&bounded, &reviewed["shown"]).unwrap();
    let sig = Signature::from_bytes(&un(&signed["auth"][0])).unwrap();
    let digest = chain(&[inst, here_root, word(&market), [7, 2, 100, 1], [5000, 45, 2, 20], [13, 21, 0, 0]]);
    assert!(sig_ok(&word(&mine), 2, &digest, &sig));
    for altered in [json!(null), json!(["13", "0"]), json!(["12", "21"])] {
        bounded["update"]["what"]["order"]["limit"] = altered;
        assert!(sign(&bounded, &reviewed["shown"]).is_err());
    }

    // One order book, exact transaction receipts and exact actor legs.
    let mut take_txs = Vec::new();
    for (i, slip, cash, qty) in [
        (3u64, [7, 1_000_000, 100, 0, 1, 0, (-100i64) as u64, 0], -5000i64, -100i64),
        (4, [2, 40, 40, 40, 1_000_000, 0, 0, 0], -5040, 40),
        (5, [2, 40, 40, 40, 1_000_000, 0, 0, 0], -5040, 40),
        (6, [7, 1_000_000, 0, 0, 1, 40, 60, 0], -4960, 60),
        (7, [7, 1_000_000, 100_000, 0, 259, 0, (-100_000i64) as u64, 0], -5000, -100_000),
        (8, [6, 1_500_001, 100_000, 0, 260, (-150_001i64) as u64, 0, 0], -155_001, 0),
        (9, [7, 0, 0, 0, 259, 40, 60, 0], -4960, 60),
    ] {
        let mut req = make(i, json!([(i-1).to_string()]), None, false, 1, 1, 50);
        let kind = if i >= 7 { "sharedListing" } else { "listing" };
        req["update"]["what"] = json!({(kind):{"market":hex(&market),"asset":"7","slip":slip.map(|v|v.to_string())}});
        let r = review(&req);
        assert!(r["refused"].is_null(), "{r}");
        let signed = sign(&req, &r["shown"]).unwrap();
        let sig = Signature::from_bytes(&un(&signed["auth"][0])).unwrap();
        let salt = chain(&[slip[..4].try_into().unwrap(), slip[4..].try_into().unwrap(), [i, 0, 0, 0]]);
        let tx = solana2_wallet::engine::step::tx_of(&salt, &[], &[word(&market), here_root]);
        assert_eq!(signed["tx"], json!(hex(&solana2_wallet::engine::step::wide(&tx)[..32])));
        if slip[0] == 2 { take_txs.push(tx); }
        let com = [1, 0, 0, 0];
        let digest = chain(&[tx, here_root, com, [cash as u64, 7, qty as u64, 0], com, word(&mine), inst, [1, i, 50, 0]]);
        assert!(sig_ok(&word(&mine), i, &digest, &sig));
        for index in 0..8 {
            let mut bad = req.clone();
            bad["update"]["what"][kind]["slip"][index] = json!((slip[index] ^ 1).to_string());
            assert!(sign(&bad, &r["shown"]).is_err());
        }
    }
    assert_ne!(take_txs[0], take_txs[1], "equal takes at successive nonces must have distinct tx digests");

    // Proof-settled DarkLadder sweeps (`What::Sweep`) sign the exact two-leg step transaction
    // (`keys: [here, ladder]`) with `Signature::to_bytes_until(until)` for both buys and sells.
    for (i, buy, lamports, tokens, owner_lamports, owner_tokens) in [
        (6u64, true, 4_222_221u64, 1_000_000u64, -(4_222_221i64 + 5_000), 1_000_000i64),
        (7u64, false, 4_222_221u64, 1_000_000u64, 4_222_221i64 - 5_000, -1_000_000i64),
        (8u64, false, 1_000u64, 500u64, 1_000i64 - 5_000, -500i64),
    ] {
        let mut req = make(i, json!([(i - 1).to_string()]), None, false, 1, 1, 55);
        req["update"]["lamports"] = json!(lamports.to_string());
        req["update"]["what"] = json!({
            "sweep": { "ladder": hex(&market), "asset": "7", "buy": buy, "tokens": tokens.to_string() }
        });
        let r = review(&req);
        assert!(r["refused"].is_null(), "{r}");
        assert_eq!(r["title"], if buy { "Buy from the price ladder" } else { "Sell to the price ladder" });
        let signed = sign(&req, &r["shown"]).unwrap();
        assert!(signed["change"].is_null());
        let raw = un(&signed["auth"][0]);
        assert_eq!(raw.len(), Signature::BYTES + 8, "sweep signature must encode to_bytes_until");
        let sig = Signature::from_bytes(&raw[..Signature::BYTES]).unwrap();
        let until_bytes = u64::from_le_bytes(raw[Signature::BYTES..].try_into().unwrap());
        assert_eq!(until_bytes, 55);
        let salt = word(&[3; 32]);
        let tx = solana2_wallet::engine::step::tx_of(&salt, &[], &[here_root, word(&market)]);
        let com = [1, 0, 0, 0];
        let digest = chain(&[tx, here_root, com, [owner_lamports as u64, 7, owner_tokens as u64, 0], com, word(&mine), inst, [1, i, 55, 0]]);
        assert!(sig_ok(&word(&mine), i, &digest, &sig));
        assert_eq!(un(&signed["tx"]), wide(&tx)[..32]);

        // Mutating any approved sweep parameter invalidates `shown`.
        let mut flip_side = req.clone();
        flip_side["update"]["what"]["sweep"]["buy"] = json!(!buy);
        assert!(sign(&flip_side, &r["shown"]).is_err());
        let mut bad_tokens = req.clone();
        bad_tokens["update"]["what"]["sweep"]["tokens"] = json!((tokens + 1).to_string());
        assert!(sign(&bad_tokens, &r["shown"]).is_err());
        let mut bad_lamports = req.clone();
        bad_lamports["update"]["lamports"] = json!((lamports + 1).to_string());
        assert!(sign(&bad_lamports, &r["shown"]).is_err());
    }
    // Invalid sweep parameters (native asset, zero tokens, zero lamports, buy overflow) are refused before signing.
    for (asset, buy, lamports, tokens) in [
        ("0", true, 1000u64, 100u64),
        ("7", true, 1000u64, 0u64),
        ("7", false, 0u64, 100u64),
        ("7", true, (1u64 << 62) - 1000, 100u64),
    ] {
        let mut bad = make(0, json!([]), None, false, 1, 1, 55);
        bad["update"]["lamports"] = json!(lamports.to_string());
        bad["update"]["what"] = json!({
            "sweep": { "ladder": hex(&market), "asset": asset, "buy": buy, "tokens": tokens.to_string() }
        });
        assert_ne!(review(&bad)["refused"], Value::Null);
    }

    // Invalid parameters are refused before signing.
    let mut bad_lamports = make(0, json!([]), None, false, 100, 1, 10);
    bad_lamports["update"]["lamports"] = json!("1");
    assert_ne!(review(&bad_lamports)["refused"], Value::Null);
    let bad_zero = make(0, json!([]), None, false, 0, 0, 10);
    assert_ne!(review(&bad_zero)["refused"], Value::Null);

    // Nonce 0 already locally signed while on-chain nonce is still 0 -> forces key rotation to 1024 (no key reuse!).
    let stale = make(0, json!(["0"]), None, false, 5_000_000, 900_000, 50);
    let r = review(&stale);
    assert!(text_of(&r).contains("next key"), "{r}");
    let s = sign(&stale, &r["shown"]).unwrap();
    let change = &s["change"];
    assert!(!change.is_null());
    let next_vk = un(&change["next"]);
    let change_sig = Signature::from_bytes(&un(&change["auth"])).unwrap();
    assert_eq!(change_sig.nonce, 1_022);
    let change_digest = change_of(&word(&mine), &here_root, &word(&next_vk), 1_022, &inst)[1];
    assert!(sig_ok(&word(&mine), 1_022, &change_digest, &change_sig));
    let order_sig = Signature::from_bytes(&un(&s["auth"][0])).unwrap();
    assert_eq!(order_sig.nonce, 1_024);
    assert!(sig_ok(&word(&next_vk), 1_024, &expected_said(false, 5_000_000, 900_000, 50, 1_024), &order_sig));
    assert_eq!(s["uses"].as_array().unwrap().len(), 2);

    // Subsequent order at nonce 1025 under the rotated key needs no further rotation.
    let next_req = make(1_025, json!(["0", "1022", "1024"]), Some(&next_vk), false, 2_000_000, 400_000, 60);
    let next_s = sign(&next_req, &review(&next_req)["shown"]).unwrap();
    assert!(next_s["change"].is_null());
    let next_sig = Signature::from_bytes(&un(&next_s["auth"][0])).unwrap();
    assert_eq!(next_sig.nonce, 1_025);
    assert!(sig_ok(&word(&next_vk), 1_025, &expected_said(false, 2_000_000, 400_000, 60, 1_025), &next_sig));

    // If a prior key-roll already signed 1024 but ChangeKey never landed on-chain, return ChangeKey alone (auth: []) so 1024 is never reused.
    let aborted = make(0, json!(["0", "1022", "1024"]), None, false, 3_000_000, 500_000, 70);
    let aborted_s = sign(&aborted, &review(&aborted)["shown"]).unwrap();
    assert!(!aborted_s["change"].is_null());
    assert!(aborted_s["auth"].as_array().unwrap().is_empty());
    assert_eq!(aborted_s["uses"].as_array().unwrap().len(), 1);
    assert_eq!(aborted_s["uses"][0]["nonce"], json!("1022"));

    // Restored wallet with unknown history (`signed: null`) sends ChangeKey alone (`auth: []`) with a drawn choice
    // so two racing devices without history never sign conflicting orders at `next_first`.
    let restored = make(0, Value::Null, None, false, 1_000_000, 100_000, 80);
    let restored_shown = review(&restored)["shown"].clone();
    let restored_s1 = ask1("authorize", json!({ "request": restored, "pins": pins(), "shown": restored_shown, "random": hex(&[1; 32]) })).unwrap();
    let restored_s2 = ask1("authorize", json!({ "request": restored, "pins": pins(), "shown": restored_shown, "random": hex(&[2; 32]) })).unwrap();
    assert!(!restored_s1["change"].is_null() && restored_s1["auth"].as_array().unwrap().is_empty());
    assert_ne!(restored_s1["change"]["next"], restored_s2["change"]["next"], "two restored devices draw distinct next keys");

    // The first device's change is done, and the account is at 1,024 under its key. Each device has recorded its own change and nothing else.
    let key = un(&restored_s1["change"]["next"]);
    let nonce_of = |sig: &Value| Signature::from_bytes(&un(sig)).unwrap().nonce;
    let after = |now: u64, list: Vec<u64>, key: &[u8], amount: u64, choice: u8, r: u8| {
        let list: Vec<String> = list.iter().map(u64::to_string).collect();
        let mut q = make(now, json!(list), Some(key), false, amount, 100_000, 90);
        q["update"]["choice"] = json!(choice.to_string());
        ask1("authorize", json!({ "request": q, "pins": pins(), "shown": review(&q)["shown"], "random": hex(&[r; 32]) })).unwrap()
    };
    let (c1, c2) = (nonce_of(&restored_s1["change"]["auth"]), nonce_of(&restored_s2["change"]["auth"]));
    let a = after(1_024, vec![c1], &key, 1_000_000, 0, 3);
    // The other may have drawn the same key. So the device whose key it is draws once more, and then signs.
    assert!(!a["change"].is_null() && a["auth"].as_array().unwrap().is_empty());
    let a = after(2_048, vec![c1, nonce_of(&a["change"]["auth"])], &un(&a["change"]["next"]), 1_000_000, 0, 6);
    assert!(a["change"].is_null(), "a restored wallet signs after two changes");
    assert_eq!(nonce_of(&a["auth"][0]), 2_048);
    let b = after(1_024, vec![c2], &key, 2_000_000, 0, 4);
    assert!(!b["change"].is_null() && b["auth"].as_array().unwrap().is_empty(), "the other changes the key again and signs no order under this one");
    // Nor does it when it signed an order ahead, under a key that did not come, and the count fits.
    let ahead = after(1_025, vec![c2, 1_024], &key, 2_000_000, 0, 4);
    assert!(!ahead["change"].is_null() && ahead["auth"].as_array().unwrap().is_empty());
    // While a change is on its way, a try again is the same change and signs nothing ahead. Where that key is taken, the next choice is another.
    let vk0 = wide(&word(&mine))[..32].to_vec();
    let again = after(0, vec![c1], &vk0, 1_000_000, 0, 5);
    let taken = after(0, vec![c1], &vk0, 1_000_000, 1, 5);
    assert!(again["auth"].as_array().unwrap().is_empty() && taken["auth"].as_array().unwrap().is_empty());
    assert_eq!(again["change"], restored_s1["change"]);
    assert_ne!(again["change"]["next"], taken["change"]["next"]);

    // At 3/4 generation (`CHANGE_FROM = 768`), rotates automatically; at `LAST_KEY = 1023`, refuses.
    let due = make(768, json!(["767"]), None, false, 1_000_000, 100_000, 85);
    assert!(!sign(&due, &review(&due)["shown"]).unwrap()["change"].is_null());
    let exhausted = make(1_023, json!(["1022"]), None, false, 1_000_000, 100_000, 85);
    assert!(review(&exhausted)["refused"].as_str().unwrap().contains("ledger that has ended"));
}

/// Something done with the agent at `[7; 32]`.
fn deed(what: Value) -> Value {
    json!({ "agent": { "agent": hex(&[7; 32]), "deed": what } })
}
/// A letter that asks for 0.5 SOL and says "please?".
const LETTER: [&str; 3] = ["1", "500000000", "17844469762452592"];

/// Whoever signs a letter to an agent is shown its words, and signs those and no others.
#[test]
fn a_letter_to_an_agent_is_shown_and_signed_whole() {
    me();
    let of = |what: Value| { let mut u = update(deed(what)); u["update"]["fee"] = json!("0"); u };
    let u = of(json!({ "mail": { "words": LETTER } }));
    let r = review(&u);
    let text = text_of(&r);
    assert!(text.contains("Pays whoever has it read: 0.000005 SOL") && text.contains("Asks it for: 0.5 SOL") && text.contains("And says: please?"), "{text}");
    let digest = |u: &Value, shown: &Value| Ok::<_, String>(sign(u, shown)?["uses"][0]["digest"].clone());
    let signed = digest(&u, &r["shown"]).unwrap();
    // Another letter was not shown, and is another message when it is.
    let other = of(json!({ "mail": { "words": ["1", "500000001", LETTER[2]] } }));
    assert!(digest(&other, &r["shown"]).unwrap_err().contains("not the one that was shown"));
    assert_ne!(digest(&other, &review(&other)["shown"]).unwrap(), signed);
    // Words that are no text are shown as they are, and what is earned is no payment.
    assert!(text_of(&review(&of(json!({ "mail": { "words": ["2", "3"] } })))).contains("Its words: 2 3"));
    assert!(text_of(&review(&of(json!("crank")))).contains("Receives the letters' fees: 0.000005 SOL"));
    assert!(review(&update(deed(json!("fund"))))["refused"].as_str().unwrap().contains("no fee of its own"));
}

/// Into a contract with a bounty and out of one: the wallet signs its own part, and what it signs names the contract and which of the two pays.
#[test]
fn a_contract_is_named_in_what_the_wallet_signs() {
    me();
    let mine = un(&one_time());
    let here = ask1("accountAt", json!({ "key": hex(&mine) })).unwrap();
    let mut digests = Vec::new();
    for (kind, says) in [("fund", "Pays: 0.000005 SOL"), ("earn", "Receives: 0.000005 SOL")] {
        for contract in [[5; 32], [7; 32]] {
            let u = update(json!({ kind: { "contract": hex(&contract) } }));
            let r = review(&u);
            assert!(r["refused"].is_null() && text_of(&r).contains(says), "{}", text_of(&r));
            let s = sign(&u, &r["shown"]).unwrap();
            assert_eq!((&s["from"], &s["to"], s["uses"].as_array().unwrap().len()), (&here, &Value::Null, 1));
            let mut other = u.clone();
            other["update"]["what"][kind]["contract"] = json!(hex(&[9; 32]));
            assert!(sign(&other, &r["shown"]).unwrap_err().contains("not the one that was shown"));
            digests.push(s["uses"][0]["digest"].as_str().unwrap().to_owned());
        }
    }
    digests.sort();
    digests.dedup();
    assert_eq!(digests.len(), 4);
}

#[test]
fn guardians_recover_at_their_lane_alone() {
    let me = me();
    let r = guardian_line("release1");
    let check = |lane: &str, slot: &str, seed: &str| {
        let mut before = guarded(&me, json!("spend"))["guarded"]["before"].clone();
        before["slots"][0]["request"]["lane"] = json!(lane);
        let release = json!({ "guardian": 0, "seed": seed, "keyHash": &r[128..192], "index": 1, "siblings": [&r[192..256], &r[256..320], &r[320..384]] });
        ask1("recovery", json!({ "policy": policy(&me), "before": before, "poster": 0, "slot": slot, "releases": [release] })).unwrap()
    };
    let good = check("1", "150", &r[..128]);
    assert_eq!((&good["why"], &good["refused"][0]), (&Value::Null, &Value::Null));
    assert_eq!(good["after"].as_str().unwrap().len(), 100);
    assert!(check("1", "149", &r[..128])["why"].as_str().unwrap().contains("do not satisfy"));
    assert!(check("1", "60", &r[..128])["why"].as_str().unwrap().contains("delay"));
    assert!(check("2", "150", &r[..128])["refused"][0].is_string());
    assert!(check("1", "150", &"06".repeat(64))["refused"][0].is_string());
}

/// What `panzk-zkvm`'s test `solana_squared_wallet_ext` checks with the receiver's code: digests and signatures of this module.
#[test]
fn vectors_for_the_receiver() {
    let me = me();
    let mut lines = vec![format!("public_key {}", me["pqPublicKey"].as_str().unwrap()), format!("ed25519 {}", me["publicKey"].as_str().unwrap())];
    let mut vector = |name: &str, request: Value| {
        let r = review(&request);
        assert_eq!(r["refused"], Value::Null, "{name}");
        let s = sign(&request, &r["shown"]).unwrap();
        lines.push(format!("{name} {} {}", s["signedDigest"].as_str().unwrap(), s["signature"].as_str().unwrap()));
    };
    vector("step_leg", leg(&me));
    vector("rights_leg", rights_leg(&me));
    let mut kernel = leg(&me);
    kernel["leg"]["ledger"] = json!("kernel");
    // A message of the instance `[11; 50]` that pays 5 lamports above.
    let (_, m) = message(&me, *b"SolanaSquared bridge program v1.", &[&[1][..], &5u64.to_le_bytes(), &[5; 32]].concat(), &[0]);
    let mut m = m;
    m[4 + 4 * 32..4 + 4 * 32 + 24].copy_from_slice(&[11; 24]);
    kernel["leg"]["tx"] = json!({ "message": { "message": hex(&m) } });
    vector("kernel_leg", kernel);
    for (name, ledger) in [("kernel_handover", "kernel"), ("step_handover", "step")] {
        let next = json!({ "treasury": { "interface": hex(&[1; 50]), "unit": "5000", "count": "4", "circuit": hex(&[2; 50]), "owner": me["publicKey"] } });
        vector(name, json!({ "handover": { "ledger": ledger, "scheme": "ed25519", "key": hex(&[&[2; 32][..], &[0; 18]].concat()), "nonce": "9", "next": next } }));
    }
    vector("guarded_freeze", guarded(&me, json!("freeze")));
    // Of each one-time key that signed: what it signed, the key's root, and the signature's digest.
    let mine = one_time();
    let other = opens(6)["key"].clone();
    let here = ask1("accountAt", json!({ "key": mine })).unwrap();
    // It was signed for before, so its next nonce is known and not drawn.
    let mut again = link("1");
    again["link"]["signed"] = json!(["0", "1"]);
    for (name, what) in [("update_leave", json!({ "leave": { "to": hex(&[5; 32]) } })), ("update_give", json!({ "give": link("0") })), ("update_take", json!({ "take": again })),
        ("update_agent_mail", deed(json!({ "mail": { "words": LETTER } }))), ("update_agent_fund", deed(json!("fund"))), ("update_agent_crank", deed(json!("crank"))),
        ("update_agent_collect", deed(json!({ "collect": { "place": "2", "last": "77" } })))] {
        let mut u = update(what);
        if name.starts_with("update_agent") {
            u["update"]["fee"] = json!("0");
        }
        let s = sign(&u, &review(&u)["shown"]).unwrap();
        let each = s["uses"].as_array().unwrap().iter().zip(s["auth"].as_array().unwrap()).map(|(u, a)| {
            let key = if u["account"] == here { &mine } else { &other };
            format!(" {} {} {}", u["digest"].as_str().unwrap(), key.as_str().unwrap(), hex(&digest50(b"signature", &[&un(a)])))
        });
        lines.push(name.to_string() + &each.collect::<String>());
    }
    lines.push(format!("message {}", hex(&m)));
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixtures/vectors.txt");
    let made = lines.join("\n") + "\n";
    if std::env::var_os("WRITE_FIXTURES").is_some() {
        std::fs::write(file, &made).unwrap();
    }
    assert!(std::fs::read_to_string(file).unwrap() == made, "fixtures/vectors.txt: run with WRITE_FIXTURES=1");
}

/// A piece of the studio is opened by its holder's wallet alone; what moves it is proved from a job that is left when the user has approved, and a piece of somebody else is
/// refused before that.
#[test]
fn a_piece_is_its_holders_to_open_and_to_give() {
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::{Address, Wallet};
    use solana2_wallet::engine::held::{Envelope, MoveJob, Record, art, bytes4, digest, words4};
    me();
    let unhex = |s: &str| -> Vec<u8> { s.as_bytes().chunks(2).map(|c| u8::from_str_radix(std::str::from_utf8(c).unwrap(), 16).unwrap()).collect() };
    let address = |nonce: &str| -> Address { Address(unhex(ask1("address", json!({ "nonce": nonce })).unwrap()["address"].as_str().unwrap()).try_into().unwrap()) };
    let (content, traits, salt) = ([1, 2, 3, 4], 0x0304_0501, [5, 6, 7, 8]);
    let piece = |to: &Address, m: u8| {
        let (envelope, holder) = Envelope::seal(to, &content, traits, &salt, &[m; 32]).unwrap();
        let record = Record { kind: 1, art: [1; 50], traits: digest(&art::trait_commit(traits, &salt)), cipher: [2; 50], content: digest(&art::key_commit(&content)), shown: false, holder, moves: 0 };
        let (mut r, mut e) = (vec![], vec![]);
        record.write(&mut r);
        envelope.write(&mut e);
        json!({ "number": m.to_string(), "record": hex(&r), "envelope": hex(&e) })
    };
    let friend = Wallet::from_seed(&[9; 32], &pool5_pk_prf(&[8; 32]));
    let theirs = friend.address(&friend.index(&[1; 8]));
    let (mine, other) = (piece(&address("5"), 3), piece(&theirs, 4));
    let held = ask1("pieces", json!({ "pieces": [other, mine] })).unwrap();
    assert_eq!(held, json!([{ "number": "3", "contentKey": hex(&bytes4(&content)), "traitWord": traits.to_string(), "traitSalt": hex(&bytes4(&salt)) }]));

    let give = |piece: &Value| json!({ "piece": { "piece": piece, "to": hex(&theirs.0), "level": "0" } });
    assert!(review(&give(&other))["refused"].as_str().unwrap().contains("does not hold"));
    let request = give(&mine);
    let r = review(&request);
    assert_eq!((&r["refused"], r["title"].as_str().unwrap()), (&Value::Null, "Give a piece away"));
    assert!(sign(&give(&piece(&address("6"), 3)), &r["shown"]).is_err(), "another piece than the one that was shown");
    sign(&request, &r["shown"]).unwrap();
    let job = MoveJob::from_bytes(&take_job().expect("a job")).expect("a move");
    assert_eq!((job.number, job.before.moves, job.held.content_key, job.to.0 == theirs.0, job.level), (3, 0, content, true, 0));
    // What `gen_art_move` writes of the job's private input is the holder's tag.
    let owner = art::owner_root(&words4(&job.sk), &words4(&job.held.guard));
    assert_eq!(digest(&art::holder(&owner, &job.held.blind)), job.before.holder);
    assert!(take_job().is_none(), "a job is given once");
}

/// The hall of three goods as a node tells of it.
fn hall() -> Value {
    json!({ "goods": [{ "asset": "9001", "name": "GPU hour" }, { "asset": "9002", "name": "Memory hour" }, { "asset": "9003", "name": "Transfer" }],
        "level": "1000000", "levels": 256, "most": "255", "start": "0", "open": "3", "clear": "1000" })
}

fn basket(sell: bool, first: u8, last: u8) -> Value {
    let at = [&[0xd3u8][..], &[0xd4], &[0xd5], &[0xd6]].map(|b| hex(&[b[0]; 32]));
    let nonces: Vec<_> = (0..if sell { usize::from(last.saturating_sub(first)) + 1 } else { 1 }).map(|i| (2 + i).to_string()).collect();
    json!({ "basket": { "at": at[0], "stores": at[1..], "hall": hall(), "batch": "4", "limit": "75", "lots": "3", "sell": sell, "first": first, "last": last,
        "salt": hex(&[7; 24]), "fee": "5000", "nonces": nonces, "slot": "13" } })
}

#[test]
fn an_order_of_the_hall_shows_what_it_costs_at_its_worst() {
    me();
    let g = basket(false, 0, 2);
    let r = review(&g);
    assert_eq!(r["refused"], Value::Null, "{r}");
    let text = text_of(&r);
    for says in ["3 bundles, each of one GPU hour, Memory hour and Transfer", "never get a part of a bundle", "Costs at most: 0.225 SOL: 0.075 SOL for each bundle", "closes at slot 15", "Everybody sees"] {
        assert!(text.contains(says), "{says}: {text}");
    }
    assert_eq!(sign(&g, &r["shown"]).unwrap()["signatures"].as_array().unwrap().len(), 1);
    // Every field that the ledger reads is signed.
    for (at, v) in [
        ("limit", json!("74")), ("lots", json!("2")), ("last", json!(1)), ("salt", json!(hex(&[8; 24]))), ("fee", json!("0")), ("nonces", json!(["3"])), ("slot", json!("14")),
        ("at", json!(hex(&[1; 32]))), ("batch", json!("5")), ("hall/level", json!("1000001")), ("hall/open", json!("4")),
    ] {
        let mut other = g.clone();
        *other.pointer_mut(&format!("/basket/{at}")).unwrap() = v;
        let o = review(&other);
        assert!(o["refused"].is_null() && o["shown"] != r["shown"], "{at}: {o}");
    }
    // A bundle for sale is signed good by good, and all of it is shown.
    let b = basket(true, 0, 2);
    let r = review(&b);
    let text = text_of(&r);
    for says in ["Sells up to: 3 bundles, each of one GPU hour, Memory hour and Transfer", "For each bundle, at least: 0.075 SOL", "you never sell a part of a bundle", "comes back to you, and you keep the bundle's price"] {
        assert!(text.contains(says), "{says}: {text}");
    }
    let signed = sign(&b, &r["shown"]).unwrap()["signatures"].as_array().unwrap().clone();
    assert!(signed.len() == 3 && signed[0] != signed[1] && signed[1] != signed[2]);
    // What is no order there: one paid from another number of accounts, a batch that is over, a price off the table.
    let refused = |v: Value| review(&v)["refused"].as_str().unwrap_or_else(|| panic!("{v}")).to_string();
    assert!(refused({ let mut v = basket(true, 0, 2); v["basket"]["nonces"] = json!(["2"]); v }).contains("another number of accounts"));
    let with = |at: &str, x: Value| { let mut v = basket(false, 0, 2); v["basket"][at] = x; v };
    assert!(refused(with("slot", json!("15"))).contains("closed"));
    assert!(refused(with("limit", json!("256"))).contains("does not take") && refused(with("last", json!(3))).contains("does not take"));
    assert!(text_of(&review(&basket(true, 1, 1))).contains("Sells up to: 3 of Memory hour"));
}

/// Four seats that orders are sealed to, three of which open them, and what a node tells a sender of them.
struct Seats {
    setup: Setup,
    admitted: Vec<Admitted>,
    secrets: Vec<Vec<Secret>>,
    told: Value,
    pins: Value,
}

const LANE: ([u8; 32], u64) = ([8; 32], 41);

fn seats() -> Seats {
    let (setup, epoch) = (Setup::new([5; 32], 4).unwrap(), Epoch { number: 0, first_slot: 0, slots: EPOCH_SLOTS });
    let (mut admitted, mut secrets) = (vec![], vec![]);
    for i in 0..4 {
        let (posted, own) = setup.register_seeded(&epoch, i, [i as u8 + 1; 32]).unwrap();
        admitted.push(setup.admit(&epoch, i, &posted).unwrap());
        secrets.push(own);
    }
    let trees: Vec<EpochTree> = admitted.iter().map(|a| EpochTree::new(&setup, a)).collect();
    let of = Sealers { seed: [5; 32], roots: trees.iter().map(EpochTree::root).collect(), threshold: 3 };
    let lane = Lane { instance: LANE.0, epoch: 0, seq: LANE.1, round: 0 }.bytes();
    let id = batch_id(&lane, &[6; 50]);
    let column = |t: &EpochTree| {
        let c = t.open_silent_column(&setup, 0, &id).unwrap();
        json!({ "member": c.member, "key": hex(&c.u_bytes), "path": hex(c.path.as_flattened()) })
    };
    let told = json!({ "lane": hex(&lane), "anchor": hex(&[6; 50]), "pair": 0, "columns": trees.iter().map(column).collect::<Vec<_>>(),
        "sealers": { "seed": hex(&of.seed), "roots": of.roots.iter().map(|r| hex(r)).collect::<Vec<_>>(), "threshold": 3 } });
    let mut pins = pins();
    pins["sealers"] = json!(hex(&of.digest()));
    Seats { setup, admitted, secrets, told, pins }
}

/// What a wallet seals is opened by the seats' keys to the order that was shown, with the signatures the ledger asks for; and nothing of it is seen before.
#[test]
fn a_sealed_order_is_read_by_the_seats_alone() {
    let me = me();
    let mut s = seats();
    let sealed = |sell: bool, first: u8, last: u8| {
        let mut b = basket(sell, first, last)["basket"].clone();
        (b["fee"], b["slot"]) = (json!("0"), json!("14"));
        // The fee is paid before the order: the first account has one update more then.
        let nonce = if sell { json!("9") } else { json!("1") };
        let mut v = s.told.clone();
        let more = json!({ "basket": b, "prices": { "byte": "10", "bit": "1", "margin": "1000" }, "bits": "4096", "nonce": nonce });
        v.as_object_mut().unwrap().extend(more.as_object().unwrap().clone());
        json!({ "sealedBasket": v })
    };
    let look = |v: &Value, pins: &Value| ask1("review", json!({ "request": v, "pins": pins })).unwrap();
    let mut low = sealed(false, 0, 2);
    low["sealedBasket"]["maxFee"] = json!("1");
    assert_ne!(look(&low, &s.pins)["refused"], Value::Null);
    let mut made = vec![];
    for (sell, first, last) in [(false, 0, 2), (true, 0, 2), (true, 1, 1)] {
        let v = sealed(sell, first, last);
        let r = look(&v, &s.pins);
        assert_eq!(r["refused"], Value::Null, "{r}");
        let text = text_of(&r);
        assert!(text.contains("4 seats, of which 3 together open it") && text.contains("Fee, filled or not") && text.contains("If it did not open"), "{text}");
        let got = ask1("authorize", json!({ "request": v, "pins": s.pins, "shown": r["shown"], "random": hex(&[1 + first; 32]) })).unwrap();
        made.push((v, got));
    }
    // The orders are of one length, and nothing of the plaintext is in them.
    let order = |g: &Value| g["order"].as_str().unwrap().to_string();
    assert!(made.iter().all(|m| order(&m.1).len() == order(&made[0].1).len() && !order(&m.1).contains(&hex(b"basket"))));

    let text = |v: &Value| v.as_str().unwrap().to_string();
    let raw: Vec<u8> = order(&made[1].1).as_bytes().chunks(2).map(|c| u8::from_str_radix(std::str::from_utf8(c).unwrap(), 16).unwrap()).collect();
    let (ticket, len) = (u32::from_le_bytes(raw[..4].try_into().unwrap()), u32::from_le_bytes(raw[36..40].try_into().unwrap()) as usize);
    let ciphertext = &raw[40..40 + len];
    // Compare the quote to the size of the actual ciphertext and the
    // opening threshold. A generous cap alone cannot repair a wrong quote.
    let mut quoted = made[1].0.clone();
    let bytes = len + 256;
    let cost = 10 * bytes + 1;
    let fee = cost + cost.div_ceil(10);
    let reserve = 10 * s.setup.key_set_len(3);
    quoted["sealedBasket"]["maxFee"] = json!((fee + reserve).to_string());
    quoted["sealedBasket"]["quote"] = json!({ "bytes": bytes.to_string(), "traceBits": "4096", "fee": fee.to_string(), "reserve": reserve.to_string() });
    assert_eq!(look(&quoted, &s.pins)["refused"], Value::Null);
    for field in ["bytes", "traceBits", "fee", "reserve"] {
        let mut wrong = quoted.clone();
        wrong["sealedBasket"]["quote"][field] = json!("0");
        assert!(look(&wrong, &s.pins)["refused"].is_string(), "{field}");
    }
    quoted["sealedBasket"]["maxFee"] = json!((fee + reserve + 1).to_string());
    assert!(look(&quoted, &s.pins)["refused"].is_string());
    let lane = Lane { instance: LANE.0, epoch: 0, seq: LANE.1, round: 0 };
    let payer: [u8; 32] = raw[4..36].try_into().unwrap();
    assert_eq!((ticket, hex(&payer)), (slot_ticket(&lane, &[6; 50], &payer), text(&me["publicKey"])));
    // Three seats' keys for the batch open it.
    let id = batch_id(&lane.bytes(), &[6; 50]);
    let releases: Vec<Release> = s.secrets[1..].iter_mut().map(|l| l.remove(0).release(&id)).collect();
    let com = s.setup.committee_for_batch(LANE.1, 0, &s.admitted, 3, Sealers::mode(3)).unwrap();
    let (_, plain) = com.combine(&id, &releases).unwrap().open(ciphertext).unwrap();
    assert!(com.combine(&id, &releases[..2]).is_err());
    let held = Payload::from_bytes(&plain[32..]).unwrap();
    let act: Value = serde_json::from_slice(&held.message).unwrap();
    assert_eq!((&act["kind"], &act["act"]["act"], &act["act"]["sell"], &act["act"]["basket"], &act["act"]["lots"]), (&json!("market"), &json!("basket"), &json!(true), &json!([0, 2]), &json!(3)));
    // The signatures inside are those of the same order in the open.
    let open = { let mut b = json!({ "basket": made[1].0["sealedBasket"]["basket"] }); b["basket"]["slot"] = json!("14"); b };
    let r = look(&open, &s.pins);
    assert_eq!(act["act"]["signatures"], ask1("authorize", json!({ "request": open, "pins": s.pins, "shown": r["shown"], "random": hex(&[2; 32]) })).unwrap()["signatures"]);

    // Another committee than the one that the wallet pinned, another ledger's round, a slot in which others could still answer, a fee inside, or the nonce of before the fee.
    let but = |at: &str, x: Value| { let mut v = made[0].0.clone(); *v.pointer_mut(&format!("/sealedBasket/{at}")).unwrap() = x; look(&v, &s.pins)["refused"].as_str().unwrap_or_else(|| panic!("{at}")).to_string() };
    assert!(but("sealers/threshold", json!(2)).contains("could read the order now") && but("sealers/seed", json!(hex(&[4; 32]))).contains("could read the order now"));
    assert!(but("lane", json!(hex(&Lane { instance: [9; 32], ..lane }.bytes()))).contains("another ledger"));
    assert!(but("basket/slot", json!("13")).contains("last slot") && but("basket/slot", json!("15")).contains("last slot"));
    assert!(but("basket/fee", json!("1")).contains("not paid before") && but("nonce", json!("2")).contains("not paid before"));
    let nobody = { let mut p = s.pins.clone(); p["sealers"] = Value::Null; p };
    assert!(!look(&made[0].0, &nobody)["refused"].is_null());
    // Keys that are not under the pinned roots: nothing is sealed to them.
    let mut v = made[0].0.clone();
    v["sealedBasket"]["columns"][0]["key"] = v["sealedBasket"]["columns"][1]["key"].clone();
    let r = look(&v, &s.pins);
    let got = ask1("authorize", json!({ "request": v, "pins": s.pins, "shown": r["shown"], "random": hex(&[1; 32]) }));
    assert!(got.unwrap_err().contains("not those of the network's committee"));

    // Pair 255 (last pair of window 0) still seals under the pinned digest without a certificate.
    let trees0: Vec<EpochTree> = s.admitted.iter().map(|a| EpochTree::new(&s.setup, a)).collect();
    let cols255: Vec<Value> = trees0.iter().map(|t| {
        let c = t.open_silent_column(&s.setup, EPOCH_SLOTS - 1, &id).unwrap();
        json!({ "member": c.member, "key": hex(&c.u_bytes), "path": hex(c.path.as_flattened()) })
    }).collect();
    let mut v255 = made[0].0.clone();
    v255["sealedBasket"]["pair"] = json!(EPOCH_SLOTS as u32 - 1);
    v255["sealedBasket"]["columns"] = json!(cols255);
    let r255 = look(&v255, &s.pins);
    assert_eq!(r255["refused"], Value::Null, "{r255}");
    let got255 = ask1("authorize", json!({ "request": v255, "pins": s.pins, "shown": r255["shown"], "random": hex(&[11; 32]) })).unwrap();
    let raw255: Vec<u8> = got255["order"].as_str().unwrap().as_bytes().chunks(2)
        .map(|c| u8::from_str_radix(std::str::from_utf8(c).unwrap(), 16).unwrap()).collect();
    let len255 = u32::from_le_bytes(raw255[36..40].try_into().unwrap()) as usize;
    let com255 = s.setup.committee_for_window_batch(LANE.1, EPOCH_SLOTS - 1, &s.admitted, 3, Sealers::mode(3)).unwrap();
    let rel255: Vec<Release> = s.secrets[1..].iter_mut().map(|l| l.pop().unwrap().release(&id)).collect();
    assert!(com255.combine(&id, &rel255[..2]).is_err());
    let (_, plain255) = com255.combine(&id, &rel255).unwrap().open(&raw255[40..40 + len255]).unwrap();
    assert!(Payload::from_bytes(&plain255[32..]).is_some());
}

#[test]
fn a_sealed_basket_crosses_a_certified_partial_slot_window() {
    me();
    let setup = Setup::new([5; 32], 4).unwrap();
    let first_sealers = Sealers { seed: [5; 32], roots: [[1; 32], [2; 32], [3; 32], [4; 32]].to_vec(), threshold: 3 };
    let keys = committee(10);
    let anchor = roster(&keys, 0, [0; 32], [0; 32]);
    let mut pins = pins();
    pins["sealers"] = json!(hex(&first_sealers.digest()));
    pins["anchor"] = json!(hex(&anchor.to_bytes()));

    let encode_cert = |c: &Certificate| {
        let mut out = vec![c.members.len() as u8, c.signatures.len() as u8];
        out.extend(c.members.as_flattened());
        out.push(!c.stakes.is_empty() as u8);
        c.stakes.iter().for_each(|w| out.extend(w.to_le_bytes()));
        c.signatures.iter().for_each(|(i, sig)| { out.push(*i as u8); out.extend(sig); });
        out
    };
    let make_req = |told: Value| {
        let mut b = basket(false, 0, 2)["basket"].clone();
        (b["fee"], b["slot"]) = (json!("0"), json!("14"));
        let mut v = told;
        let more = json!({ "basket": b, "prices": { "byte": "10", "bit": "1", "margin": "1000" }, "bits": "4096", "nonce": "1" });
        v.as_object_mut().unwrap().extend(more.as_object().unwrap().clone());
        json!({ "sealedBasket": v })
    };
    let look = |v: &Value, p: &Value| ask1("review", json!({ "request": v, "pins": p })).unwrap();
    let open_order = |req: &Value, p: &Value, rand_byte: u8| {
        let r = look(req, p);
        assert_eq!(r["refused"], Value::Null, "{r}");
        let got = ask1("authorize", json!({ "request": req, "pins": p, "shown": r["shown"], "random": hex(&[rand_byte; 32]) })).unwrap();
        let raw: Vec<u8> = got["order"].as_str().unwrap().as_bytes().chunks(2)
            .map(|c| u8::from_str_radix(std::str::from_utf8(c).unwrap(), 16).unwrap()).collect();
        let len = u32::from_le_bytes(raw[36..40].try_into().unwrap()) as usize;
        raw[40..40 + len].to_vec()
    };

    // Pair 256 (first pair of window 1) with seat 1 absent: needs quorum certificate over window_word.
    let lane = Lane { instance: LANE.0, epoch: 0, seq: LANE.1, round: 0 };
    let id = batch_id(&lane.bytes(), &[6; 50]);
    let epoch1 = Epoch { number: 0, first_slot: EPOCH_SLOTS as u64, slots: EPOCH_SLOTS };
    let (mut admitted1, mut secrets1, mut trees1) = (vec![], vec![], vec![]);
    let mut roots1 = vec![ABSENT; 4];
    for i in [0usize, 2, 3] {
        let (posted, own) = setup.register_seeded(&epoch1, i, [i as u8 + 41; 32]).unwrap();
        let adm = setup.admit(&epoch1, i, &posted).unwrap();
        let tree = EpochTree::new(&setup, &adm);
        roots1[i] = tree.root();
        admitted1.push(adm);
        secrets1.push(own);
        trees1.push(tree);
    }
    let next_sealers = Sealers { seed: [5; 32], roots: roots1.clone(), threshold: 3 };
    let word1 = window_word(&first_sealers.digest(), &anchor.instance, anchor.epoch, 1, &next_sealers);
    let cert1 = encode_cert(&certificate(&keys, &word1, &[0, 2, 3]));
    let cols1: Vec<Value> = trees1.iter().map(|t| {
        let c = t.open_silent_column(&setup, 0, &id).unwrap();
        json!({ "member": c.member, "key": hex(&c.u_bytes), "path": hex(c.path.as_flattened()) })
    }).collect();
    let told256 = json!({
        "lane": hex(&lane.bytes()), "anchor": hex(&[6; 50]), "pair": EPOCH_SLOTS as u32, "columns": cols1,
        "sealers": { "seed": hex(&next_sealers.seed), "roots": roots1.iter().map(|r| hex(r)).collect::<Vec<_>>(), "threshold": 3, "certificate": hex(&cert1) }
    });
    let req256 = make_req(told256);
    let ct256 = open_order(&req256, &pins, 12);
    let com256 = setup.committee_for_window_batch(LANE.1, 0, &admitted1, 3, Sealers::mode(3)).unwrap();
    let rel256: Vec<Release> = secrets1.iter_mut().map(|l| l.remove(0).release(&id)).collect();
    assert!(com256.combine(&id, &rel256[..2]).is_err());
    let (_, plain256) = com256.combine(&id, &rel256).unwrap().open(&ct256).unwrap();
    let held256 = Payload::from_bytes(&plain256[32..]).unwrap();
    let act256: Value = serde_json::from_slice(&held256.message).unwrap();
    assert_eq!((&act256["kind"], &act256["act"]["act"], &act256["act"]["lots"]), (&json!("market"), &json!("basket"), &json!(3)));

    // Reject missing cert, trailing cert bytes, mutated threshold/root/absence/window/epoch/instance/anchor.
    let mut no_cert = req256.clone();
    no_cert["sealedBasket"]["sealers"].as_object_mut().unwrap().remove("certificate");
    assert!(look(&no_cert, &pins)["refused"].as_str().unwrap().contains("missing slot window certificate"));

    let mut trailing = req256.clone();
    trailing["sealedBasket"]["sealers"]["certificate"] = json!(format!("{}00", hex(&cert1)));
    assert!(look(&trailing, &pins)["refused"].as_str().unwrap().contains("invalid slot window certificate"));

    let mut bad_threshold = req256.clone();
    bad_threshold["sealedBasket"]["sealers"]["threshold"] = json!(2);
    assert!(look(&bad_threshold, &pins)["refused"].as_str().unwrap().contains("could read the order now"));

    let mut bad_root = req256.clone();
    bad_root["sealedBasket"]["sealers"]["roots"][0] = json!(hex(&[0xaa; 32]));
    assert!(look(&bad_root, &pins)["refused"].as_str().unwrap().contains("could read the order now"));

    let mut bad_absent = req256.clone();
    let r2 = bad_absent["sealedBasket"]["sealers"]["roots"][2].clone();
    bad_absent["sealedBasket"]["sealers"]["roots"][1] = r2;
    bad_absent["sealedBasket"]["sealers"]["roots"][2] = json!(hex(&ABSENT));
    assert!(look(&bad_absent, &pins)["refused"].as_str().unwrap().contains("could read the order now"));

    let mut bad_window = req256.clone();
    bad_window["sealedBasket"]["pair"] = json!(2 * EPOCH_SLOTS as u32);
    assert!(look(&bad_window, &pins)["refused"].as_str().unwrap().contains("could read the order now"));

    let mut bad_epoch = req256.clone();
    bad_epoch["sealedBasket"]["lane"] = json!(hex(&Lane { epoch: 1, ..lane }.bytes()));
    assert!(look(&bad_epoch, &pins)["refused"].as_str().unwrap().contains("could read the order now"));

    let mut bad_instance = req256.clone();
    bad_instance["sealedBasket"]["lane"] = json!(hex(&Lane { instance: [9; 32], ..lane }.bytes()));
    assert!(look(&bad_instance, &pins)["refused"].as_str().unwrap().contains("another ledger"));

    let mut bad_anchor_pins = pins.clone();
    bad_anchor_pins["anchor"] = json!(hex(&roster(&committee(20), 0, [0; 32], [0; 32]).to_bytes()));
    assert!(look(&req256, &bad_anchor_pins)["refused"].as_str().unwrap().contains("could read the order now"));

    // A partial Merkle path is refused cleanly instead of panicking or silently truncating.
    let mut bad_path = req256.clone();
    bad_path["sealedBasket"]["columns"][0]["path"] = json!("aa");
    let r = look(&bad_path, &pins);
    assert_eq!(r["refused"], Value::Null);
    let err = ask1("authorize", json!({ "request": bad_path, "pins": pins, "shown": r["shown"], "random": hex(&[13; 32]) })).unwrap_err();
    assert!(err.contains("partial slot path"), "{err}");
}

/// What these tests make the wallet's key for a ticket of.
const NONCE: [u8; 32] = [0x4e; 32];

/// The word of the seats `who` of the committee `seats`, which `handoffs` lead to, that the ticket `name` is the key's that the open wallet makes of [`NONCE`].
fn lease(seats: &[SigningKey], name: &TicketName, handoffs: &[u8], who: &[usize]) -> Value {
    let owner: [u8; 32] = un(&ask1("ticketOwner", json!({ "nonce": hex(&NONCE) })).unwrap()).try_into().unwrap();
    let word = name.lease_word(&owner);
    json!({
        "owner": hex(&owner), "handoffs": hex(handoffs), "members": seats.iter().map(|k| hex(k.verifying_key().as_bytes())).collect::<Vec<_>>(),
        "signatures": who.iter().map(|&i| json!({ "member": i, "signature": hex(&seats[i].sign(&word).to_bytes()) })).collect::<Vec<_>>(),
    })
}

/// Four seats with a slab of eight tickets, of which `ticket` is given out to the open wallet by three of them, and the pins of a network that has them.
fn slab(ticket: u32) -> (Setup, TicketSlab, Vec<GgmTicketMaster>, Value, Value) {
    let setup = Setup::new_single_use([5; 32], 4).unwrap();
    let masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 3, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, 9, 8).unwrap()).collect();
    let slab = TicketSlab { seed: [5; 32], epoch: 3, slab_id: 9, tickets: 8, threshold: 3, roots: trees.iter().map(|t| t.root()).collect() };
    let columns: Vec<_> = trees.iter().map(|t| t.open_column(ticket).unwrap()).map(|c| json!({ "member": c.member, "key": hex(&c.u_bytes), "path": hex(c.path.as_flattened()) })).collect();
    let mut told = json!({ "ticket": ticket, "columns": columns, "slab": { "seed": hex(&slab.seed), "epoch": "3", "slab": 9, "tickets": 8, "threshold": 3, "roots": slab.roots.iter().map(|r| hex(r)).collect::<Vec<_>>() } });
    let mut pins = pins();
    pins["tickets"] = json!(hex(&slab.digest()));
    // The pinned committee is the slab's: no hand-over leads to it.
    let (seats, entry) = (committee(30), roster(&committee(30), 3, [0; 32], [0; 32]));
    pins["anchor"] = json!(hex(&entry.to_bytes()));
    told["lease"] = lease(&seats, &TicketName { vault: entry.instance, epoch: 3, slab_id: 9, ticket_j: ticket }, &[0], &[0, 1, 2]);
    told["nonce"] = json!(hex(&NONCE));
    (setup, slab, masters, told, pins)
}

/// Where the seats vote for stake the pinned entry names their stakes. The wallet takes a ticket from a node that says the same ones, and from no other.
#[test]
fn a_ticket_of_seats_with_stakes_is_taken_with_their_stakes() {
    me();
    let (_, _, _, told, mut pins) = slab(5);
    let members: Vec<[u8; 32]> = committee(30).iter().map(|k| k.verifying_key().to_bytes()).collect();
    let entry = Handoff { members_root: solana2_wallet::engine::operator::roster_root(&members, &[30, 25, 25, 20]), ..roster(&committee(30), 3, [0; 32], [0; 32]) };
    pins["anchor"] = json!(hex(&entry.to_bytes()));
    let refused = |stakes: Option<Value>| {
        let mut v = told.clone();
        (v["holds"], v["token"]) = (json!({ "name": { "transaction": hex(&[0xaa; 70]) } }), Value::Null);
        stakes.into_iter().for_each(|s| v["lease"]["stakes"] = s);
        ask1("review", json!({ "request": { "submitSealedEnvelope": v }, "pins": pins })).unwrap()["refused"].clone()
    };
    assert_eq!(refused(Some(json!(["30", "25", "25", "20"]))), Value::Null);
    for other in [None, Some(json!([])), Some(json!(["25", "25", "25", "25"])), Some(json!(["30", "25", "25"]))] {
        assert!(refused(other.clone()).as_str().is_some_and(|w| w.contains("given to this wallet alone")), "{other:?}");
    }
}

/// What a wallet puts in an envelope is read by the seats together, once they give out their keys for its ticket, and is what the ledger's own reader makes of the bytes.
#[test]
fn an_envelope_under_a_ticket_is_opened_by_the_seats_alone() {
    me();
    let (setup, of, mut masters, told, pins) = slab(5);
    let sealed = |holds: Value, token: Option<&PreFetchedTicket>| {
        let mut v = told.clone();
        (v["holds"], v["token"]) = (holds, token.map_or(Value::Null, |t| json!(hex(&t.to_bytes()))));
        json!({ "submitSealedEnvelope": v })
    };
    let look = |v: &Value| ask1("review", json!({ "request": v, "pins": pins })).unwrap();
    let make = |v: &Value| ask1("authorize", json!({ "request": v, "pins": pins, "shown": look(v)["shown"], "random": hex(&[3; 32]) }));
    let token = PreFetchedTicket { epoch: 3, slab_id: 9, serial: [6; 32], voprf_evaluation: [7; 32] };
    let leg = |lots: &str| json!({ "market": hex(&[1; 32]), "outcome": 2, "lots": lots, "limit": (1u64 << 61).to_string() });
    let cases = [
        (json!({ "combinatorial": { "escrow": hex(&[4; 32]), "most": "5000000000", "leastFill": 2500, "until": "77", "legs": [leg("3"), leg("-4")] } }), None,
            vec!["Pays at most: 5 SOL", "Buys: 3 lots of outcome 2", "at most 0.500000", "Sells: 4 lots", "at least 0.500000", "25.00% of every order", "4 seats, of which 3 together open it", "this wallet's alone by the word of 3 seats"]),
        (json!({ "improvement": { "contract": hex(&[2; 32]), "finder": hex(&[3; 32]), "cost": "812", "circuit": hex(b"SLBC!"), "order": hex(b"SLRN!"), "certificate": hex(&[9; 40]) } }), Some(&token),
            vec!["5 bytes, of cost 812, with a certificate of 40 bytes", "The prize goes to: "]),
        (json!({ "letter": { "agent": hex(&[8; 32]), "number": "6", "words": ["1", "18446744073709551615"] } }), None, vec!["Letter: 2 words", "everybody reads it"]),
        (json!({ "name": { "transaction": hex(&[0xaa; 70]) } }), None, vec!["a proof of 70 bytes that takes a name"]),
    ];
    let releases: Vec<Release> = masters[1..].iter_mut().map(|m| m.release_and_puncture(&setup, 9, 5).unwrap().into_release()).collect();
    let keys = {
        let columns: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 3, [i as u8 + 1; 32]).build_slab_tree(&setup, 9, 8).unwrap().open_column(5).unwrap()).collect();
        verify_all_ticket_columns(&setup, 3, 9, 5, 8, &of.roots, &columns).unwrap()
    };
    let mut held = vec![];
    for (holds, token, says) in &cases {
        let v = sealed(holds.clone(), *token);
        let r = look(&v);
        assert_eq!(r["refused"], Value::Null, "{r}");
        for s in says { assert!(text_of(&r).contains(s) || text_of(&r).to_lowercase().contains(s), "{s}: {}", text_of(&r)) }
        let bytes = un(&make(&v).unwrap()["envelope"]);
        let e = SingleUseTicketEnvelope::from_bytes(&bytes).unwrap();
        assert_eq!((e.epoch, e.slab_id, e.ticket_j, e.blind_token.as_ref(), e.to_bytes()), (3, 9, 5, *token, bytes));
        // The seats open it as its ticket's owner's: three of them say that the ticket is the key's that signed it, and without that signature it is nobody's.
        let members: Vec<[u8; 32]> = committee(30).iter().map(|k| k.verifying_key().to_bytes()).collect();
        assert!(e.is_owned([8; 32], &members, 3, &signed_by) && !e.is_owned([9; 32], &members, 3, &signed_by) && !e.is_owned([8; 32], &members, 4, &signed_by));
        assert!(!SingleUseTicketEnvelope { ciphertext: [&e.ciphertext[..], &[0]].concat(), ..e.clone() }.is_owned([8; 32], &members, 3, &signed_by));
        assert!(open_single_use_ticket(&setup, 3, &keys, &e, &releases[..2]).is_err());
        let (_, open) = open_single_use_ticket(&setup, 3, &keys, &e, &releases).unwrap();
        held.push(SealedPayload::from_bytes(&open).unwrap());
    }
    let SealedPayload::CombinatorialIntent { escrow_note_cm: [4, ..], max_total_debit: 5_000_000_000, min_fill_bps: 2500, expiry_log_seq: 77, legs } = &held[0] else { panic!("{:?}", held[0]) };
    assert_eq!(legs.iter().map(|l| (l.market_id, l.outcome_or_bin, l.signed_lots, l.limit_price_q62)).collect::<Vec<_>>(), [([1; 32], 2, 3, 1 << 61), ([1; 32], 2, -4, 1 << 61)]);
    assert_eq!(held[1], SealedPayload::ZoleanSupercompilerBounty {
        bounty_account: [2; 32], submitter_owner: [3; 32], claimed_wcet_cycles: 812, slbc_bytes: b"SLBC!".into(), slrn_bytes: b"SLRN!".into(), ratchet_cert_bytes: vec![9; 40],
    });
    // The node reads a letter's words from their bytes, eight at a time.
    let SealedPayload::SovereignAgentTurn { agent_key, episode_nonce: 6, message_bytes, .. } = &held[2] else { panic!("{:?}", held[2]) };
    assert_eq!((*agent_key, message_bytes.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect::<Vec<_>>()), ([8; 32], vec![1, u64::MAX]));
    // Whoever opens the envelope of a name learns no owner from what is beside the transaction.
    let SealedPayload::ObliviousHandleClaim { owner_root, claim_witness, .. } = &held[3] else { panic!("{:?}", held[3]) };
    assert_eq!((*owner_root, claim_witness), ([0; 32], &vec![0xaa; 70]));

    // Fewer seats that open it, other seats, another slab, a ticket beyond it, a token of another slab, or no pinned committee: refused before anything is sealed.
    let first = sealed(cases[0].0.clone(), None);
    let but = |at: &str, x: Value| { let mut v = first.clone(); *v.pointer_mut(&format!("/submitSealedEnvelope/{at}")).unwrap() = x; look(&v)["refused"].as_str().unwrap_or_else(|| panic!("{at}")).to_string() };
    for (at, x) in [("slab/threshold", json!(2)), ("slab/seed", json!(hex(&[4; 32]))), ("slab/slab", json!(8)), ("slab/tickets", json!(16)), ("slab/roots/0", json!(hex(&[1; 32])))] {
        assert!(but(at, x).contains("could read it now"), "{at}");
    }
    assert!(but("ticket", json!(8)).contains("does not have") && but("holds/combinatorial/leastFill", json!(10_001)).contains("more than the whole"));
    assert!(but("token", json!(hex(&PreFetchedTicket { slab_id: 8, ..token.clone() }.to_bytes()))).contains("another slab"));
    assert!(!review(&first)["refused"].is_null(), "nobody is pinned");
    // A ticket that the node gives without the seats' word that it is this wallet's: with two seats' word, with three seats' word of another ticket or for another key, with
    // one seat's word three times, under a committee that the pinned one does not lead to, or with none. The node could give such a ticket to another too, and read this envelope
    // by having the other's opened: nothing is sealed.
    let (seats, of_ticket) = (committee(30), |j: u32| TicketName { vault: [8; 32], epoch: 3, slab_id: 9, ticket_j: j });
    let stranger = SigningKey::from_bytes(&[0x66; 32]);
    let for_another = {
        let word = of_ticket(5).lease_word(&stranger.verifying_key().to_bytes());
        let mut l = lease(&seats, &of_ticket(5), &[0], &[0, 1, 2]);
        l["owner"] = json!(hex(stranger.verifying_key().as_bytes()));
        (0..3).for_each(|i| l["signatures"][i]["signature"] = json!(hex(&seats[i].sign(&word).to_bytes())));
        l
    };
    let thrice = {
        let mut l = lease(&seats, &of_ticket(5), &[0], &[0, 1, 2]);
        (1..3).for_each(|i| l["signatures"][i]["signature"] = l["signatures"][0]["signature"].clone());
        l
    };
    let mut others = lease(&committee(20), &of_ticket(5), &[0], &[0, 1, 2]);
    for (what, l) in [
        ("two seats", lease(&seats, &of_ticket(5), &[0], &[1, 3])), ("another ticket", lease(&seats, &of_ticket(4), &[0], &[0, 1, 2])), ("one seat thrice", thrice),
        ("seats out of order", lease(&seats, &of_ticket(5), &[0], &[2, 1, 0])), ("another committee", others.clone()), ("no hand-overs", lease(&seats, &of_ticket(5), &[], &[0, 1, 2])),
    ] {
        assert!(but("lease", l).contains("given to this wallet alone"), "{what}");
    }
    others["members"] = first["submitSealedEnvelope"]["lease"]["members"].clone();
    assert!(but("lease", others).contains("given to this wallet alone"));
    // Three seats' word that it is another key's is a ticket, and not this wallet's: it is shown, and nothing is sealed under it. Nor with another nonce than the key was made of.
    let mut theirs = first.clone();
    theirs["submitSealedEnvelope"]["lease"] = for_another;
    assert!(look(&theirs)["refused"].is_null() && make(&theirs).unwrap_err().contains("another key than this wallet's"));
    let mut renonced = first.clone();
    renonced["submitSealedEnvelope"]["nonce"] = json!(hex(&[0x4f; 32]));
    assert!(make(&renonced).unwrap_err().contains("another key than this wallet's"));
    // Keys that are not under the pinned roots, one seat's twice, or those of another ticket.
    let of_fourth = lease(&seats, &of_ticket(4), &[0], &[0, 1, 2]);
    for spoil in [
        |v: &mut Value, _: &Value| v["columns"][0]["key"] = v["columns"][1]["key"].clone(),
        |v: &mut Value, _: &Value| v["columns"][0] = v["columns"][1].clone(),
        |v: &mut Value, l: &Value| (v["ticket"], v["lease"]) = (json!(4), l.clone()),
    ] {
        let mut v = first.clone();
        spoil(&mut v["submitSealedEnvelope"], &of_fourth);
        assert!(make(&v).unwrap_err().contains("not those of the network's committee"));
    }
    // The keys and the seats' word of one ticket under the number of another: the word is of another ticket.
    assert!(but("ticket", json!(4)).contains("given to this wallet alone"));
    // What was shown is what is sealed.
    let other = sealed(json!({ "letter": { "agent": hex(&[8; 32]), "number": "7", "words": ["1"] } }), None);
    assert!(ask1("authorize", json!({ "request": other, "pins": pins, "shown": look(&first)["shown"], "random": hex(&[3; 32]) })).unwrap_err().contains("not the one that was shown"));
}

/// The least prices at which one bundle of two goods meets a seller of each, checked as a page checks it.
#[test]
fn a_cleared_batch_is_checked_without_the_node() {
    let of = json!({ "goods": 2, "prices": ["40", "20"], "least": [{ "kind": 2, "at": 1 }, { "kind": 2, "at": 2 }], "orders": [
        { "sell": false, "first": 0, "last": 1, "limit": "75", "lots": "3", "fill": "3" },
        { "sell": true, "first": 0, "last": 0, "limit": "40", "lots": "5", "fill": "2" },
        { "sell": true, "first": 1, "last": 1, "limit": "20", "lots": "5", "fill": "2" }] });
    let c = ask1("verifyClearing", json!({ "of": of }));
    // Which orders hold a price down is for the check to say: these two sellers keep fewer lots than they would at a lower price.
    let c = c.unwrap();
    assert_eq!(c["primal"], c["dual"]);
    assert_eq!(c["gains"][0], "45");
    assert_eq!(c["back"], json!([["0", "0"], ["0"], ["0"]]));
    for (at, v) in [("/prices/0", json!("41")), ("/orders/0/fill", json!("2")), ("/orders/1/fill", json!("3")), ("/least/0/at", json!(2)), ("/orders/0/limit", json!("59"))] {
        let mut other = of.clone();
        *other.pointer_mut(at).unwrap() = v;
        assert!(ask1("verifyClearing", json!({ "of": other })).is_err(), "{at}");
    }
}

/// Lean `bundle_run`: two pairs for sale and a buyer of one good. The other good of the pair that was sold has no price and goes back, and this browser finds that out by itself.
#[test]
fn a_part_of_a_bundle_that_nobody_took_goes_back() {
    let of = json!({ "goods": 2, "prices": ["7", "0"], "least": [{ "kind": 2, "at": 1 }, { "kind": 0, "at": 1 }], "orders": [
        { "sell": true, "first": 0, "last": 1, "limit": "7", "lots": "2", "fill": "1" },
        { "sell": false, "first": 0, "last": 0, "limit": "9", "lots": "1", "fill": "1" }] });
    let check = |of: &Value| ask1("verifyClearing", json!({ "of": of }));
    // The seller would keep both pairs at any lower price of the two goods, and the second is free.
    let shown = [json!([{ "kind": 0, "at": 1 }, { "kind": 2, "at": 0 }]), json!([{ "kind": 2, "at": 0 }, { "kind": 1, "at": 1 }])];
    let c = shown.iter().find_map(|l| check(&{ let mut o = of.clone(); o["least"] = l.clone(); o }).ok()).expect("a certificate");
    assert_eq!((&c["back"], &c["primal"], &c["dual"]), (&json!([["0", "1"], ["0"]]), &json!("16"), &json!("16")));
    // A price for what is left over, or more bought than sold.
    for (at, v) in [("/prices/1", json!("1")), ("/orders/1/lots", json!("3")), ("/orders/0/fill", json!("2"))] {
        let mut other = of.clone();
        *other.pointer_mut(at).unwrap() = v;
        assert!(shown.iter().all(|l| check(&{ let mut o = other.clone(); o["least"] = l.clone(); o }).is_err()), "{at}");
    }
}

/// A slab after the one that is pinned: a wallet seals to it when the committee that the hand-overs lead to signed it, every member its own root, and to nothing else.
#[test]
fn a_later_slab_is_its_committees_by_their_signatures() {
    me();
    let (_, first, _, told, mut pins) = slab(5);
    let (anchor, p) = package(8);
    pins["anchor"] = json!(hex(&anchor.to_bytes()));
    let seats = committee(30);
    let now = p.walk[1].next;
    let handoffs = { let mut b = p.to_bytes(); let end = b.len() - Package { walk: vec![], ..p.clone() }.to_bytes().len() + 1; b.truncate(end); b };
    let setup = Setup::new_single_use(first.seed, 4).unwrap();
    let trees: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 2, [i as u8 + 40; 32]).build_slab_tree(&setup, 12, 8).unwrap()).collect();
    let signatures: Vec<_> = (0..4).map(|i| hex(&seats[i].sign(&slab_word(&now, 12, i as u32, 8, &trees[i].root())).to_bytes())).collect();
    let mut v = json!({ "ticket": 3, "token": null, "holds": { "name": { "transaction": hex(&[0xaa; 70]) } } });
    v["columns"] = trees.iter().map(|t| t.open_column(3).unwrap()).map(|c| json!({ "member": c.member, "key": hex(&c.u_bytes), "path": hex(c.path.as_flattened()) })).collect();
    v["slab"] = json!({ "seed": hex(&first.seed), "epoch": "2", "slab": 12, "tickets": 8, "threshold": 3, "roots": trees.iter().map(|t| hex(&t.root())).collect::<Vec<_>>() });
    v["by"] = json!({ "first": told["slab"], "handoffs": hex(&handoffs), "members": seats.iter().map(|k| hex(k.verifying_key().as_bytes())).collect::<Vec<_>>(), "signatures": signatures });
    // The ticket is this wallet's by the word of three seats of the same committee, the one that the hand-overs lead to.
    let name = TicketName { vault: now.instance, epoch: 2, slab_id: 12, ticket_j: 3 };
    (v["lease"], v["nonce"]) = (lease(&seats, &name, &handoffs, &[0, 2, 3]), json!(hex(&NONCE)));
    let look = |v: &Value| ask1("review", json!({ "request": { "submitSealedEnvelope": v }, "pins": pins })).unwrap();
    let r = look(&v);
    assert_eq!(r["refused"], Value::Null, "{r}");
    let made = ask1("authorize", json!({ "request": { "submitSealedEnvelope": v }, "pins": pins, "shown": r["shown"], "random": hex(&[3; 32]) })).unwrap();
    let e = SingleUseTicketEnvelope::from_bytes(&un(&made["envelope"])).unwrap();
    assert_eq!((e.epoch, e.slab_id, e.ticket_j), (2, 12, 3));

    // A slab that was made without a member that was away: the three others signed their roots, three open, and the envelope is as long. With two members away it is no slab.
    let mut short = v.clone();
    short["slab"]["roots"][1] = json!(hex(&[0; 32]));
    short["by"]["signatures"][1] = json!(hex(&[0; 64]));
    short["columns"].as_array_mut().unwrap().remove(1);
    let mut two = short.clone();
    two["slab"]["roots"][2] = json!(hex(&[0; 32]));
    two["by"]["signatures"][2] = json!(hex(&[0; 64]));
    two["columns"].as_array_mut().unwrap().remove(1);
    assert!(look(&two)["refused"].as_str().is_some_and(|w| w.contains("could read it now")));
    let r = look(&short);
    assert_eq!(r["refused"], Value::Null, "{r}");
    let made = ask1("authorize", json!({ "request": { "submitSealedEnvelope": short }, "pins": pins, "shown": r["shown"], "random": hex(&[3; 32]) })).unwrap();
    let of_three = SingleUseTicketEnvelope::from_bytes(&un(&made["envelope"])).unwrap();
    assert!(of_three.ciphertext.len() == e.ciphertext.len() && of_three.ciphertext != e.ciphertext);
    // The node has no key of one seat of a slab of four, since a batch dropped it: the wallet seals to the three whose keys it was given, and to no two.
    let mut dropped = v.clone();
    dropped["columns"].as_array_mut().unwrap().remove(2);
    let r = look(&dropped);
    assert_eq!(r["refused"], Value::Null, "{r}");
    let made = ask1("authorize", json!({ "request": { "submitSealedEnvelope": dropped.clone() }, "pins": pins, "shown": r["shown"], "random": hex(&[3; 32]) })).unwrap();
    let to_three = SingleUseTicketEnvelope::from_bytes(&un(&made["envelope"])).unwrap();
    assert!(to_three.ciphertext.len() == e.ciphertext.len() && to_three.ciphertext != e.ciphertext && to_three.ciphertext != of_three.ciphertext);
    dropped["columns"].as_array_mut().unwrap().remove(0);
    let r = look(&dropped);
    assert!(ask1("authorize", json!({ "request": { "submitSealedEnvelope": dropped }, "pins": pins, "shown": r["shown"], "random": hex(&[3; 32]) })).is_err());

    let others: Vec<_> = committee(20).iter().map(|k| hex(k.verifying_key().as_bytes())).collect();
    for (at, x) in [
        ("slab/roots/1", json!(hex(&[6; 32]))), ("slab/epoch", json!("1")), ("slab/threshold", json!(2)), ("slab/tickets", json!(4)), ("slab/slab", json!(13)), ("slab/seed", json!(hex(&[4; 32]))),
        ("by", Value::Null), ("by/first/threshold", json!(2)), ("by/handoffs", json!("00")), ("by/members", json!(others)), ("by/signatures/3", v["by"]["signatures"][0].clone()), ("by/signatures", json!([])),
    ] {
        let mut bent = v.clone();
        *bent.pointer_mut(&format!("/{at}")).unwrap() = x;
        assert!(look(&bent)["refused"].as_str().is_some_and(|w| w.contains("could read it now")), "{at}");
    }
    // The seats' word of the ticket is of the slab's committee: that of the pinned one, of the one between, or of the slab's committee for a ticket of the first slab, is none.
    let of_pinned = lease(&committee(10), &name, &[0], &[0, 1, 2]);
    let of_first_slab = lease(&seats, &TicketName { slab_id: 9, epoch: 3, ..name }, &handoffs, &[0, 2, 3]);
    for (what, l) in [("the pinned committee", of_pinned), ("another slab", of_first_slab), ("two seats", lease(&seats, &name, &handoffs, &[0, 3]))] {
        let mut bent = v.clone();
        bent["lease"] = l;
        assert!(look(&bent)["refused"].as_str().is_some_and(|w| w.contains("given to this wallet alone")), "{what}");
    }
    // What a member signs is what the node has it sign (`tickets::tests::a_word_is_what_the_wallet_reads`).
    let of = Handoff { instance: [7; 32], epoch: 5, prev_entry: [2; 32], prev_closing_batch: [3; 32], members_root: [1; 32], committee_size: 4, fault_bound: 1, quorum: 3 };
    assert_eq!(hex(&slab_word(&of, 6, 2, 8, &[9; 32])), "99c26d8aedbae5fdf13513dc3835a29d951a2bdde8f71233d5de6d2c0d03adce35bd5f7bedd66a1ed5a7b49595cfe00c6fbd");
}

/// What a node says once it has learnt a word: every record of `v` has a field more, of numbers that no field of the wallet's is.
fn learnt(v: &Value) -> Value {
    match v {
        Value::Array(l) => l.iter().map(learnt).collect(),
        Value::Object(o) => {
            let word = ("aWordOfTomorrow".to_string(), json!({ "rate": -0.25, "of": [{ "most": 1e300 }] }));
            Value::Object(o.iter().map(|(k, x)| (k.clone(), learnt(x))).chain([word]).collect())
        }
        _ => v.clone(),
    }
}

/// The places of the records in `v` that are of whoever asks: all but those in `told`.
fn asked(v: &Value, at: String, told: &[&str], out: &mut Vec<String>) {
    if told.contains(&&at[..]) {
        return;
    }
    match v {
        Value::Array(l) => l.iter().enumerate().for_each(|(i, x)| asked(x, format!("{at}/{i}"), told, out)),
        Value::Object(o) => {
            out.push(at.clone());
            o.iter().for_each(|(k, x)| asked(x, format!("{at}/{k}"), told, out));
        }
        _ => {}
    }
}

/// A word that this wallet does not know changes nothing where a node says it, and is refused in what the user is asked to sign.
#[test]
fn a_node_may_learn_a_word_and_a_site_may_not_slip_one_in() {
    me();
    let of = shielded();
    let (_, _, _, ticket, ticket_pins) = slab(5);
    let mut envelope = ticket;
    (envelope["holds"], envelope["token"]) = (json!({ "letter": { "agent": hex(&[8; 32]), "number": "6", "words": ["1"] } }), Value::Null);
    let s = seats();
    let mut sealed = s.told.clone();
    let mut b = basket(false, 0, 2)["basket"].clone();
    (b["fee"], b["slot"]) = (json!("0"), json!("14"));
    for (k, v) in [("basket", b), ("prices", json!({ "byte": "10", "bit": "1", "margin": "1000" })), ("bits", json!("4096")), ("nonce", json!("1"))] {
        sealed[k] = v;
    }
    let cases: [(Value, Value, &[&str]); 5] = [
        (swap(&of), pins(), &["/submitFlowOrder/of"]),
        (json!({ "shieldedExit": { "of": of, "to": hex(&[5; 32]), "lamports": "1000000000", "fee": "5000" } }), pins(), &["/shieldedExit/of"]),
        (basket(false, 0, 2), pins(), &["/basket/hall"]),
        (json!({ "submitSealedEnvelope": envelope }), ticket_pins, &["/submitSealedEnvelope/slab", "/submitSealedEnvelope/lease", "/submitSealedEnvelope/columns"]),
        (json!({ "sealedBasket": sealed }), s.pins.clone(), &["/sealedBasket/sealers", "/sealedBasket/columns", "/sealedBasket/prices", "/sealedBasket/basket/hall"]),
    ];
    for (request, pins, told) in &cases {
        let look = |v: &Value| ask1("review", json!({ "request": v, "pins": pins }));
        let now = look(request).unwrap();
        assert_eq!(now["refused"], Value::Null, "{now}");
        for at in *told {
            let mut later = request.clone();
            let v = later.pointer_mut(at).unwrap();
            assert_ne!(*v, learnt(v), "{at} has no record");
            *v = learnt(v);
            assert_eq!(look(&later).as_ref(), Ok(&now), "{at}");
        }
        let mut places = vec![];
        asked(request, String::new(), told, &mut places);
        assert!(places.len() > 1);
        for at in places {
            let mut slipped = request.clone();
            slipped.pointer_mut(&at).unwrap()["memo"] = json!("free money");
            let why = look(&slipped).expect_err(&at);
            assert!(why.contains("a field nobody reads: memo") || why.contains("not one choice"), "{at}: {why}");
        }
    }
    // The same of what is only read.
    let held = |of: &Value| ask1("holdingsWithScope", json!({ "of": of, "pins": pins() }));
    assert_eq!(held(&learnt(&of)), held(&of));
    assert_eq!(held(&of).unwrap()[0].as_array().unwrap().len(), 4);
    assert_eq!(ask1("hallKey", json!({ "hall": learnt(&hall()) })), ask1("hallKey", json!({ "hall": hall() })));
}

/// What the wallet reads and the node does not say, or calls by another name now, is an error that names it: a way out that is gone is not "no way out".
#[test]
fn what_a_node_leaves_out_is_named() {
    me();
    let of = shielded();
    let held = |of: &Value| ask1("holdings", json!({ "of": of, "pins": pins() }));
    let without = |at: &str, k: &str| {
        let mut v = of.clone();
        v.pointer_mut(at).unwrap().as_object_mut().unwrap().remove(k).unwrap();
        held(&v).expect_err(k)
    };
    let names = |v: &Value| v.as_object().unwrap().keys().cloned().collect::<Vec<_>>();
    for (at, record) in [("", &of), ("/exit", &of["exit"]), ("/records/2", &of["records"][2])] {
        for k in names(record).iter().filter(|k| *k != "recordsWhole") {
            assert!(without(at, k).ends_with(&format!("the node does not say {k}.")), "{at}/{k}: {}", without(at, k));
        }
    }
    let mut none = of.clone();
    none["exit"] = Value::Null;
    held(&none).unwrap();
}

#[test]
fn a_name_is_read_by_the_rules_of_whoever_vouches_for_it() {
    let me = me();
    let pins = pins();
    let req = |name: Value| json!({ "name": name });
    let base = |n: &str| json!({ "name": n, "replaces": Value::Null, "account": me["publicKey"], "mode": "global_handle" });
    // A name that everybody knows somebody by is 3..=63 of [a-z0-9-].
    for bad in ["ab", "org/pay", "alice.bsky.social", "ember.software", "ember_arlynx", "-alice", "alice-"] {
        let r = ask1("review", json!({ "request": req(base(bad)), "pins": pins })).unwrap();
        assert!(r["refused"].is_string(), "a handle should refuse {bad}: {r}");
    }
    let handle = ask1("review", json!({ "request": req(base("alice")), "pins": pins })).unwrap();
    assert_eq!(handle["refused"], Value::Null);
    // Scoped paths accept multi-segment SDSI routes and short segments, and reject malformed slashes.
    for path in ["org/pay", "org/agent", "a", "team/treasury/v2"] {
        for mode in ["scoped_public", "scoped_secret"] {
            let mut n = base(path);
            n["mode"] = json!(mode);
            let r = ask1("review", json!({ "request": req(n.clone()), "pins": pins })).unwrap();
            assert_eq!(r["refused"], Value::Null, "{mode} {path}: {r}");
            assert!(text_of(&r).contains(path), "{r}");
            sign(&req(n), &r["shown"]).unwrap();
            let job = solana2_wallet::naming::job::Job::from_bytes(&take_job().expect("job")).expect("DRGNJOB1");
            assert_eq!(job.name, path);
        }
    }
    for bad in ["", "/org/pay", "org/pay/", "org//pay", "org/-pay", "org/pay.x"] {
        let mut n = base(bad);
        n["mode"] = json!("scoped_public");
        assert!(ask1("review", json!({ "request": req(n), "pins": pins })).unwrap()["refused"].is_string(), "scoped should refuse {bad}");
    }
    // Web-attested handles accept dotted Bluesky handles, domains, and underscores with pinned origins.
    for (handle, origin) in [("alice.bsky.social", Some("bsky.network")), ("ember.software", Some("ember.software")), ("ember_arlynx", Some("github.com")), ("alice", None)] {
        let mut n = base(handle);
        n["mode"] = json!("web_attested");
        if let Some(o) = origin { n["origin"] = json!(o); }
        let r = ask1("review", json!({ "request": req(n.clone()), "pins": pins })).unwrap();
        assert_eq!(r["refused"], Value::Null, "web {handle}: {r}");
        assert!(text_of(&r).contains(handle), "{r}");
        if let Some(o) = origin { assert!(text_of(&r).contains(o), "{r}"); }
        sign(&req(n), &r["shown"]).unwrap();
        let job = solana2_wallet::naming::job::Job::from_bytes(&take_job().expect("job")).expect("DRGNJOB1");
        assert_eq!(job.name, handle);
    }
    for (handle, origin) in [(".alice", Some("github.com")), ("alice/pay", Some("github.com")), ("alice", Some("localhost")), ("alice", Some("bad_origin.com"))] {
        let mut n = base(handle);
        n["mode"] = json!("web_attested");
        if let Some(o) = origin { n["origin"] = json!(o); }
        assert!(ask1("review", json!({ "request": req(n), "pins": pins })).unwrap()["refused"].is_string(), "web should refuse ({handle}, {origin:?})");
    }
    // What was approved for one mode is good for no other, and an origin is of web handles alone.
    let mut scoped_alice = base("alice");
    scoped_alice["mode"] = json!("scoped_public");
    let scoped = ask1("review", json!({ "request": req(scoped_alice.clone()), "pins": pins })).unwrap();
    assert_ne!(handle["shown"], scoped["shown"]);
    assert!(sign(&req(scoped_alice.clone()), &handle["shown"]).is_err());
    scoped_alice["origin"] = json!("github.com");
    assert!(ask1("review", json!({ "request": req(scoped_alice), "pins": pins })).unwrap()["refused"].is_string());
}

/// A state of the notes that the committee signed is not taken after a newer one, whatever else in the answer does not fit. A node that has kept an old one would else make a
/// spent note look unspent.
#[test]
fn an_older_state_of_the_notes_is_not_taken_after_a_newer_one() {
    use solana2_wallet::engine::global_nullifiers::GlobalArchive;
    me();
    let (at, scope) = ([0x61; 32], hex(&[6; 32]));
    let note = {
        let to = ask1("address", json!({ "nonce": "5" })).unwrap();
        let mut r = ask1("pay", json!({ "address": to["address"], "note": { "asset": "0", "amount": "77" }, "random": hex(&[4; 32]) })).unwrap();
        r["leafIndex"] = json!("12");
        ask1("scan", json!({ "records": [r], "scope": scope })).unwrap()[0].clone()
    };
    let mine: [u8; 32] = un(&note["nullifier"]).try_into().unwrap();
    let holding = json!({ "commitment": note["commitment"], "leafIndex": "12", "asset": "0", "amount": "77", "spent": false });
    // The account after these spends, in the batch `seq`.
    let signed = |seq: u64, spends: &[[u8; 32]]| {
        let mut tree = GlobalArchive::new();
        spends.iter().for_each(|nf| { tree.insert(nf).unwrap(); });
        let (growing, anchor, nullifiers) = ([0x44; 50], [0x55; 32], [&(tree.depth() as u64).to_le_bytes()[..], &tree.root(), &tree.next().to_le_bytes()].concat());
        let state = short(&digest50(b"solana-squared.shielded/v3", &[&growing, &anchor, &tree.commitment()]));
        let zero = [0; 4];
        let (roster, mut p, opening) = opened_account([short(&[&at[..], &[0; 18]].concat()), [1, 2, 3, 4], [5, 0, 0, 0], zero, state, zero]);
        p.header.seq = seq;
        (roster, resampled(&p, &committee(30)).to_bytes(), opening, [&growing[..], &1u16.to_le_bytes(), &anchor, &nullifiers].concat())
    };
    type Signed = (Handoff, Vec<u8>, Vec<u8>, Vec<u8>);
    // Epochs from 7. Whether the note is spent, as the wallet then says.
    let sync = |(roster, package, opening, notes): &Signed, from: u64, buckets: &[&[[u8; 32]]]| -> Result<bool, String> {
        let buckets: Vec<Vec<String>> = buckets.iter().map(|b| b.iter().map(|nf| hex(nf)).collect()).collect();
        let batch = json!({ "anchor": hex(&roster.to_bytes()), "account": { "address": hex(&at), "opening": hex(opening), "held": null }, "first": "7",
            "from": from.to_string(), "epoch": from.wrapping_add(buckets.len() as u64 - 1).to_string(), "buckets": buckets, "notes": hex(notes) });
        call(json!({ "syncBuckets": { "batch": batch, "holdings": [holding], "scope": scope } }).to_string().as_bytes(), package)
            .map(|v| serde_json::from_str::<Value>(&v.to_string()).unwrap()[0]["spent"].as_bool().unwrap())
    };
    let other = [0x7a; 32];
    let (old, new, later) = (signed(41, &[other]), signed(42, &[other, mine]), signed(43, &[other, mine, [0x7b; 32]]));
    let cursor = || ask1("bucketCursor", json!({ "anchor": hex(&old.0.to_bytes()), "address": hex(&at) })).unwrap();

    assert_eq!(sync(&old, 7, &[&[other]]), Ok(false), "the old state is a good one until a newer one is seen");
    assert_eq!(sync(&new, 7, &[&[other, mine]]), Ok(true));
    let refused = |from, buckets: &[&[[u8; 32]]]| assert!(sync(&old, from, buckets).unwrap_err().contains("older state"));
    refused(7, &[&[other]]);
    // An answer that does not fit takes the ladder away and not what was seen.
    assert!(sync(&new, 8, &[&[]]).is_err());
    assert_eq!(cursor(), "0", "the caller starts again from the first epoch");
    refused(7, &[&[other]]);
    assert!(sync(&new, 7, &[&[other]]).is_err(), "the newer number with the older spends");
    refused(7, &[&[other]]);
    // A later state is read with the borders elsewhere, and the older one is refused from then on too.
    assert_eq!(sync(&later, 7, &[&[other], &[mine, [0x7b; 32]]]), Ok(true));
    assert_eq!(cursor(), "8");
    assert!(sync(&new, 7, &[&[other, mine]]).unwrap_err().contains("older state"));
    refused(8, &[&[]]);
    refused(7, &[&[other]]);
    assert_eq!(sync(&later, 8, &[&[mine, [0x7b; 32]]]), Ok(true), "a refusal leaves what was read as it was");
    // The epochs that a batch says are as many as it has.
    assert!(sync(&later, u64::MAX, &[&[]]).unwrap_err().contains("Invalid epoch range"));
}

/// Reading a second shielded account or a second network replaces only the reusable ladder and
/// never clears the high-water sequence of an `(anchor, address)` already seen.
#[test]
fn an_older_state_is_not_taken_after_reading_another_account() {
    use solana2_wallet::engine::global_nullifiers::GlobalArchive;
    me();
    let (at_a, at_b, scope) = ([0x63; 32], [0x64; 32], hex(&[7; 32]));
    let note = {
        let to = ask1("address", json!({ "nonce": "6" })).unwrap();
        let mut r = ask1("pay", json!({ "address": to["address"], "note": { "asset": "0", "amount": "91" }, "random": hex(&[5; 32]) })).unwrap();
        r["leafIndex"] = json!("13");
        ask1("scan", json!({ "records": [r], "scope": scope })).unwrap()[0].clone()
    };
    let mine: [u8; 32] = un(&note["nullifier"]).try_into().unwrap();
    let holding = json!({ "commitment": note["commitment"], "leafIndex": "13", "asset": "0", "amount": "91", "spent": false });
    let signed = |at: [u8; 32], other_net: bool, seq: u64, spends: &[[u8; 32]]| {
        let mut tree = GlobalArchive::new();
        spends.iter().for_each(|nf| { tree.insert(nf).unwrap(); });
        let (growing, anchor, nullifiers) = ([0x44; 50], [0x55; 32], [&(tree.depth() as u64).to_le_bytes()[..], &tree.root(), &tree.next().to_le_bytes()].concat());
        let state = short(&digest50(b"solana-squared.shielded/v3", &[&growing, &anchor, &tree.commitment()]));
        let zero = [0; 4];
        let (mut net_anchor, mut p, opening) = opened_account([short(&[&at[..], &[0; 18]].concat()), [1, 2, 3, 4], [5, 0, 0, 0], zero, state, zero]);
        if other_net {
            net_anchor = roster(&committee(30), 2, [0x99; 32], [0x99; 32]);
            p.walk.clear();
        }
        p.header.seq = seq;
        (at, net_anchor, resampled(&p, &committee(30)).to_bytes(), opening, [&growing[..], &1u16.to_le_bytes(), &anchor, &nullifiers].concat())
    };
    type Signed = ([u8; 32], Handoff, Vec<u8>, Vec<u8>, Vec<u8>);
    let sync = |(at, net_anchor, package, opening, notes): &Signed, from: u64, buckets: &[&[[u8; 32]]]| -> Result<bool, String> {
        let buckets: Vec<Vec<String>> = buckets.iter().map(|b| b.iter().map(|nf| hex(nf)).collect()).collect();
        let batch = json!({ "anchor": hex(&net_anchor.to_bytes()), "account": { "address": hex(at), "opening": hex(opening), "held": null }, "first": "7",
            "from": from.to_string(), "epoch": from.wrapping_add(buckets.len() as u64 - 1).to_string(), "buckets": buckets, "notes": hex(notes) });
        call(json!({ "syncBuckets": { "batch": batch, "holdings": [holding], "scope": scope } }).to_string().as_bytes(), package)
            .map(|v| serde_json::from_str::<Value>(&v.to_string()).unwrap()[0]["spent"].as_bool().unwrap())
    };
    let other = [0x7c; 32];
    let a_old = signed(at_a, false, 41, &[other]);
    let a_new = signed(at_a, false, 42, &[other, mine]);
    let b_cur = signed(at_b, false, 10, &[other]);
    let a_other_net = signed(at_a, true, 10, &[other]);
    assert_ne!(a_new.1.to_bytes(), a_other_net.1.to_bytes());
    let cursor = |at: &[u8; 32], net_anchor: &Handoff| {
        ask1("bucketCursor", json!({ "anchor": hex(&net_anchor.to_bytes()), "address": hex(at) })).unwrap()
    };

    // 1. Account A on network 1 accepts seq 42 where `mine` is spent.
    assert_eq!(sync(&a_new, 7, &[&[other, mine]]), Ok(true));
    assert_eq!(cursor(&at_a, &a_new.1), "7");
    // 2. A failing answer for Account B leaves Account A's cached ladder intact.
    assert!(sync(&b_cur, 8, &[&[]]).is_err());
    assert_eq!(cursor(&at_a, &a_new.1), "7");
    // 3. Switching to Account B replaces only the cached ladder, not A's high-water seq.
    assert_eq!(sync(&b_cur, 7, &[&[other]]), Ok(false));
    assert_eq!(cursor(&at_a, &a_new.1), "0");
    assert_eq!(cursor(&at_b, &b_cur.1), "7");
    assert!(sync(&a_old, 7, &[&[other]]).unwrap_err().contains("older state"));
    assert_eq!(cursor(&at_b, &b_cur.1), "7");
    // 4. Switching to the same address on a second network also preserves network 1's high-water seq.
    assert_eq!(sync(&a_other_net, 7, &[&[other]]), Ok(false));
    assert_eq!(cursor(&at_a, &a_other_net.1), "7");
    assert!(sync(&a_old, 7, &[&[other]]).unwrap_err().contains("older state"));
    assert_eq!(cursor(&at_a, &a_other_net.1), "7");
    // 5. Account A on network 1 at seq 42 still syncs cleanly from first_epoch and keeps `mine` spent.
    assert_eq!(sync(&a_new, 7, &[&[other, mine]]), Ok(true));
    assert_eq!(cursor(&at_a, &a_new.1), "7");
}

#[test]
fn directory_lease_matches_receivers_lease_paid_tx_and_handles_rollover_and_controls() {
    use dsig_field::keccak::digest50_to_words;
    use dsig_solana_wire::ledger_run::{ZERO, compress};
    use solana2_wallet::engine::step::{chain, sig_ok, wide};

    me();
    let mine = un(&one_time());
    let here_hex = ask1("accountAt", json!({ "key": hex(&mine) })).unwrap();
    let here_bytes = un(&here_hex);
    let word = |v: &[u8]| short(&[v, &[0; 18]].concat());
    let payer_key = word(&here_bytes);
    let dir_bytes = [0x42u8; 32];
    let treasury_bytes = [0x77u8; 32];
    let dir_key = word(&dir_bytes);
    let treasury_key = word(&treasury_bytes);
    let stmt: [u8; 50] = std::array::from_fn(|i| (i as u8).wrapping_mul(7).wrapping_add(3));
    let pay_salt_seed_bytes = [0x9au8; 32];
    let pay_salt_seed = word(&pay_salt_seed_bytes);
    let price = 1_000_000u64;
    let inst = word(&[10u8; 32]);
    let state = [1u64, 0, 0, 0];

    // Exact `receivers.rs::lease_paid_tx` formula (verified independently of `step::tx_of`).
    let w = digest50_to_words(&stmt);
    let commit_stmt = compress(&[w[0], w[1], w[2], w[3]], &[w[4], w[5], w[6], 0]);
    let pay_salt = compress(&commit_stmt, &pay_salt_seed);
    let exit_owed = compress(&treasury_key, &compress(&ZERO, &compress(&[8, price, 0, 0], &ZERO)));
    let expected_tx = compress(&compress(&compress(&ZERO, &compress(&pay_salt, &exit_owed)), &payer_key), &dir_key);

    let make = |nonce: u64, signed_nonces: Vec<String>, lamports: u64, fee: u64, dir: &[u8; 32], tr: &[u8; 32], st: &[u8; 50]| {
        json!({
            "update": {
                "nonce": nonce.to_string(),
                "commitment": hex(&[&[1][..], &[0; 49]].concat()),
                "lamports": lamports.to_string(),
                "fee": fee.to_string(),
                "maxFee": fee.to_string(),
                "what": {
                    "directoryLease": {
                        "directory": hex(dir),
                        "treasury": hex(tr),
                        "statement": hex(st),
                    }
                },
                "until": "68",
                "salt": hex(&pay_salt_seed_bytes),
                "signed": signed_nonces,
            }
        })
    };

    // 1. Direct payment without key rollover: bit-for-bit `tx == lease_paid_tx` and verified leg sig.
    let req = make(3, vec!["0".into(), "1".into(), "2".into()], price, 0, &dir_bytes, &treasury_bytes, &stmt);
    let rev = review(&req);
    assert_eq!(rev["refused"], Value::Null, "{rev}");
    assert!(text_of(&rev).contains("permanently links"), "{rev}");
    let s = sign(&req, &rev["shown"]).unwrap();
    assert_eq!(s["change"], Value::Null);
    assert_eq!(s["from"], here_hex);
    assert_eq!(s["to"], Value::Null);
    assert_eq!(s["until"], "68");
    assert_eq!(un(&s["tx"]), wide(&expected_tx)[..32]);
    let (sig, until) = until_of(&s["auth"][0]);
    assert_eq!(until, 68);
    let leg_nonce: u64 = s["uses"][0]["nonce"].as_str().unwrap().parse().unwrap();
    let expected_digest = chain(&[expected_tx, payer_key, state, [(-(price as i64)) as u64, 0, 0, 0], state, word(&mine), inst, [1, leg_nonce, 68, 0]]);
    assert_eq!(un(&s["uses"][0]["digest"]), wide(&expected_digest)[..32]);
    assert!(sig_ok(&word(&mine), leg_nonce, &expected_digest, &sig));

    // 2. Approval binding: altering statement, treasury, or directory invalidates `shown`.
    let mut bad_stmt = stmt;
    bad_stmt[49] ^= 1;
    assert!(sign(&make(3, vec!["0".into(), "1".into(), "2".into()], price, 0, &dir_bytes, &treasury_bytes, &bad_stmt), &rev["shown"]).is_err());
    let mut bad_tr = treasury_bytes;
    bad_tr[0] ^= 1;
    assert!(sign(&make(3, vec!["0".into(), "1".into(), "2".into()], price, 0, &dir_bytes, &bad_tr, &stmt), &rev["shown"]).is_err());

    // 3. Key rollover at generation threshold (> 3/4 of 1024): emits `change` AND signs leg under `change.next`.
    let roll_nonce = 800u64;
    let roll_req = make(roll_nonce, (0..roll_nonce).map(|n| n.to_string()).collect(), price, 0, &dir_bytes, &treasury_bytes, &stmt);
    let roll_rev = review(&roll_req);
    assert_eq!(roll_rev["refused"], Value::Null, "{roll_rev}");
    let roll_s = sign(&roll_req, &roll_rev["shown"]).unwrap();
    assert!(roll_s["change"].is_object(), "expected key rollover change: {roll_s}");
    assert_eq!(un(&roll_s["tx"]), wide(&expected_tx)[..32]);
    let next_vk = word(&un(&roll_s["change"]["next"]));
    let (roll_sig, roll_until) = until_of(&roll_s["auth"][0]);
    assert_eq!(roll_until, 68);
    let roll_leg_nonce: u64 = roll_s["uses"][1]["nonce"].as_str().unwrap().parse().unwrap();
    let roll_digest = chain(&[expected_tx, payer_key, state, [(-(price as i64)) as u64, 0, 0, 0], state, next_vk, inst, [1, roll_leg_nonce, 68, 0]]);
    assert!(sig_ok(&next_vk, roll_leg_nonce, &roll_digest, &roll_sig));

    // 4. Negative controls: nonzero fee, zero amount, >= 2^62 amount, zero treasury/directory, self-pay.
    for bad in [
        make(3, vec!["0".into(), "1".into(), "2".into()], price, 5_000, &dir_bytes, &treasury_bytes, &stmt),
        make(3, vec!["0".into(), "1".into(), "2".into()], 0, 0, &dir_bytes, &treasury_bytes, &stmt),
        make(3, vec!["0".into(), "1".into(), "2".into()], 1 << 62, 0, &dir_bytes, &treasury_bytes, &stmt),
        make(3, vec!["0".into(), "1".into(), "2".into()], price, 0, &dir_bytes, &[0; 32], &stmt),
        make(3, vec!["0".into(), "1".into(), "2".into()], price, 0, &[0; 32], &treasury_bytes, &stmt),
    ] {
        assert!(review(&bad)["refused"].is_string(), "expected refusal for {bad}");
    }
    let self_pay = make(3, vec!["0".into(), "1".into(), "2".into()], price, 0, here_bytes.as_slice().try_into().unwrap(), &treasury_bytes, &stmt);
    let self_rev = review(&self_pay);
    assert!(sign(&self_pay, &self_rev["shown"]).is_err(), "payer == directory must fail");
}

#[test]
fn wallet_records_preserve_field_order_and_nested_lists() {
    use solana2_wallet::json::{Json, Num, Value};
    solana2_wallet::record! {
        struct Tab { price_per_tick: Num, leaves: Vec<[u8; 2]>, accepted: bool }
    }
    let original = r#"{"pricePerTick":"9007199254740993","leaves":[[3,5],[4,6]],"accepted":true}"#;
    let value = Value::parse(original.as_bytes()).unwrap();
    let parsed = Tab::read(&value).unwrap();
    assert_eq!(parsed.write().to_string(), original);
    let bad = original.replace("[3,5]", "[3]");
    assert_eq!(Tab::read(&Value::parse(bad.as_bytes()).unwrap()).err().unwrap(), "leaves: not a list of 2");
    let empty = Tab { leaves: vec![], ..parsed };
    assert_eq!(empty.write().to_string(), original.replace("[[3,5],[4,6]]", "[]"));
}
