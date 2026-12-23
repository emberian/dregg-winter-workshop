// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wallet's module, called as the extension calls it: JSON in, JSON out.

use dsig_binfield::zoda::{commit_zoda, open_zoda_mle};
use dsig_binfield::{BinTranscript, GF2_64, TensorZodaPlan, ZodaSecurityTarget};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_solana_wire::bridge_vault::{Handoff, Header, cert_message, members_root, two_thirds_rule};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use ed25519_dalek::{Signer as _, SigningKey};
use serde_json::{Value, json};
use solana2_wallet::engine::operator::{Certificate, Step};
use solana2_wallet::json::hex;
use solana2_wallet::light::{Package, verify};
use solana2_wallet::engine::shielded_note::{CIRCUITS, Job, Offer, note_asset, scope, swap_binding};
use solana2_wallet::engine::step::short;
use solana2_wallet::{call, lock, open, take_job};

fn ask(v: Value) -> Result<Value, String> {
    call(v.to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn ask1(op: &str, v: Value) -> Result<Value, String> {
    ask(json!({ op: v }))
}

fn pins() -> Value {
    json!({ "bridge": hex(&[97; 32]), "vault": hex(&[8; 32]), "chain": hex(&[11; 50]), "instance": hex(&[10; 32]) })
}

fn me() -> Value {
    open(&mut [7; 32]);
    ask(json!("account")).unwrap()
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
    // A name twice, a fraction, and more after the end.
    for text in [r#"{"account":null,"account":null}"#, r#"{"address":{"nonce":1.0}}"#, r#""account" 1"#] {
        assert!(call(text.as_bytes(), &[]).unwrap_err().contains("Not JSON"));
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
    Certificate { members: keys.iter().map(|k| k.verifying_key().to_bytes()).collect(), signatures: who.iter().map(|&i| (i as u32, keys[i].sign(m).to_bytes())).collect() }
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
    let header = Header { instance: [8; 32], epoch: 2, seq: 41, prev_state: [1; 50], post_state: [2; 50], zoda: com.to_bytes(), inbox: 3, inbox_chain: [4; 32], exits_root: [5; 32], exits_total: 6 };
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
        "profile": "everyday80", "leaves": leaves, "spent": [], "records": records })
}

fn swap(of: &Value) -> Value {
    json!({ "shieldedSwap": { "of": of, "sell": false, "amount": "2500000000", "least": "400", "until": "99" } })
}

#[test]
fn a_shielded_swap_is_shown_and_then_left_for_the_prover() {
    use dreggference_wire::pool_spend::quad_path_root;
    me();
    let of = shielded();
    let held = ask1("holdings", json!({ "of": of, "pins": pins() })).unwrap();
    assert_eq!(held.as_array().unwrap().iter().map(|h| (h["leafIndex"].as_str().unwrap(), h["asset"].as_str().unwrap())).collect::<Vec<_>>(), [("6", "0"), ("7", "0"), ("8", "7"), ("9", "0")]);
    let request = swap(&of);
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
    let key = solana2_wallet::engine::shielded_note::ShieldedKey { asset: 7, pool: solana2_wallet::engine::solana_key(&[0xb0; 32]), slack: [4096; 2], floor: 1000, epoch_slots: 16 };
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

    // When the batch pays 450, the wallet finds the payout and the change by scanning, and the note that was spent is spent.
    let mut after = of.clone();
    let paid = offer.payout(7, 450).commitment();
    let mut payout = s["payout"].clone();
    payout["commitment"] = json!(hex(&paid));
    payout["paid"] = json!("450");
    for (list, more) in [("leaves", vec![json!(hex(&paid)), s["change"]["commitment"].clone()]), ("records", vec![payout, s["change"].clone()]), ("spent", vec![s["nullifier"].clone()])] {
        after[list].as_array_mut().unwrap().extend(more);
    }
    let held = ask1("holdings", json!({ "of": after, "pins": pins() })).unwrap();
    let held: Vec<_> = held.as_array().unwrap().iter().map(|h| (h["amount"].as_str().unwrap(), h["spent"].as_bool().unwrap())).collect();
    assert_eq!(held, [("5000000000", false), ("3000000000", true), ("900", false), ("2000000000", false), ("450", false), ("500000000", false)]);
    // The next one takes another note.
    assert!(text_of(&review(&swap(&after))).contains("a note of 5 SOL"));
}

#[test]
fn a_spend_that_does_not_add_up_is_refused_before_it_is_proved() {
    me();
    let of = shielded();
    for (at, v, why) in [
        ("/shieldedSwap/least", json!("0"), "without a limit"), ("/shieldedSwap/amount", json!("0"), "an offer of nothing"), ("/shieldedSwap/amount", json!("5000000001"), "no unspent note"),
        ("/shieldedSwap/of/leaves/7", json!(hex(&[9; 32])), "comes back"), ("/shieldedSwap/of/records", json!([]), "no unspent note"), ("/shieldedSwap/of/asset", json!("0"), "lamports for lamports"),
        ("/shieldedSwap/to", json!("01"), "Not a payment address"),
    ] {
        let mut request = swap(&of);
        if at.ends_with("/to") { request["shieldedSwap"]["to"] = v } else { *request.pointer_mut(at).unwrap() = v }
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
        request["shieldedSwap"][k] = v;
        if k == "sell" { request["shieldedSwap"]["amount"] = json!("900") }
        let r = review(&request);
        assert_eq!(r["refused"], Value::Null, "{k}");
        assert_eq!(text_of(&r).contains("Paid to somebody else"), k == "to");
        assert!(sign(&request, &shown).unwrap_err().contains("not the one that was shown") && take_job().is_none(), "{k}");
    }
    let mut elsewhere = swap(&of);
    elsewhere["shieldedSwap"]["of"]["account"] = json!(hex(&[0xc6; 32]));
    assert!(sign(&elsewhere, &shown).is_err());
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

#[test]
fn a_disclosure_says_what_it_says() {
    use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
    use dreggference_wire::pool5::DrgPool5Note;
    use dreggference_wire::pool5_joinsplit::{pool5_assoc_clean_leaf, pool5_assoc_gap_leaf};
    me();
    let cm = DrgPool5Note::standard([0; 32], 77, [5; 32], [3; 24]).commitment();
    let path = |n: u8| -> Vec<QuadStep> { (0..3).map(|i| QuadStep { position: i, siblings: [[n + i; 32]; 3] }).collect() };
    let written = |p: &[QuadStep]| p.iter().map(|s| json!({ "position": s.position, "siblings": s.siblings.map(|x| hex(&x)) })).collect::<Vec<_>>();
    let (clean, gap) = (path(10), path(20));
    let request = json!({ "audience": "https://desk.example", "challenge": hex(&[1; 32]), "expires": "99", "scope": hex(&[2; 32]),
        "cleanRoot": hex(&quad_path_root(&pool5_assoc_clean_leaf(12, &cm), &clean)), "badGapRoot": hex(&quad_path_root(&pool5_assoc_gap_leaf(12, 20), &gap)),
        "items": [{ "commitment": hex(&cm), "leafIndex": "12", "innocence": { "cleanPath": written(&clean), "gap": ["12", "20"], "gapPath": written(&gap) }, "opening": null }] });
    let r = ask1("discloseReview", json!({ "request": request })).unwrap();
    assert!(!r.to_string().contains("77"), "the amount stays the wallet's");
    let mut d = ask1("disclose", json!({ "request": request, "shown": r["shown"], "random": hex(&[1; 32]) })).unwrap();
    assert!(ask1("verifyDisclosure", json!({ "disclosure": d })).is_ok());
    d["statement"]["audience"] = json!("https://other.example");
    assert!(ask1("verifyDisclosure", json!({ "disclosure": d })).unwrap_err().contains("not of this disclosure"));
    // A deposit whose key, 13, is at the end of its gap, is in the bad set.
    let mut bad = request.clone();
    bad["badGapRoot"] = json!(hex(&quad_path_root(&pool5_assoc_gap_leaf(13, 20), &gap)));
    bad["items"][0]["innocence"]["gap"] = json!(["13", "20"]);
    assert!(ask1("discloseReview", json!({ "request": bad })).unwrap_err().contains("outside the bad set"));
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
    vector("order", json!({ "order": { "pool": hex(&[&[4; 32][..], &[0; 18]].concat()), "asset": "7", "sell": true, "amount": "100", "least": "90", "fee": "1", "until": "500", "owner": hex(&[2; 32]), "nonce": "3" } }));
    lines.push(format!("message {}", hex(&m)));
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../fixtures/vectors.txt");
    let made = lines.join("\n") + "\n";
    if std::env::var_os("WRITE_FIXTURES").is_some() {
        std::fs::write(file, &made).unwrap();
    }
    assert!(std::fs::read_to_string(file).unwrap() == made, "fixtures/vectors.txt: run with WRITE_FIXTURES=1");
}
