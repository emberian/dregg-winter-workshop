// SPDX-License-Identifier: AGPL-3.0-or-later
//! Alice takes a name on a network as `localnet up` makes it, and Bob, who has nothing of hers but the name, pays her a private note. Both go through the network's public front, and what they
//! hold the front's answers against is the browser's own module (`dreggference/web/wallet-ext/names-wasm`) and an account that [`Net::shown`] has checked under a certified header.
use super::cash::{checked, shield, wallet, wire};
use super::*;
use panzk_zkvm::solana_squared::shielded_note::{renew_binding, renew_notes};
use panzk_zkvm::solana_squared::step::closing::directory::lease_pay_salt;
use panzk_zkvm::solana_squared::step::{Batch, Keys, Ledger};
use solana_squared_node::cli::{DIRECTORY_LEASE_LAMPORTS, DIRECTORY_LEASE_SLOTS};
use solana_squared_node::config::load_secret_32;
use solana_squared_node::names::v2::Pins;
use std::fs;
use std::process::{Child, Command, Stdio};

const PLAIN: Root = [1, 0, 0, 0];

struct FrontProc {
    child: Child,
    node_url: String,
}
impl Drop for FrontProc {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}


/// A browser at the front: its module, and the bytes of every request that it sent.
struct Browser<'a> {
    n: &'a Net,
    front: String,
    desk: solana2_names::Desk,
    sent: Vec<(String, Vec<u8>)>,
    /// What every random value of it comes from.
    drawn: u8,
}

impl Browser<'_> {
    fn call(&mut self, request: Value, blob: &[u8]) -> (Value, Vec<u8>) {
        self.desk.call(request.to_string().as_bytes(), blob).unwrap()
    }

    fn random(&mut self) -> String {
        self.drawn += 1;
        hex::encode([self.drawn; 32])
    }

    fn node(&mut self, path: &str, body: Option<Vec<u8>>) -> Vec<u8> {
        let (status, r) = http(if body.is_some() { "POST" } else { "GET" }, &format!("{}{path}", self.front), &[], body.as_deref());
        let mut out = Vec::new();
        r.into_reader().read_to_end(&mut out).unwrap();
        assert_eq!(status, 200, "{path}: {}", String::from_utf8_lossy(&out));
        self.sent.push((path.into(), body.unwrap_or_default()));
        out
    }

    /// The committee and the lease of the directory as it is now, checked against the account.
    fn terms(&mut self) -> (Value, Vec<u8>, Value) {
        let view = ask("GET", &format!("{}/names/v2/params", self.front), None).unwrap();
        let state = self.n.shown(&key_of(&unhex(&view["key_hex"]).try_into().unwrap())).account.as_vk().unwrap().commitment;
        let scope = solana_squared_node::names::Names::scope(&self.n.inst);
        Pins::read(&view, &scope, &state).unwrap();
        let root = json!({ "root": { "account": view["key_hex"], "state": hex::encode(&state[..32]), "instance": hex_of(&self.n.inst), "boundFrame": view["boundFrame"] } });
        self.call(root.clone(), &[]);
        // Another account's state is not taken, nor another lease than the account's.
        let mut lie = root.clone();
        lie["root"]["account"] = json!(hex::encode([7; 32]));
        assert!(solana2_names::Desk::default().call(lie.to_string().as_bytes(), &[]).is_err());
        let params = unhex(&view["params"]);
        let mut cheap = view["boundFrame"].clone();
        cheap["lamports"] = json!("1");
        let terms = |frame: &Value| json!({ "v2": { "terms": { "v2": view["v2"], "boundFrame": frame } } });
        assert!(self.desk.call(terms(&cheap).to_string().as_bytes(), &params).is_err());
        let (quote, _) = self.call(terms(&view["boundFrame"]), &params);
        (quote, params, view)
    }

    /// What the committee makes of a handle that it does not see. With `register`, its receipts for it too.
    fn evaluate(&mut self, handle: &str, quote: &Value, params: &[u8], snapshot: Option<(&str, &[u8])>) {
        let pin = unhex(&quote["committee"]);
        let seats: Vec<u8> = (0..quote["threshold"].as_u64().unwrap() as u8).collect();
        let mask = seats.iter().fold(0u16, |m, i| m | 1 << i).to_le_bytes();
        let random = self.random();
        let (_, owner) = self.call(json!({ "v2": { "ticket": { "random": random, "seats": seats } } }), &[]);
        let grant = self.node("/names/v2/ticket", Some([&pin[..], &mask, &owner].concat()));
        let mut begin = json!({ "instance": hex_of(&self.n.inst), "locator": { "kind": "GlobalHandle", "handle": handle }, "random": self.random(), "grant": hex::encode(grant) });
        let blob = match snapshot {
            Some((digest, bytes)) => { begin["pin"] = json!(digest); bytes }
            None => { begin["committee"] = quote["committee"].clone(); params }
        };
        let (_, blind) = self.call(json!({ "v2": { "begin": begin } }), blob);
        let mut round = |b: &mut Self, body: &[u8]| -> Vec<u8> {
            seats.iter().flat_map(|id| b.node("/names/v2/blind-eval", Some([&pin[..], &[*id, 0], body].concat()))).collect()
        };
        let shares = round(self, &blind);
        if snapshot.is_some() {
            assert_eq!(self.call(json!({ "v2": "unblind" }), &shares).0["step"], "ready");
        } else {
            let random = self.random();
            let (step, issue) = self.call(json!({ "v2": { "issue": { "random": random } } }), &shares);
            assert_eq!(step["step"], "certify");
            let receipts = round(self, &issue);
            assert_eq!(self.call(json!({ "v2": "certified" }), &receipts).0["step"], "ready");
        }
    }

    /// Whoever has `@handle`: what their record says, with nothing sent that says which handle.
    fn find(&mut self, handle: &str) -> Value {
        let (quote, params, view) = self.terms();
        let pin = text(&view["v2"]["snapshot"]).to_owned();
        let snapshot = self.node("/names/v2/snapshot", None);
        self.evaluate(handle, &quote, &params, Some((&pin, &snapshot)));
        let random = self.random();
        let (_, query) = self.call(json!({ "v2": { "ask": { "random": random } } }), &[]);
        let reply = self.node(&format!("/names/v2/ask/{pin}"), Some(query));
        self.call(json!({ "v2": "finish" }), &reply).0
    }
}

/// What a request looks like to who answers it: its path, and how long it is.
fn seen(sent: &[(String, Vec<u8>)]) -> Vec<(String, usize)> {
    sent.iter().map(|(p, b)| (p.clone(), b.len())).collect()
}

#[test]
fn a_stranger_takes_a_name_and_is_paid_a_private_note_by_it() {
    let dir = tempfile::tempdir().unwrap();
    let net_dir = dir.path().join("net");
    let options = LocalnetOptions {
        provers: 1, relays: Some(0), base_port: free_ports(), max_seqs: 32, program: Some(vault_program()),
        binary: Some(env!("CARGO_BIN_EXE_solana-squared").into()), ..LocalnetOptions::new(&net_dir)
    };
    let net = Net::of(std::thread::scope(|s| s.spawn(|| localnet_up(&options)).join().unwrap()).unwrap(), dir);
    // Put a real `front` proxy in front of light-client (same topology as `scripts/browser-network.mjs`).
    let front_dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(front_dir.path().join("web")).unwrap();
    fs::write(front_dir.path().join("web/index.html"), "<!doctype html>").unwrap();
    let front_bind = format!("127.0.0.1:{}", free_ports());
    let front_toml = front_dir.path().join("front.toml");
    fs::write(
        &front_toml,
        format!(
            "bind_addr = {front_bind:?}\nweb_root = {:?}\nnode = {:?}\nothers = [{:?}]\nsequencer = {:?}\n\
             [limits]\nlooks = 100000\nactions = 100000\nall_actions = 100000\nqueries = 100000\nall_queries = 100000\n",
            front_dir.path().join("web"),
            net.gateway,
            net.sequencer,
            net.sequencer,
        ),
    )
    .unwrap();
    let front_proc = FrontProc {
        child: Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args(["front", "--config"])
            .arg(&front_toml)
            .stdout(Stdio::null())
            .spawn()
            .unwrap(),
        node_url: format!("http://{front_bind}/node"),
    };
    until("front proxy health", || {
        ureq::get(&format!("{}/health", front_proc.node_url)).call().ok().map(drop)
    });
    let front = &front_proc.node_url;

    let front = front_proc.node_url.clone();
    let env = PoolEnv::of(net.m()).unwrap().unwrap();
    let row = ask("GET", &format!("{front}/state"), None).unwrap()["venueProofs"].as_array().unwrap().iter().find(|r| r["venue"] == "directoryV2").unwrap().clone();
    assert_eq!((&row["proofMode"], &row["address"]), (&json!("l1_proof"), &json!(hex::encode(address_of(&solana_squared_node::names::account())))));

    // --- Alice takes @alice, from an account that nobody has seen before ---
    let treasury = SigningKey::from_bytes(&load_secret_32(net.of.dir.join("keys/directory-treasury.key")).unwrap()).verifying_key().to_bytes();
    let alice = wallet(14);
    let payer = Keys::new([0x31; 32]);
    let from = home_of(&payer.vk(), None, &PLAIN, 0);
    net.act(|_| MempoolAction::CreateAccount { vk: payer.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None });
    net.deposit(&address_of(&from), 5_000_000);
    let mut hers = Browser { n: &net, front: front.clone(), desk: Default::default(), sent: vec![], drawn: 0 };
    let (quote, params, _) = hers.terms();
    assert_eq!([&quote["lamports"], &quote["slots"], &quote["treasury"]], [&json!(DIRECTORY_LEASE_LAMPORTS.to_string()), &json!(DIRECTORY_LEASE_SLOTS.to_string()), &json!(hex::encode(treasury))]);
    hers.evaluate("alice", &quote, &params, None);
    let job = oblivious_naming::job::Job {
        secret: [0x44; 32], random: [0x55; 32], scope: solana_squared_node::names::Names::scope(&net.inst), guardians: [0; 32], replaces: None,
        account: address_of(&from), solana: [0; 32], payment: alice.payee(1).0, name: "alice".into(),
    };
    let slot = num(&quote["slot"]);
    let meta = json!({ "slot": quote["nextSlot"], "expiry": (slot + 500).to_string(), "mode": "global_handle", "toprfKeyCommit": quote["committee"] }).to_string();
    let body = [b"DRGNV2J1".as_slice(), &(meta.len() as u32).to_le_bytes(), meta.as_bytes(), &job.to_bytes()].concat();
    let (_, signed) = hers.call(json!({ "v2": "register" }), &body);
    let signed: Value = serde_json::from_slice(&signed).unwrap();
    // The lease: a leg of her account beside the directory's, and an exit to the treasury, under one transaction that names the registration.
    let stmt: [u8; 50] = unhex(&signed["statement"]).try_into().unwrap();
    let (seed, until, price) = ([0x77; 32], num(&net.get("/next")["slot"]) + 40, DIRECTORY_LEASE_LAMPORTS);
    let directory = solana_squared_node::names::account();
    let tx = tx_of(&lease_pay_salt(&stmt, key_of(&seed)), &[Crossing::value(key_of(&treasury), price)], [from, directory].into_iter());
    let held = net.shown(&from);
    let ledger = Ledger::genesis(vec![(from, held.account.clone())], &[]).unwrap();
    let digest = Batch::new(net.inst, &ledger).leg_digest_until(&tx, &from, &PLAIN, &Moves::lamports(-(price as i64)), held.nonce, until).unwrap();
    let auth = payer.sign(held.nonce, &digest).unwrap().to_bytes_until(until);
    let op = json!({ "op": "register", "record": signed["record"], "signature": signed["signature"], "attestation": signed["attestation"],
        "lease_payment": { "payer": hex::encode(address_of(&from)), "pay_salt_seed": hex::encode(seed), "auth": [hex::encode(auth)], "until": until } });
    let was = net.balances(&[treasury]);
    let receipt = ask("POST", &format!("{front}/names/v2/submit"), Some(&op)).unwrap();
    let batch = num(&receipt["seq"]);
    until_settled(&net, batch);
    assert_eq!(net.shown(&from).lamports, 5_000_000 - price);
    net.paid_out(batch, &[(treasury, price)], &was);

    // --- Bob has the name, and finds her by it ---
    let mut his = Browser { n: &net, front: front.clone(), desk: Default::default(), sent: vec![], drawn: 100 };
    let found = his.find("alice");
    assert_eq!((text(&found["step"]), &found["account"], &found["payment"]), ("opened", &json!(hex::encode(address_of(&from))), &json!(hex::encode(alice.payee(1).0))));
    let one = his.sent.len();
    assert_eq!(his.find("nobody")["step"], "absent");
    let (first, second) = his.sent.split_at(one);
    assert_eq!(seen(first), seen(second), "the node sees the same of a name that is there and of one that is not");
    assert!(his.sent.iter().all(|(_, b)| !b.windows(5).any(|w| w == b"alice")));
    // He saves her, and the next look says who she is to him.
    his.find("alice");
    his.call(json!({ "pin": { "petname": "Alice K" } }), &[]);
    assert_eq!(his.find("alice")["petname"], "Alice K");

    // --- And pays her out of his private balance ---
    let bob = wallet(15);
    let purse = user(51);
    let public = account_of(&purse);
    net.open_account(&purse);
    net.deposit(&address_of(&public), 200_000_000);
    let (note, record) = amm::pay_to(&bob.payee(1), NATIVE, 100_000_000, &[11; 32]).unwrap();
    shield(&net, &env, &purse, note, &record, 5_000);
    let (mine, tree) = bob.find(&checked(&net, &env));
    let (at, owned) = mine.iter().find(|(_, o)| o.note == note).unwrap();
    let to = Payee(unhex(&found["payment"]).try_into().unwrap());
    let (paid, kept) = amm::pay_to(&to, NATIVE, 40_000_000, &[12; 32]).unwrap();
    let (left, rest) = amm::pay_to(&bob.payee(2), NATIVE, 60_000_000, &[13; 32]).unwrap();
    let scope = amm::scope(&net.inst, &env.notes);
    let made = renew_notes(owned, paid.amount, (paid.owner_root, paid.salt), (left.owner_root, left.salt)).unwrap();
    let spend = Spending::new(scope, renew_binding(&scope), owned, *at, &tree, made, 0).unwrap().prove_for(net.m().bin_profile(), [14; 32], env.shielded.on_l1()).unwrap();
    let record = |r: &NoteRecord| { let w = wire(r); json!({ "commitment": w.commitment_hex, "leafIndex": "0", "ciphertext": w.ciphertext_hex, "body": w.body_hex, "sealed": null }) };
    // Without the record of what is left, everybody would see that somebody was paid.
    let bare = json!({ "spend": hex::encode(spend.to_bytes()), "kept": record(&kept), "rest": record(&kept) });
    assert!(net.post("/renew", &bare).unwrap_err().contains("without its record"));
    net.post("/renew", &json!({ "spend": hex::encode(spend.to_bytes()), "kept": record(&kept), "rest": record(&rest) })).unwrap();

    // She looks at her notes as she always does, and it is there: nothing to take, and nothing that he can take back.
    let state = checked(&net, &env);
    let (hers, _) = alice.find(&state);
    assert_eq!(hers.iter().map(|(_, o)| o.note).collect::<Vec<_>>(), [paid]);
    let said = state.to_string();
    for of_her in [hex::encode(paid.owner_root), hex::encode(alice.payee(1).0)] {
        assert!(!said.contains(&of_her), "the ledger does not say who was paid");
    }
    drop(front_proc);
}

/// Wait until Solana has settled the batch `seq`.
fn until_settled(n: &Net, seq: u64) {
    until("the registration to settle", || (n.see().seq > seq).then_some(()));
}
