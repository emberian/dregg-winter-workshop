// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real CLI, local holder journals, child VM and proof verified against the
//! parent's claim. Loopback serves fixture vault bytes, NOT an L1 deployment.
use std::collections::BTreeMap;
use std::fs;
use std::process::Command;
use std::sync::{Arc, Mutex};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use dsig_solana_wire::bridge_vault as vault;
use http_body_util::{BodyExt as _, Full};
use hyper::{Request, Response, body::Incoming, service::service_fn};
use hyper_util::rt::TokioIo;
use panzk_zkvm::solana_squared::step::{
    Batch, Ledger, Root, account,
    child::{self, Code},
    fold, home_of, tx_of, wide,
};
use panzk_zkvm::solana_squared::{NATIVE, evidence::Proof, net};
use serde_json::{Value, json};
use solana_squared_node::{
    below::{Act, Below, Entry, Kept, Next, Settle},
    book::{PLAIN, address_of},
    cli::{KeygenOptions, generate_cluster_configs},
    config::NetworkManifest,
    core::rooms_dir,
    holder::Holder,
    l1,
};

// Compile the public reader against precisely the same state types as
// escape-wasm's frozen_reader. No wasm toolchain needed for this parity test.
mod frozen_reader {
    pub use panzk_zkvm::solana_squared::{VkAccount, net, step::Ledger};
}
#[path = "../../../../dreggference/web/wallet-ext/escape-wasm/src/ledger_payment.rs"]
mod browser;

fn hex(k: &Root) -> String {
    hex::encode(address_of(k))
}

#[derive(Default)]
struct Server {
    get: BTreeMap<String, Value>,
    vault: Value,
    posted: Vec<Value>,
}

impl Server {
    async fn listen(state: Arc<Mutex<Self>>) -> String {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        tokio::spawn(async move {
            while let Ok((socket, _)) = listener.accept().await {
                let state = state.clone();
                let respond = service_fn(move |req: Request<Incoming>| {
                    let state = state.clone();
                    async move {
                        let (head, body) = req.into_parts();
                        let bytes = body.collect().await.unwrap().to_bytes();
                        let mut s = state.lock().unwrap();
                        let value = match head.uri.path() {
                            "/" => {
                                let rpc: Value = serde_json::from_slice(&bytes).unwrap();
                                assert_eq!(rpc["method"], "getMultipleAccounts");
                                assert_eq!(rpc["params"][1]["commitment"], "finalized");
                                json!({"result":{"value":[s.vault]}})
                            }
                            "/act" => {
                                s.posted.push(serde_json::from_slice(&bytes).unwrap());
                                // A dishonest operator claiming settlement is no receipt.
                                json!({"ok":{"state":"settled"}})
                            }
                            path => json!({"ok":s.get.get(path)}),
                        };
                        Ok::<_, std::convert::Infallible>(Response::new(Full::new(bytes::Bytes::from(value.to_string()))))
                    }
                });
                hyper::server::conn::http1::Builder::new().serve_connection(TokioIo::new(socket), respond).await.unwrap();
            }
        });
        url
    }

    fn publish(&mut self, m: &NetworkManifest, code: &Code, path: &[Root; 2], outer: Kept) {
        let of = m.step_chain().unwrap();
        let ledger = enclosing(of.instance(), code, path[0], &outer.ledger);
        let below = Below::from([(path[0], Arc::new(outer))]);
        Kept::hold(&below, &ledger, code).unwrap();
        let mut b = vec![0; vault::VAULT_SPACE];
        b[..8].copy_from_slice(vault::VAULT_SEED);
        b[vault::V_EXECUTION..vault::V_EXECUTION + 32].copy_from_slice(&l1::execution_name(m).unwrap());
        b[vault::V_STATE..vault::V_LAST_BATCH].copy_from_slice(&wide(&ledger.root()));
        b[vault::V_INBOX..vault::V_INBOX_CHAIN].copy_from_slice(&ledger.inbox.to_le_bytes());
        self.vault = json!({
            "owner":bs58::encode(m.program_id().unwrap()).into_string(), "executable":false, "lamports":1,
            "data":[STANDARD.encode(b), "base64"],
        });
        let k = &path[0];
        self.get.insert(
            format!("/light/account/{}", hex(k)),
            json!({
                "key_hex":hex(k), "account_hex":hex::encode(ledger.get(k).unwrap().to_bytes()),
                "opening_hex":hex::encode(ledger.open(k).to_bytes()),
                "escape":{"one_time":hex::encode(ledger.escape(k, dsig_solana_wire::wind_out::ONE_TIME).unwrap())},
            }),
        );
        for p in [&path[..1], &path[..]] {
            let told = Kept::find(&ledger, &below, &of, code, p).unwrap().json(code);
            self.get.insert(format!("/ledger/{}", p.iter().map(hex).collect::<Vec<_>>().join("/")), told);
        }
    }
}

// Fixture for a previously funded child of this parent.
fn enclosing(inst: Root, code: &Code, key: Root, child: &Ledger) -> Ledger {
    let l = Ledger::genesis(vec![(key, account(&code.vk(), &child.root()))], &[code.vk()]).unwrap();
    let mut b = Batch::new(inst, &l);
    b.deposit_back(key, child.vault, [8; 4]).unwrap();
    b.ledger().clone()
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn named_child_payment() {
    let dir = tempfile::tempdir().unwrap();
    let server = Arc::new(Mutex::new(Server::default()));
    let url = Server::listen(server.clone()).await;
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 8,
        pool: false,
        no_lattice_tibe: true,
        ..KeygenOptions::new(dir.path().join("network"))
    })
    .unwrap();
    let m = &made.manifest;
    let code = Code { tree: m.execution.tree().unwrap().unwrap() };
    let path = [1, 2].map(|n| home_of(&code.vk(), None, &Ledger::default().root(), n));
    let named = path.iter().map(hex).collect::<Vec<_>>().join("/");
    let parent = child::below(&m.step_chain().unwrap(), &path[0]);
    let of = child::below(&parent, &path[1]);
    let [alice, bob] = [("alice", 70u8), ("bob", 71)].map(|(name, n)| {
        let key = dir.path().join(name);
        fs::write(&key, hex::encode([n; 32])).unwrap();
        let h = Holder::load(&key, &of.instance()).unwrap();
        h.opened().unwrap();
        h
    });
    let open = [&alice, &bob].map(|h| Act::Open { vk: h.first, commitment: PLAIN, number: 0 });
    let dep = Entry { to: alice.account, lamports: 1_000, back: [8; 4] };
    let kept = Next::of(&of, &code, &Kept::default(), &[dep], &open).unwrap().after;
    let outer =
        Kept { ledger: enclosing(parent.instance(), &code, path[1], &kept.ledger), below: Below::from([(path[1], Arc::new(kept.clone()))]), batches: 1 };
    server.lock().unwrap().publish(m, &code, &path, outer.clone());
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .current_dir(dir.path())
            .env(l1::RPC_URL, &url)
            .arg("ledger")
            .args(args)
            .arg("--network")
            .arg(&made.network)
            .args(["--node", &url, "--in", &named])
            .output()
            .unwrap();
        if out.status.success() { Ok(String::from_utf8(out.stdout).unwrap()) } else { Err(String::from_utf8(out.stderr).unwrap()) }
    };
    let save = |file: &str, value: &Value| fs::write(dir.path().join(file), value.to_string()).unwrap();
    let journal = |who: &str| fs::read(dir.path().join(format!("{who}.signed"))).unwrap();
    let [from, to] = [alice.account, bob.account].map(|k| hex(&k));
    // A direct offer still uses the original commands. Mutating it must
    // neither consume a recipient nonce nor send anything to the operator.
    let offer: Value = serde_json::from_str(&run(&["pay", "--key", "alice", "--payee", &to, "--lamports", "10"]).unwrap()).unwrap();
    let direct = || run(&["accept", "--key", "bob", "--to", &url, "--payment", "direct.json"]);
    let fresh = journal("bob");
    for change in 0..6 {
        let mut bad = offer.clone();
        match change {
            0 => bad["fee"] = json!(1),
            1 => bad["exits"] = json!([{"to":bob.account,"lands":false,"lamports":1}]),
            2 => bad["legs"].as_array_mut().unwrap().push(offer["legs"][0].clone()),
            3 => bad["legs"][0]["new_commitment"] = json!([3, 4, 5, 6]),
            4 => bad["legs"][1]["lamports"] = json!(9),
            _ => bad["salt"] = json!([0, 0, 0, 0]),
        }
        save("direct.json", &bad);
        assert!(direct().is_err(), "accepted direct mutation {change}");
    }
    assert_eq!(journal("bob"), fresh);
    assert!(server.lock().unwrap().posted.is_empty());
    let request =
        |lamports: &str, fee: &str| run(&["request", "--key", "bob", "--payer", &from, "--lamports", lamports, "--fee", fee, "--reference", "order 14"]);
    let unused = journal("bob");
    for (amount, fee) in [("0", "0"), ("999", "2"), ("1", "18446744073709551615")] {
        assert!(request(amount, fee).is_err());
    }
    assert_eq!(journal("bob"), unused);
    let req: Value = serde_json::from_str(&request("125", "3").unwrap()).unwrap();
    assert_ne!(journal("bob"), unused);
    save("request.json", &req);
    let review = || run(&["review", "--request", "request.json"]);
    let pin = run(&["pin"]).unwrap();
    let web = |request: &Value, answer: Option<&Value>, change: &str| {
        let s = server.lock().unwrap();
        let mut b = STANDARD.decode(s.vault["data"][0].as_str().unwrap()).unwrap();
        let mut input = json!({
            "pin":pin, "request": request.to_string(), "answer":answer.map(Value::to_string),
            "vault":hex::encode(m.vault_address().unwrap()), "owner":hex::encode(m.program_id().unwrap()), "executable":false,
            "opening":s.get[&format!("/light/account/{}", hex(&path[0]))]["escape"]["one_time"],
            "snapshots":[s.get[&format!("/ledger/{}", hex(&path[0]))],s.get[&format!("/ledger/{named}")]]
        });
        match change {
            "" => (),
            "network" => b[vault::V_EXECUTION] ^= 1,
            "frozen" => b[vault::V_FROZEN] = 1,
            "opening" => input["opening"] = json!("01"),
            "prefix" => input["snapshots"][0]["state_hex"] = input["snapshots"][1]["state_hex"].clone(),
            "duplicate" => input["request"] = json!(request.to_string().replacen('{', "{\"credit_hex\":\"00\",", 1)),
            "owner" | "vault" => input[change] = json!(to),
            "executable" => input[change] = json!(true),
            _ => panic!("unknown mutation"),
        }
        browser::check(serde_json::from_value(input).unwrap(), &b)
    };
    let reviewed = web(&req, None, "").unwrap();
    assert_eq!(reviewed["state"], "request");
    assert_eq!(reviewed["total"], "128");
    assert!(reviewed["body"].is_null());
    for change in ["owner", "vault", "executable", "network", "frozen", "opening", "prefix", "duplicate"] {
        assert!(web(&req, None, change).is_err(), "browser trusted {change}");
    }
    let display = review().unwrap();
    assert!(display.contains("order 14") && display.contains("total debit 128 lamports") && display.contains(&named));
    let pay = |who: &str, payee: &str, n: &str, cap: &str, reference: &str| {
        run(&["pay", "--key", who, "--payee", payee, "--lamports", n, "--request", "request.json", "--max-fee", cap, "--reference", reference])
    };
    let authorize = || pay("alice", &to, "125", "3", "order 14");
    let unused = journal("alice");
    assert!(
        run(&["pay", "--key", "alice", "--payee", &to, "--lamports", "125", "--request", "request.json", "--reference", "order 14"])
            .unwrap_err()
            .contains("exceeds")
    );
    assert!(pay("alice", &to, "125", "2", "order 14").unwrap_err().contains("exceeds"));
    assert!(pay("alice", &from, "125", "3", "order 14").is_err());
    assert!(pay("bob", &to, "125", "3", "order 14").is_err());
    assert!(pay("alice", &to, "124", "3", "order 14").is_err());
    assert!(pay("alice", &to, "125", "3", "order 15").is_err());
    for (field, value) in [
        ("execution", from.as_str()),
        ("ledger", &hex(&path[1])),
        ("instance", &to),
        ("payer", &to),
        ("payee", &from),
        ("reference", "order 15"),
        ("fee", "2"),
        ("slot", "1"),
        ("lamports", "126"),
        ("payer_before", "999"),
        ("payee_before", "1"),
        ("nonce", &to),
    ] {
        let mut bad = req.clone();
        bad["terms"][field] = json!(value);
        save("request.json", &bad);
        assert!(web(&bad, None, "").is_err(), "browser trusted request {field}");
        assert!(review().is_err(), "accepted changed {field}");
    }
    let mut bad = req.clone();
    bad["terms"]["nonce"] = json!(to);
    save("request.json", &bad);
    assert!(authorize().unwrap_err().contains("signature"));
    save("request.json", &req);
    // The node cannot choose either proof key, even if it hands out the
    // same ledger state. The caller's local manifest pins the network.
    let mut wrong = m.clone();
    let solana_squared_node::config::L1ExecutionKind::L1ZkProof { tree, .. } = &mut wrong.execution;
    *tree = Some(from.clone());
    wrong.save(&made.network).unwrap();
    assert!(authorize().unwrap_err().contains("proof keys"));
    m.save(&made.network).unwrap();
    let child_url = format!("/ledger/{named}");
    for field in ["address", "code", "instance", "commitment", "state_hex"] {
        let old = {
            let mut s = server.lock().unwrap();
            std::mem::replace(&mut s.get.get_mut(&child_url).unwrap()[field], json!(from))
        };
        assert!(web(&req, None, "").is_err(), "browser trusted node {field}");
        assert!(authorize().is_err(), "accepted node's {field}");
        server.lock().unwrap().get.get_mut(&child_url).unwrap()[field] = old;
    }
    assert_eq!(journal("alice"), unused);
    let answer: Value = serde_json::from_str(&authorize().unwrap()).unwrap();
    assert_ne!(journal("alice"), unused);
    assert!(server.lock().unwrap().posted.is_empty());
    let accept = || run(&["accept", "--to", &url, "--request", "request.json", "--payment", "answer.json"]);
    let receipt = || run(&["receipt", "--request", "request.json", "--payment", "answer.json"]);
    for (field, value) in [("transaction", json!(to)), ("debit_hex", req["credit_hex"].clone()), ("exits", json!([])), ("fee", json!("4"))] {
        let mut bad = answer.clone();
        bad[field] = value;
        save("answer.json", &bad);
        assert!(web(&req, Some(&bad), "").is_err(), "browser trusted answer {field}");
        assert!(accept().is_err(), "accepted changed {field}");
    }
    assert!(server.lock().unwrap().posted.is_empty());
    save("answer.json", &answer);
    assert!(accept().unwrap().contains("Submitted"));
    assert!(receipt().unwrap_err().contains("not found"));
    let checked = web(&req, Some(&answer), "").unwrap();
    assert_eq!(checked["state"], "authorized");
    let act: Act = {
        let s = server.lock().unwrap();
        assert_eq!(s.posted.len(), 1);
        // A trip through JS Number would round the transaction's u64 words.
        assert_eq!(serde_json::from_str::<Value>(checked["body"].as_str().unwrap()).unwrap(), s.posted[0]);
        serde_json::from_value(s.posted[0].clone()).unwrap()
    };
    let Act::Move { salt, legs, exits, fee } = &act else { panic!("not a payment") };
    assert!(exits.is_empty() && *fee == 3 && legs.len() == 2);
    assert_eq!((legs[0].account, legs[1].account, legs[0].lamports, legs[1].lamports), (alice.account, bob.account, -128, 125));
    assert!(legs.iter().all(|l| l.new_commitment == PLAIN && l.signer_pubkey_hex.is_none()));
    let tx = tx_of(salt, &[], [alice.account, bob.account].into_iter());
    assert_eq!(answer["transaction"], hex(&tx));
    let mut settlement =
        Settle { account: path[1], number: kept.batches, entries: vec![], acts: vec![act], with: vec![], at: 0, fee: 0, proof_hex: Default::default() };
    settlement.prove_programs(&parent, &code, &kept, &[], || [41; 32]).unwrap();
    let (mut batch, mut proofs, mut below) = (Batch::new(parent.instance(), &outer.ledger), vec![], outer.below.clone());
    settlement.run(&parent, &code, &mut batch, &mut proofs, &mut below).unwrap();
    batch.run().unwrap();
    let [Proof::Child(leg)] = proofs.as_slice() else { panic!("expected one child proof") };
    let [claim] = batch.claims() else { panic!("expected only the ledger leg") };
    let keys = fold::Keys::read(&rooms_dir().parent().unwrap().join("verifier")).unwrap();
    let proved = leg.below(&keys, &parent.instance(), claim).unwrap();
    assert!(proved.span.claims.is_empty());
    proved.span.holds().unwrap();
    let after = &below[&path[1]].ledger;
    let has = |h: &Holder| net(&after.get(&h.account).unwrap().holds(), NATIVE);
    assert_eq!((has(&alice), has(&bob), after.fees, after.vault), (872, 125, 3, 1_000));
    assert!(after.is_done(&tx));
    let settled = Kept { ledger: batch.ledger().clone(), batches: 2, below };
    let settled_vault = {
        let mut s = server.lock().unwrap();
        let old = s.vault.clone();
        s.publish(m, &code, &path, settled.clone());
        std::mem::replace(&mut s.vault, old)
    };
    assert!(web(&req, Some(&answer), "").unwrap_err().contains("finalized vault"));
    assert!(receipt().unwrap_err().contains("finalized vault"));
    server.lock().unwrap().vault = settled_vault;
    let confirmed = web(&req, Some(&answer), "").unwrap();
    assert_eq!(confirmed["state"], "settled");
    assert_eq!(confirmed["transaction"], hex(&tx));
    assert!(confirmed["body"].is_null());
    assert!(web(&req, None, "").is_err());
    assert!(receipt().unwrap().contains("Settled through the parent vault"));
    assert!(accept().unwrap_err().contains("already settled"));
    assert_eq!(server.lock().unwrap().posted.len(), 1);
    // A transaction marker alone cannot certify the two account effects.
    let mut changed = settled;
    let other = Next::of(&of, &code, &changed.below[&path[1]], &[dep], &[]).unwrap().after;
    assert!(other.ledger.is_done(&tx));
    changed.ledger = enclosing(parent.instance(), &code, path[1], &other.ledger);
    changed.below.insert(path[1], Arc::new(other));
    server.lock().unwrap().publish(m, &code, &path, changed);
    assert!(web(&req, Some(&answer), "").unwrap_err().contains("exact payment effects"));
    assert!(receipt().unwrap_err().contains("exact payment effects"));
}
