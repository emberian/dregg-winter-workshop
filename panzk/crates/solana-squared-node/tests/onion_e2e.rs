// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet asks a running sequencer through two relays, by itself and by the gateway that serves the node's HTTP on its machine.
//! What the egress relay and the node exchange passes a tap, which stands for that relay: it sees no request, and changes none.

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use dregg_onion::blind_stream::BlindRelayHandle;
use dregg_onion::hornet::{SETUP_CAPSULE_LEN, WORKER_E2E_OVERHEAD, WorkerKeypair};
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_curve::{FlowEpochKey, FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowLadder, FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Owned, Spending};
use panzk_zkvm::solana_squared::shielded_note::{exit_binding, exit_notes, flow_order_binding};
use panzk_zkvm::solana_squared::step::{Keys as StepKeys, home_of, tx_of};
use serde_json::{Value, json};
use solana_squared_node::book::PoolEnv;
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{NetworkManifest, RoleConfig, write_secret_0600};
use solana_squared_node::net::{Daemon, spawn_daemon_with_shutdown};
use solana_squared_node::onion::{OnionClient, OnionRequest, OnionRoute, load_key, public_hex, run_gateway, spawn_relay};
use solana_squared_node::wire::MempoolAction;

const REQUEST_HEADER: usize = 8 + SETUP_CAPSULE_LEN + 4;

/// Copies connections to `to`, keeps what goes there, and flips a bit of the last byte while `spoil` is set.
struct Tap {
    addr: SocketAddr,
    sent: Arc<Mutex<Vec<Vec<u8>>>>,
    spoil: Arc<AtomicBool>,
}

fn tap(to: SocketAddr) -> Tap {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let t = Tap { addr: listener.local_addr().unwrap(), sent: Arc::default(), spoil: Arc::default() };
    let (sent, spoil) = (t.sent.clone(), t.spoil.clone());
    std::thread::spawn(move || {
        for conn in listener.incoming() {
            let (mut from, sent, spoil) = (conn.unwrap(), sent.clone(), spoil.clone());
            std::thread::spawn(move || {
                // The one request: its head has its length.
                let mut wire = vec![0u8; REQUEST_HEADER];
                from.read_exact(&mut wire).unwrap();
                let at = wire.len();
                wire.resize(at + u32::from_le_bytes(wire[at - 4..].try_into().unwrap()) as usize, 0);
                from.read_exact(&mut wire[at..]).unwrap();
                *wire.last_mut().unwrap() ^= u8::from(spoil.load(Ordering::SeqCst));
                sent.lock().unwrap().push(wire.clone());
                let mut node = TcpStream::connect(to).unwrap();
                node.write_all(&wire).unwrap();
                let _ = std::io::copy(&mut node, &mut from);
            });
        }
    });
    t
}

struct Net {
    node: Daemon,
    manifest: NetworkManifest,
    tap: Tap,
    route: OnionRoute,
    _relays: [BlindRelayHandle; 2],
}

async fn net(dir: &Path) -> Net {
    let mut made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.join("net")) }).unwrap();
    let dead_l1 = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap();
    made.manifest.l1_rpc_url = format!("http://{dead_l1}");
    let key_file = dir.join("onion.key");
    write_secret_0600(&key_file, &[0x3c; 32]).unwrap();
    let cfg = RoleConfig {
        bind_addr: "127.0.0.1:0".into(),
        onion_bind_addr: Some("127.0.0.1:0".into()),
        onion_key_file: Some(key_file.clone()),
        ..RoleConfig::load(&made.sequencer).unwrap()
    };
    let node = spawn_daemon_with_shutdown(cfg, made.manifest.clone()).await.unwrap();
    let tap = tap(node.onion_addr.unwrap());

    let bind = || TcpListener::bind("127.0.0.1:0").unwrap();
    let (ingress_key, egress_key) = (WorkerKeypair::from_seed(&[1; 32]), WorkerKeypair::from_seed(&[2; 32]));
    let (ingress_hex, egress_hex) = (public_hex(&ingress_key.public), public_hex(&egress_key.public));
    let egress = spawn_relay(egress_key, bind(), vec![tap.addr.to_string()], std::slice::from_ref(&ingress_hex)).unwrap();
    let ingress = spawn_relay(ingress_key, bind(), vec![egress.local_addr().to_string()], &[]).unwrap();
    let route = OnionRoute {
        ingress_addr: ingress.local_addr().to_string(),
        ingress_key_hex: ingress_hex,
        egress_addr: egress.local_addr().to_string(),
        egress_key_hex: egress_hex,
        node_addr: tap.addr.to_string(),
        node_key_hex: public_hex(&load_key(&key_file).unwrap().public),
    };
    Net { node, manifest: made.manifest, tap, route, _relays: [ingress, egress] }
}

/// The node's answer over plain HTTP.
fn http(base: &str, target: &str, body: Option<&Value>) -> (u16, Value) {
    let r = ureq::request(if body.is_some() { "POST" } else { "GET" }, &format!("{base}{target}")).timeout(Duration::from_secs(60));
    match body.map_or_else(|| r.clone().call(), |b| r.clone().send_bytes(b.to_string().as_bytes())) {
        Ok(a) | Err(ureq::Error::Status(_, a)) => (a.status(), serde_json::from_reader(a.into_reader()).unwrap()),
        Err(e) => panic!("{target}: {e}"),
    }
}

fn through(c: &OnionClient, target: &str, body: Option<&Value>) -> Result<(u16, Value), String> {
    let req = OnionRequest { post: body.is_some(), target: target.into(), body: body.map_or(vec![], |b| b.to_string().into_bytes()) };
    c.call(&req).map(|(status, b)| (status, serde_json::from_slice(&b).unwrap()))
}

include!("multi_node/swap.rs");

/// A real order under this network's epoch key, spending a note in a tree the sequencer has never seen.
/// The sequencer checks the admission proof before it looks up the spend's anchor.
fn shielded_swap(m: &NetworkManifest) -> Value {
    let pool = PoolEnv::of(m).unwrap().unwrap();
    assert!(pool.shielded.on_l1(), "onion relay test must run on a proof-settled network");
    let key = pool.flow_key.as_ref().unwrap();
    let (side, tick) = (FlowSide::Sell, 50);
    let lot = pool.ladder.collateral(side, tick).unwrap();
    let sk = [0x43; 32];
    let wallet = Wallet::from_seed(&[0x94; 32], &pool5_pk_prf(&sk));
    let to = wallet.address(&wallet.index(&[1; 8]));
    let (note, record) = amm::pay_to(&to, pool.amm.asset, 2 * lot, &[0x53; 32]).unwrap();
    let owned = record.open(&wallet, &sk).unwrap();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (at, _) = tree.insert(note.commitment()).unwrap();
    wallet_swap(m, key, &pool.ladder, &wallet, &(at, owned), &tree, side, lot, tick, [2, 3], 9).0
}

/// A real L1-proved shielded exit spending a SOL note.
fn shielded_exit(m: &NetworkManifest) -> Value {
    let pool = PoolEnv::of(m).unwrap().unwrap();
    assert!(pool.shielded.on_l1(), "onion relay test must run on a proof-settled network");
    let scope = amm::scope(&m.step_chain().unwrap().instance(), &pool.notes);
    let sk = [0x43; 32];
    let wallet = Wallet::from_seed(&[0x94; 32], &pool5_pk_prf(&sk));
    let to = wallet.address(&wallet.index(&[1; 8]));
    let (note, rec) = amm::pay_to(&to, NATIVE, 10_000_000, &[0x54; 32]).unwrap();
    let owned = rec.open(&wallet, &sk).unwrap();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (at, _) = tree.insert(note.commitment()).unwrap();
    let home = [0x77; 32];
    let to_root: [u64; 4] = std::array::from_fn(|i| u64::from_le_bytes(home[i * 8..i * 8 + 8].try_into().unwrap()));
    let (lamports, fee) = (5_000_000u64, 5_000u64);
    let back = wallet.address(&wallet.index(&[4; 8]));
    let (left, change) = amm::pay_to(&back, NATIVE, 10_000_000 - lamports - fee, &[0x55; 32]).unwrap();
    let made = exit_notes(&owned, lamports + fee, (left.owner_root, left.salt)).unwrap();
    let spend = Spending::new(scope, exit_binding(&scope, &to_root, lamports, fee), &owned, at, &tree, made, lamports + fee)
        .unwrap()
        .prove_for(m.bin_profile(), [0x16; 32], pool.shielded.on_l1())
        .unwrap();
    json!({
        "to": hex::encode(home),
        "lamports": lamports.to_string(),
        "fee": fee.to_string(),
        "spend": hex::encode(spend.to_bytes()),
        "change": record(&change),
    })
}

/// A real one-time-key transfer (`/submit` send) signed under this network's instance.
fn signed_send() -> Value {
    const PLAIN: [u64; 4] = [1, 0, 0, 0];
    let sender = StepKeys::new([0x5e; 32]);
    let receiver = StepKeys::new([0x5f; 32]);
    let from = home_of(&sender.vk(), None, &PLAIN, 0);
    let to = home_of(&receiver.vk(), None, &PLAIN, 0);
    let salt = [1, 2, 3, 4];
    let (lamports, fee) = (1_000_000u64, 5_000u64);
    let tx = tx_of(&salt, &[], [from, to].into_iter());
    let sig = sender.sign(0, &tx).unwrap();
    serde_json::to_value(MempoolAction::TransferOrExit {
        salt,
        from,
        from_new_commitment: PLAIN,
        to: Some(to),
        to_new_commitment: Some(PLAIN),
        to_new_vk: None,
        exit_recipient_hex: None,
        lamports,
        asset: NATIVE,
        token_amount: 0,
        fee,
        auth_hex: hex::encode(sig.to_bytes()),
        signer_pubkey_hex: None,
    })
    .unwrap()
}

#[tokio::test(flavor = "multi_thread")]
async fn a_wallet_asks_a_sequencer_through_two_relays() {
    let dir = tempfile::tempdir().unwrap();
    let net = net(dir.path()).await;
    let direct = format!("http://{}", net.node.addr);
    let gateway = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let local = format!("http://{}", gateway.local_addr().unwrap());
    let serving = tokio::spawn(run_gateway(gateway, OnionClient::new(net.route.clone()).unwrap()));
    let (route, sent, spoil) = (net.route.clone(), net.tap.sent.clone(), net.tap.spoil.clone());

    tokio::task::spawn_blocking(move || {
        let wallet = OnionClient::new(route.clone()).unwrap();
        // The same answers as of the node itself, for what it shows and for orders its state machine judges.
        let send = signed_send();
        let mut swap = shielded_swap(&net.manifest);
        // Include the full epoch key just as the browser does.
        swap["epochKey"] = json!(net.manifest.genesis_pool.as_ref().unwrap().flow_epoch_key_hex.as_ref().unwrap().to_ascii_lowercase());
        let exit = shielded_exit(&net.manifest);
        println!(
            "proof-settled request bodies: /submit send={} B, /swap={} B, /exit={} B",
            send.to_string().len(),
            swap.to_string().len(),
            exit.to_string().len(),
        );
        let quote = json!({ "sell": true, "amount": "1000000" });
        let rpc_health = json!({ "method": "health" });
        let receipt = solana_squared_node::net::swap::receipt(&net.manifest.vault_address().unwrap(), "/swap", swap.to_string().as_bytes());
        let lookup = json!({"receipt":receipt});
        let asked: [(&str, Option<&Value>); 10] = [
            ("/health", None),
            ("/network", None),
            ("/ticket-keys?seq=0&round=none", None),
            ("/quote", Some(&quote)),
            ("/chains", None),
            ("/submit", Some(&send)),
            ("/swap", Some(&swap)),
            ("/exit", Some(&exit)),
            ("/no-such-thing", None),
            ("/swap/status", Some(&lookup)),
        ];
        let finish = |target: &str, mut answer: (u16, Value)| {
            let start = std::time::Instant::now();
            while target == "/swap" && answer.0 == 202 {
                assert_eq!(answer.1, json!({"pending":{"state":"received","receipt":receipt}}));
                assert!(start.elapsed() < Duration::from_secs(60), "missing swap refusal");
                std::thread::sleep(Duration::from_millis(100));
                answer = http(&direct, "/swap/status", Some(&lookup));
            }
            answer
        };
        for (target, body) in asked {
            let want = finish(target, http(&direct, target, body));
            assert_eq!(finish(target, through(&wallet, target, body).unwrap()), want, "{target}");
            assert_eq!(finish(target, http(&local, target, body)), want, "{target} by the gateway");
            if target == "/network" {
                assert_eq!(want.1["ok"]["relays"]["hops"], 2);
                assert!(want.1["ok"]["relays"]["first"]["key"].as_str().is_some());
                assert!(want.1["ok"]["relays"]["second"]["key"].as_str().is_some());
                assert!(want.1["ok"]["relays"]["door"]["key"].as_str().is_some());
            }
        }
        // What only the gateway says, and only the node behind relays does: there is no Solana here, and the node asked for it.
        let (relays_status, relays_body) = http(&local, "/relays", None);
        assert_eq!(relays_status, 200);
        assert_eq!(relays_body["ok"]["relays"], 2);
        assert_eq!(relays_body["ok"]["healthy"], true);
        assert!(relays_body["ok"]["worker"].as_str().is_some_and(|w| w.len() == 64 && w.bytes().all(|b| b.is_ascii_hexdigit())));
        assert_eq!(http(&direct, "/relays", None).0, 404);
        let balance = json!({ "method": "getBalance", "params": ["11111111111111111111111111111111"] });
        assert_eq!(http(&direct, "/solana", Some(&balance)).0, 404);
        let (status, said) = http(&local, "/solana", Some(&balance));
        assert!(status == 200 && said["error"]["code"] == -32000, "{status} {said}");
        assert_eq!(http(&local, "/solana", Some(&json!({ "method": "getProgramAccounts", "params": ["a"] }))).0, 400);
        assert_eq!(http(&local, "/v1/oblivious/l1-snapshot", None).0, 502, "no vault to show");
        assert_eq!(http(&direct, "/health", None).0, 200);
        assert_eq!(http(&direct, "/rpc", Some(&rpc_health)).0, 200);
        let (quote_status, quote_refused) = http(&direct, "/quote", Some(&quote));
        assert!(
            quote_status == 400
                && quote_refused["error"]
                    .as_str()
                    .unwrap()
                    .starts_with(solana_squared_node::health::LACKS),
            "without L1 or a certified batch, ledger state queries wait: {quote_refused}"
        );
        let (status, refused) = finish("/swap", http(&direct, "/swap", Some(&swap)));
        assert_eq!((status, refused), (400, json!({ "error": "a spend under a root the account does not keep", "receipt": receipt, "state":"rejected" })));
        let (exit_status, exit_refused) = http(&direct, "/exit", Some(&exit));
        assert_eq!((exit_status, exit_refused), (400, json!({ "error": "a spend under a root the account does not keep" })));
        // Peers' messages have a token, and no way in here.
        assert_eq!(through(&wallet, "/peer", Some(&json!({}))).unwrap().0, 404);

        // The egress relay sees one 1 MiB length for lookups, send, swap and exit alike, and none of their words.
        let seen = std::mem::take(&mut *sent.lock().unwrap());
        assert_eq!(seen.len(), 24);
        let (send_wire, swap_wire, exit_wire) = (&seen[10], &seen[12], &seen[14]);
        assert_eq!(
            (send_wire.len(), swap_wire.len(), exit_wire.len()),
            (
                REQUEST_HEADER + (1 << 20) + WORKER_E2E_OVERHEAD,
                REQUEST_HEADER + (1 << 20) + WORKER_E2E_OVERHEAD,
                REQUEST_HEADER + (1 << 20) + WORKER_E2E_OVERHEAD,
            ),
            "send, swap and exit must have the same length on the wire in the 1 MiB bucket"
        );
        let proof = swap["flowAdmit"].as_str().unwrap().as_bytes();
        let exit_proof = exit["spend"].as_str().unwrap().as_bytes();
        for wire in &seen {
            assert_eq!(wire.len(), REQUEST_HEADER + (1 << 20) + WORKER_E2E_OVERHEAD);
            for word in [&b"swap"[..], b"exit", b"transfer_or_exit", b"quote", b"health", b"getBalance", b"flowAdmit", &proof[..16], &exit_proof[..16], &receipt.as_bytes()[..16]] {
                assert!(!wire.windows(word.len()).any(|w| w == word));
            }
        }
        // It cannot change a request, nor have one carried out again: it gets a refusal it cannot read, of the least length.
        spoil.store(true, Ordering::SeqCst);
        assert!(through(&wallet, "/health", None).is_err());
        spoil.store(false, Ordering::SeqCst);
        let network = &seen[2];
        let answer_len = |wire: &[u8]| {
            let mut conn = TcpStream::connect(&route.node_addr).unwrap();
            conn.write_all(wire).unwrap();
            let mut b = Vec::new();
            conn.read_to_end(&mut b).unwrap();
            b.len()
        };
        assert_eq!(answer_len(network), 4 + (512 << 10) + WORKER_E2E_OVERHEAD);

        // Fresh streams from this egress still share the front's limits.
        for (target, body, status) in [
            ("/metrics", None, 404),
            ("/rpc", Some(json!({ "method": "health" })), 404),
            ("/submit", Some(json!({ "kind": "agent_create", "brain": "01" })), 400),
            ("/submit", Some(json!({ "kind": "change_key", "then": { "kind": "agent_move", "what": { "brain": "01" } } })), 400),
            ("/improve", Some(json!({ "kind": "transfer_or_exit" })), 400),
            ("/ggm/ticket?owner=00", None, 400),
            ("/health", Some(json!({})), 404),
        ] {
            assert_eq!(through(&wallet, target, body.as_ref()).unwrap().0, status, "{target}");
        }
        let ask = json!({});
        for _ in 0..solana_squared_node::front::Limits::default().faucet {
            assert_eq!(through(&wallet, "/faucet", Some(&ask)).unwrap().0, 400);
        }
        assert_eq!(http(&local, "/faucet", Some(&ask)).0, 429);
        assert_eq!(http(&local, "/health", None).0, 200);

        // A node with another key does not get the request opened.
        let stranger = WorkerKeypair::from_seed(&[9; 32]);
        let other = OnionClient::new(OnionRoute { node_key_hex: public_hex(&stranger.public), ..route.clone() }).unwrap();
        assert!(through(&other, "/health", None).is_err());
        assert!(OnionClient::new(OnionRoute { node_key_hex: "00".into(), ..route.clone() }).is_err());
    })
    .await
    .unwrap();

    serving.abort();
    net.node.shutdown().await;
}

#[tokio::test]
async fn a_gateway_listens_on_its_own_machine_only() {
    let key = public_hex(&WorkerKeypair::from_seed(&[1; 32]).public);
    let route = OnionRoute {
        ingress_addr: "a:1".into(),
        ingress_key_hex: key.clone(),
        egress_addr: "b:1".into(),
        egress_key_hex: public_hex(&WorkerKeypair::from_seed(&[2; 32]).public),
        node_addr: "c:1".into(),
        node_key_hex: public_hex(&WorkerKeypair::from_seed(&[3; 32]).public),
    };
    let relay = |next: Vec<String>, ingress: &[String]| {
        spawn_relay(WorkerKeypair::from_seed(&[4; 32]), TcpListener::bind("127.0.0.1:0").unwrap(), next, ingress).map(drop)
    };
    assert!(relay(vec![], &[]).is_err() && relay(vec!["b:1".into()], &["00".into()]).is_err());
    let same = OnionRoute { node_key_hex: key, ..route.clone() };
    assert!(OnionClient::new(same).is_err());
    let everywhere = tokio::net::TcpListener::bind("0.0.0.0:0").await.unwrap();
    assert!(run_gateway(everywhere, OnionClient::new(route).unwrap()).await.is_err());
}

/// Use the browser module's parser and verifier on the very same response.
#[macro_use]
#[allow(dead_code, unused_macros)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/json.rs"]
mod json;
#[allow(dead_code)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/light.rs"]
mod light;
mod engine {
    pub use panzk_zkvm::solana_squared::operator;
}

fn browser(anchor: &dsig_solana_wire::bridge_vault::Handoff, s: &Value) -> Result<u64, String> {
    use json::Json as _;
    let rows = |v: &Value| v.as_array().unwrap().iter().map(|r| json!({ "seq": r["seq"], "dataHex": r["data_hex"] })).collect::<Vec<_>>();
    let encoded = json!({
        "settled": s["settled"], "from": s["from"], "vaultHex": s["vault_hex"], "lightHex": s["light_hex"],
        "witnessHex": s["witness_hex"], "records": rows(&s["records"]), "inbox": rows(&s["inbox"]),
    });
    let value = json::Value::parse(encoded.to_string().as_bytes()).ok_or("invalid snapshot JSON")?;
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
    Ok(light::snapshot(&anchor.to_bytes(), &anchor.instance, now, light::Snapshot::read(&value)?)?.settled.0)
}

/// A local JSON-RPC fixture with a fixed finalized bank. Every address asked
/// in one finalized read is recorded, including missing positions.
fn bank(manifest: &solana_squared_node::config::NetworkManifest) -> (String, Arc<Mutex<Vec<Value>>>) {
    use base64::Engine as _;
    use dsig_solana_wire::{bridge_vault as v, keccak::HostKeccak256};
    use std::io::{BufRead as _, BufReader};
    use solana_address::Address;
    let mut vault = vec![0; v::VAULT_V3_LEN];
    vault[..8].copy_from_slice(v::VAULT_SEED);
    vault[v::V3_BATCH_SEQ] = 1;
    vault[v::V3_INBOX_SEQ] = 1;
    let mut input = vec![0; v::INBOX_V3_HEADER_LEN];
    input[..8].copy_from_slice(v::INBOX_V3_SEED);
    input[v::INBOX_V3_PAYLOAD_HASH..v::INBOX_V3_CHAIN].copy_from_slice(&v::inbox_payload_hash_v3(&HostKeccak256, &[]));
    let mut output = vec![0; v::OUTBOX_V3_LEN];
    output[..8].copy_from_slice(v::OUTBOX_V3_SEED);
    output[v::OUTBOX_V3_EXITS_COUNT] = 1;
    let owner = Address::new_from_array(manifest.program_id().unwrap());
    let address = manifest.vault_address().unwrap();
    let record = |seed: &[u8]| Address::find_program_address(&[seed, &address, &0u64.to_le_bytes()], &owner).0.to_string();
    let rows = [(Address::new_from_array(address).to_string(), vault), (record(v::INBOX_V3_SEED), input), (record(v::OUTBOX_V3_SEED), output)];
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let calls = Arc::new(Mutex::new(Vec::new()));
    let seen = calls.clone();
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let mut r = BufReader::new(stream);
            let mut size = 0usize;
            loop {
                let mut line = String::new();
                if r.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" { break }
                if let Some(n) = line.to_ascii_lowercase().strip_prefix("content-length:") { size = n.trim().parse().unwrap() }
            }
            let mut b = vec![0; size];
            if size == 0 || r.read_exact(&mut b).is_err() { continue }
            let req: Value = serde_json::from_slice(&b).unwrap();
            let result = if req["method"] == "getMultipleAccounts" && req["params"][1]["commitment"] == "finalized" {
                seen.lock().unwrap().push(req.clone());
                let values: Vec<_> = req["params"][0].as_array().unwrap().iter().map(|key| {
                    rows.iter().find(|(k, _)| key.as_str() == Some(k.as_str())).map(|(_, data)| {
                        json!({ "owner": owner.to_string(), "lamports": 1, "executable": false, "data": [base64::engine::general_purpose::STANDARD.encode(data), "base64"] })
                    })
                }).collect();
                json!({ "context": { "slot": 101 }, "value": values })
            } else { Value::Null };
            let reply = json!({ "jsonrpc": "2.0", "id": req["id"], "result": result }).to_string();
            let _ = write!(r.get_mut(), "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{reply}", reply.len());
        }
    });
    (url, calls)
}

#[tokio::test(flavor = "multi_thread")]
async fn a_pinned_wallet_checks_the_whole_finalized_window_through_two_seats() {
    use solana_squared_node::config::L1ExecutionKind;
    use solana_squared_node::journey::verify_snapshot;
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        pool: false, custody: true, execution: L1ExecutionKind::in_room("open"), max_seqs: 2, max_rounds: 1, ticket_bits: 1,
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let mut m = made.manifest;
    let (url, calls) = bank(&m);
    m.l1_rpc_url = url;
    let mut members = vec![];
    for (i, file) in made.committee.iter().enumerate() {
        let cfg = RoleConfig { bind_addr: "127.0.0.1:0".into(), ..RoleConfig::load(file).unwrap() };
        let node = spawn_daemon_with_shutdown(cfg, m.clone()).await.unwrap();
        m.members[i].endpoint = format!("http://{}", node.addr);
        members.push(node);
    }
    let cfg = RoleConfig { bind_addr: "127.0.0.1:0".into(), onion_bind_addr: Some("127.0.0.1:0".into()), ..RoleConfig::load(&made.light_client).unwrap() };
    let node = spawn_daemon_with_shutdown(cfg, m.clone()).await.unwrap();
    let tap = tap(node.onion_addr.unwrap());
    let bind = || TcpListener::bind("127.0.0.1:0").unwrap();
    let p = m.relays.as_mut().unwrap();
    let key = |name: &str| load_key(&made.keys_dir.join(name)).unwrap();
    let second = spawn_relay(key("relay-second.key"), bind(), vec![tap.addr.to_string()], std::slice::from_ref(&p.first.key_hex)).unwrap();
    let first = spawn_relay(key("relay-first.key"), bind(), vec![second.local_addr().to_string()], &[]).unwrap();
    p.first.addr = first.local_addr().to_string();
    p.second.addr = second.local_addr().to_string();
    p.door.addr = tap.addr.to_string();
    tokio::task::spawn_blocking(move || {
        let client = OnionClient::for_network(&m).unwrap();
        let (status, mut reply) = through(&client, "/v1/oblivious/l1-snapshot", None).unwrap();
        assert_eq!(status, 200, "{reply}");
        let window = reply["ok"].take();
        let anchor = m.handoff().unwrap();
        assert_eq!(verify_snapshot(&anchor, &window).unwrap(), (1, dsig_solana_wire::bridge_vault::VAULT_V3_LEN, 1));
        assert_eq!(browser(&anchor, &window).unwrap(), 1);
        for field in ["vault_hex", "inbox", "records", "witness_hex"] {
            let mut bad = window.clone();
            let data = if field.ends_with("_hex") { &mut bad[field] } else { &mut bad[field][0]["data_hex"] };
            let mut bytes = hex::decode(data.as_str().unwrap()).unwrap();
            *bytes.last_mut().unwrap() ^= 1;
            *data = json!(hex::encode(bytes));
            assert!(verify_snapshot(&anchor, &bad).is_err(), "{field}");
            assert!(browser(&anchor, &bad).is_err(), "{field}");
        }
        let mut missing = window.clone();
        missing["records"] = json!([]);
        assert!(verify_snapshot(&anchor, &missing).is_err());
        assert!(browser(&anchor, &missing).is_err());
        let mut other = anchor;
        other.instance[0] ^= 1;
        assert!(verify_snapshot(&other, &window).is_err());
        let calls = calls.lock().unwrap();
        let windows: Vec<_> = calls.iter().filter(|r| r["params"][0].as_array().unwrap().len() == 3).collect();
        assert!(windows.len() >= 4);
        assert!(windows.iter().all(|r| r["params"] == windows[0]["params"]));
    }).await.unwrap();
    assert_eq!(tap.sent.lock().unwrap().len(), 1);
    node.shutdown().await;
    for member in members { member.shutdown().await }
}

/// An outside member has no public front. A verified sender may use the peer
/// body allowance even when it shares a host with an unsigned reader.
#[tokio::test(flavor = "multi_thread")]
async fn outside_member_checks_headers_and_streamed_bodies() {
    use solana_squared_node::wire::{PeerId, WireMsg};
    use solana_squared_node::{config::load_ed25519_signing_key, peers};
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let cfg = RoleConfig { bind_addr: "127.0.0.1:0".into(), auth_token: None, outside: true, ..RoleConfig::load(&made.committee[0]).unwrap() };
    let vault = made.manifest.vault_address().unwrap();
    let key = load_ed25519_signing_key(made.keys_dir.join("committee-1.ed25519.key")).unwrap();
    let node = spawn_daemon_with_shutdown(cfg, made.manifest).await.unwrap();
    let at = node.addr;
    tokio::task::spawn_blocking(move || {
        let status = |head: &str| {
            let mut c = TcpStream::connect(at).unwrap();
            c.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
            c.write_all(head.as_bytes()).unwrap();
            let mut b = [0; 12];
            c.read_exact(&mut b).unwrap();
            String::from_utf8_lossy(&b[9..]).into_owned()
        };
        assert_eq!(status("GET /ws HTTP/1.1\r\nHost: x\r\nConnection: Upgrade\r\nUpgrade: websocket\r\nSec-WebSocket-Version: 13\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n"), "404");
        for path in ["/peer", "/health"] {
            assert_eq!(status(&format!("POST {path} HTTP/1.1\r\nHost: x\r\nContent-Length: 1025\r\n\r\n")), "413");
        }
        let head = "POST /peer HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\n";
        assert_eq!(status(&format!("{head}Transfer-Encoding: chunked\r\n\r\n401\r\n{}\r\n0\r\n\r\n", " ".repeat(1025))), "413");
        let from = PeerId::Committee(1);
        let msg = json!({ "from": from, "msg": WireMsg::FetchStatePart { seq: u64::MAX, part: u64::MAX } }).to_string();
        assert_eq!(status(&format!("{head}Content-Length: {}\r\n\r\n{msg}", msg.len())), "200");
        let body = msg + &" ".repeat(1024);
        let auth = peers::sign(&key, &vault, from, PeerId::Committee(0), body.as_bytes());
        assert_eq!(status(&format!("{head}Authorization: {auth}\r\nContent-Length: {}\r\n\r\n{body}", body.len())), "200");
    }).await.unwrap();
    node.shutdown().await;
}
