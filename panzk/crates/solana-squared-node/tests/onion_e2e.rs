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
use dregg_onion::hornet::WorkerKeypair;
use serde_json::{Value, json};
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{RoleConfig, write_secret_0600};
use solana_squared_node::net::{Daemon, spawn_daemon_with_shutdown};
use solana_squared_node::onion::{OnionClient, OnionRequest, OnionRoute, load_key, public_hex, run_gateway, spawn_relay};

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
                let mut wire = vec![0u8; 8 + 1144 + 4];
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
    let node = spawn_daemon_with_shutdown(cfg, made.manifest).await.unwrap();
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
    Net { node, tap, route, _relays: [ingress, egress] }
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

fn shielded_swap() -> Value {
    let record = json!({ "commitment": "11".repeat(32), "leafIndex": "0", "ciphertext": "22".repeat(64), "body": "33".repeat(64) });
    json!({ "venueId": "44".repeat(32), "until": "9", "spend": "77".repeat(100), "flowCiphertext": "55".repeat(64), "flowAdmit": "66".repeat(64), "payout": record })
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
        let swap = shielded_swap();
        let quote = json!({ "sell": true, "amount": "1000000" });
        let rpc_health = json!({ "method": "health" });
        let asked: [(&str, Option<&Value>); 7] = [
            ("/health", None),
            ("/network", None),
            ("/ticket-keys?seq=0&round=none", None),
            ("/quote", Some(&quote)),
            ("/rpc", Some(&rpc_health)),
            ("/swap", Some(&swap)),
            ("/no-such-thing", None),
        ];
        for (target, body) in asked {
            let want = http(&direct, target, body);
            assert_eq!(through(&wallet, target, body).unwrap(), want, "{target}");
            assert_eq!(http(&local, target, body), want, "{target} by the gateway");
        }
        // What only the gateway says, and only the node behind relays does: there is no Solana here, and the node asked for it.
        assert_eq!((http(&local, "/relays", None), http(&direct, "/relays", None).0), ((200, json!({ "ok": { "relays": 2 } })), 404));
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
        let (status, refused) = http(&direct, "/swap", Some(&swap));
        assert!(status == 400 && !refused["error"].as_str().unwrap().starts_with("the request:"), "the state machine judged it: {refused}");
        // Peers' messages have a token, and no way in here.
        assert_eq!(through(&wallet, "/peer", Some(&json!({}))).unwrap().0, 404);

        // The egress relay sees one length for all of these, and none of their words.
        let seen = std::mem::take(&mut *sent.lock().unwrap());
        assert_eq!(seen.len(), 18);
        for wire in &seen {
            assert_eq!(wire.len(), seen[0].len());
            for word in [&b"swap"[..], b"quote", b"health", b"getBalance", &[b'7'; 16]] {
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
        assert_eq!(answer_len(network), 4 + (512 << 10) + 28);

        // Fresh streams from this egress still share the front's limits.
        for (target, body, status) in [
            ("/metrics", None, 404),
            ("/rpc", Some(json!({ "method": "get_desk_state" })), 404),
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
        egress_key_hex: key.clone(),
        node_addr: "c:1".into(),
        node_key_hex: key,
    };
    let relay = |next: Vec<String>, ingress: &[String]| {
        spawn_relay(WorkerKeypair::from_seed(&[4; 32]), TcpListener::bind("127.0.0.1:0").unwrap(), next, ingress).map(drop)
    };
    assert!(relay(vec![], &[]).is_err() && relay(vec!["b:1".into()], &["00".into()]).is_err());
    let everywhere = tokio::net::TcpListener::bind("0.0.0.0:0").await.unwrap();
    assert!(run_gateway(everywhere, OnionClient::new(route).unwrap()).await.is_err());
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
