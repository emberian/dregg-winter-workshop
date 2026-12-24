// SPDX-License-Identifier: AGPL-3.0-or-later
//! A browser that has a credential asks a running sequencer for the faucet's payment, twice, and votes. The faucet is the real one, in this process. What stands
//! for the rest is one server: an L1 that takes transactions or refuses them, and the gateway that the faucet asks, which passes `/credentials` on to the sequencer.

use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use dsig_solana_wire::bridge_vault::{VAULT_SEED, VAULT_SPACE};
use panzk_zkvm::solana_squared::credentials::Credential;
use serde_json::{Value, json};
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{RoleConfig, write_secret_0600};
use solana_squared_node::credentials::{CredentialsConfig, PollConfig, claim_subject, vote_subject};
use solana_squared_node::faucet::{self, FaucetOptions};
use solana_squared_node::net::spawn_daemon_with_shutdown;

mod holder;
use holder::{ACTED, act, num, policy};

const HERE: u64 = 20_000_000;

/// L1 and the gateway.
#[derive(Default)]
struct Outside {
    program: [u8; 32],
    sequencer: OnceLock<SocketAddr>,
    /// L1 has every transaction fail.
    refuses: AtomicBool,
    sent: AtomicUsize,
}

impl Outside {
    fn rpc(&self, q: &Value) -> Value {
        let account = || {
            use base64::Engine as _;
            let mut data = vec![0; VAULT_SPACE];
            data[..8].copy_from_slice(VAULT_SEED);
            let data = base64::engine::general_purpose::STANDARD.encode(data);
            json!({ "lamports": 1u64 << 40, "owner": bs58::encode(self.program).into_string(), "executable": false, "data": [data, "base64"] })
        };
        let each = |f: &dyn Fn() -> Value| q["params"][0].as_array().unwrap().iter().map(|_| f()).collect::<Vec<_>>();
        let result = match q["method"].as_str().unwrap() {
            "getMultipleAccounts" => json!({ "value": each(&account) }),
            "getLatestBlockhash" => json!({ "value": { "blockhash": bs58::encode([9; 32]).into_string() } }),
            "sendTransaction" => {
                self.sent.fetch_add(1, Ordering::SeqCst);
                json!("sent")
            }
            "getSignatureStatuses" => {
                let err = if self.refuses.load(Ordering::SeqCst) { json!("Bad") } else { Value::Null };
                json!({ "value": each(&|| json!({ "err": err, "slot": 5, "confirmationStatus": "confirmed" })) })
            }
            "getTransaction" => json!({ "meta": { "computeUnitsConsumed": 7 } }),
            m => return json!({ "jsonrpc": "2.0", "id": 1, "error": { "code": -32601, "message": m } }),
        };
        json!({ "jsonrpc": "2.0", "id": 1, "result": result })
    }

    fn answer(&self, mut conn: TcpStream) -> std::io::Result<()> {
        let mut r = BufReader::new(conn.try_clone()?);
        let (mut line, mut len) = (String::new(), 0);
        r.read_line(&mut line)?;
        let path = line.split(' ').nth(1).unwrap_or("").to_string();
        line.clear();
        while r.read_line(&mut line)? > 2 {
            if let Some(n) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                len = n.trim().parse().unwrap();
            }
            line.clear();
        }
        let mut body = vec![0; len];
        r.read_exact(&mut body)?;
        let (status, v) = match path.as_str() {
            "/" => (200, self.rpc(&serde_json::from_slice(&body).unwrap())),
            // Everybody has an account.
            p if p.starts_with("/light/account/") => (200, json!({ "ok": { "nonce": "0" } })),
            p if p.starts_with("/credentials") => http(&format!("http://{}", self.sequencer.get().unwrap()), p, Some(&body)),
            _ => (404, json!({ "error": "no such thing here" })),
        };
        let text = v.to_string();
        write!(conn, "HTTP/1.1 {status} Said\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}", text.len())
    }
}

fn http(base: &str, path: &str, body: Option<&[u8]>) -> (u16, Value) {
    let r = ureq::request(if body.is_some() { "POST" } else { "GET" }, &format!("{base}{path}")).timeout(Duration::from_secs(120));
    match body.map_or_else(|| r.clone().call(), |b| r.clone().send_bytes(b)) {
        Ok(a) | Err(ureq::Error::Status(_, a)) => (a.status(), serde_json::from_reader(a.into_reader()).unwrap()),
        Err(e) => panic!("{path}: {e}"),
    }
}

fn free_port() -> String {
    TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().to_string()
}

#[tokio::test(flavor = "multi_thread")]
async fn one_credential_is_paid_once_a_day_whatever_address_it_names() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let mut m = made.manifest;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    m.l1_rpc_url = format!("http://{}", listener.local_addr().unwrap());
    m.light_client_url = m.l1_rpc_url.clone();
    let outside = Arc::new(Outside { program: m.program_id().unwrap(), ..Outside::default() });
    let serving = outside.clone();
    std::thread::spawn(move || {
        for conn in listener.incoming() {
            let (conn, o) = (conn.unwrap(), serving.clone());
            std::thread::spawn(move || o.answer(conn));
        }
    });
    let (network, issuer_key_file, payer) = (dir.path().join("network.toml"), dir.path().join("issuer.key"), dir.path().join("faucet.key"));
    m.save(&network).unwrap();
    write_secret_0600(&issuer_key_file, &[3; 32]).unwrap();
    write_secret_0600(&payer, &[4; 32]).unwrap();
    let at = free_port();
    let o = FaucetOptions { network, key_file: payer, ledger: dir.path().join("paid"), bind_addr: at.clone(), here: HERE, above: 1, daily: 9 };
    tokio::spawn(async move { faucet::run(o).await.unwrap() });
    let credentials =
        CredentialsConfig { issuer_key_file, dir: dir.path().join("credentials"), faucet: Some(format!("http://{at}")), gated_pool: true, region: 756, poll: PollConfig::default() };
    let config = dir.path().join("sequencer.toml");
    RoleConfig { bind_addr: "127.0.0.1:0".into(), credentials: Some(credentials), ..RoleConfig::load(&made.sequencer).unwrap() }.save(&config).unwrap();
    let node = spawn_daemon_with_shutdown(RoleConfig::load(&config).unwrap(), m).await.unwrap();
    outside.sequencer.set(node.addr).unwrap();
    let base = format!("http://{}", node.addr);

    let sees = outside.clone();
    tokio::task::spawn_blocking(move || {
        let get = |path: &str| {
            let (status, v) = http(&base, path, None);
            assert_eq!(status, 200, "{path}: {v}");
            v["ok"].clone()
        };
        let post = |path: &str, body: Value| -> Result<Value, String> {
            match http(&base, path, Some(body.to_string().as_bytes())) {
                (200, v) => Ok(v["ok"].clone()),
                (400, v) => Err(v["error"].as_str().unwrap().into()),
                (status, v) => panic!("{path}: {status} {v}"),
            }
        };
        let enroll = |attrs: [u64; 6], blind: [u64; 3]| {
            let blind_hex = hex::encode(blind.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>());
            let slot = num(&post("/credentials/enroll", json!({ "attrs": attrs.map(|a| a.to_string()), "blind": blind_hex })).unwrap()["slot"]);
            move |told: &Value, tree: &Value| -> Credential { holder::credential(told, tree, slot, attrs, blind) }
        };
        let (alice, bob) = (enroll([34, 756, 1, 0, 1, 2], [1, 2, 3]), enroll([40, 756, 1, 0, 1, 3], [4, 5, 6]));
        // The faucet may still be starting.
        let begun = std::time::Instant::now();
        while get("/credentials")["faucet"]["lamports"].is_null() {
            assert!(begun.elapsed() < Duration::from_secs(60), "the faucet does not come up");
            std::thread::sleep(Duration::from_millis(100));
        }
        let (told, tree) = (get("/credentials"), get("/credentials/tree"));
        let (alice, bob, day) = (alice(&told, &tree), bob(&told, &tree), num(&told["faucet"]["window"]));
        assert_eq!((num(&told["faucet"]["lamports"]), &told["faucet"]["acted"]), (HERE, &json!(0)));
        let claim = |c: &Credential, to: [u8; 32], seed: u8| {
            let a = act(&policy(&told, "faucet"), c, b"faucet", day, &claim_subject(b"faucet", day, &to), seed).unwrap();
            json!({ "kind": "faucet", "window": day.to_string(), "to": hex::encode(to), "admission": hex::encode(a.to_bytes().unwrap()) })
        };

        // L1 does not take the payment: nobody was paid, and the credential has not acted.
        let first = claim(&alice, [0xA1; 32], 1);
        sees.refuses.store(true, Ordering::SeqCst);
        assert!(post("/credentials/claim", first.clone()).unwrap_err().contains("did not take the payment"));
        sees.refuses.store(false, Ordering::SeqCst);
        let paid = post("/credentials/claim", first.clone()).unwrap();
        assert_eq!((num(&paid["paid"]["lamports"]), paid["tag"].as_str().unwrap().len()), (HERE, 64));
        assert!(paid["paid"]["signature"].is_string());
        // The same credential for another address, at the sequencer and at the faucet itself, which has a book of its own.
        let sent = sees.sent.load(Ordering::SeqCst);
        let second = claim(&alice, [0xE7; 32], 2);
        assert_eq!(post("/credentials/claim", second.clone()), Err(ACTED.into()));
        assert_eq!(http(&format!("http://{at}"), "/credentials/claim", Some(second.to_string().as_bytes())), (400, json!({ "error": ACTED })));
        // A claim whose address somebody changed on the way.
        let mut bent = claim(&bob, [0xB0; 32], 3);
        bent["to"] = json!(hex::encode([0xE7; 32]));
        assert!(post("/credentials/claim", bent).unwrap_err().contains("does not hold here"));
        assert_eq!(sees.sent.load(Ordering::SeqCst), sent, "nothing more was paid");
        // Somebody else at the same address of the Internet is paid.
        post("/credentials/claim", claim(&bob, [0xB0; 32], 4)).unwrap();
        assert_eq!(get("/credentials")["faucet"]["acted"], 2);

        let vote = |c: &Credential, choice: u64, seed: u8| {
            let a = act(&policy(&told, "poll"), c, b"poll", 1, &vote_subject(1, choice), seed).unwrap();
            post("/credentials/vote", json!({ "poll": "1", "choice": choice, "admission": hex::encode(a.to_bytes().unwrap()) }))
        };
        assert_eq!(vote(&alice, 1, 5).unwrap()["tally"], json!([0, 1]));
        assert_eq!(vote(&alice, 0, 6), Err(ACTED.into()));
        assert_eq!(get("/credentials")["poll"]["tally"], json!([0, 1]));

        // The gated pool of a ledger without a note, whose door every way of submitting a swap goes by.
        let sets = get("/credentials/sets");
        assert_eq!((&sets["clean"], &sets["bad"], &sets["depth"]), (&json!([]), &json!([]), &json!(6)));
        let record = json!({ "commitment": "11", "leafIndex": "0", "ciphertext": "22", "body": "33" });
        let offer = json!({ "sell": true, "amount": "1000", "least": "1", "owner": "44", "saltIn": "55", "saltOut": "66" });
        let swap = |more: Value| {
            let mut b = json!({ "offer": offer, "until": "9", "spend": "77".repeat(300), "payout": record });
            b.as_object_mut().unwrap().extend(more.as_object().unwrap().clone());
            post("/swap", b).unwrap_err()
        };
        // No spend at all is refused before its admission is looked at, by the door and not by the state machine.
        assert_eq!((swap(json!({})), swap(json!({ "admission": "00" }))), ("not a spend".into(), "not a spend".into()));
        assert!(swap(json!({ "another": 1 })).starts_with("the request:"), "a field that nobody knows");
        assert_eq!(http(&base, "/credentials/journal", None).0, 404);
    })
    .await
    .unwrap();
    node.shutdown().await;
}
