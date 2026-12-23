// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a cluster does to a client that LiteSVM never does: it drops transactions, lets their blockhashes grow old, and is reached with a key.

use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::TcpListener;
use std::sync::atomic::AtomicUsize;

use super::*;

/// A cluster that puts a transaction in a block only when it was sent `lands_at` times: its URL, and how often it was sent one. What it says of one that is in a block is
/// `status`, or that it failed if it moves `BAD` lamports.
fn cluster_of(lands_at: usize, status: &'static str) -> (String, Arc<AtomicUsize>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let sent = Arc::new(AtomicUsize::new(0));
    let count = sent.clone();
    std::thread::spawn(move || {
        let mut held: BTreeMap<String, (usize, bool)> = BTreeMap::new();
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let mut r = BufReader::new(stream.try_clone().unwrap());
            let (mut line, mut len) = (String::new(), 0);
            while r.read_line(&mut line).unwrap() > 2 {
                if let Some(n) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                    len = n.trim().parse().unwrap();
                }
                line.clear();
            }
            let mut body = vec![0; len];
            r.read_exact(&mut body).unwrap();
            let q: Value = serde_json::from_slice(&body).unwrap();
            let result = match q["method"].as_str().unwrap() {
                "sendTransaction" => {
                    count.fetch_add(1, Ordering::SeqCst);
                    let tx = decode_transaction(&BASE64.decode(q["params"][0].as_str().unwrap()).unwrap()).unwrap();
                    let bad = tx.message.instructions()[0].data.ends_with(&BAD.to_le_bytes());
                    held.entry(tx.signatures[0].to_string()).or_insert((0, bad)).0 += 1;
                    json!("sent")
                }
                "getSignatureStatuses" => {
                    let one = |s: &Value| match held.get(s.as_str().unwrap()) {
                        Some((n, true)) if *n >= lands_at => json!({ "err": "Bad", "slot": 5, "confirmationStatus": "confirmed" }),
                        Some((n, false)) if *n >= lands_at => json!({ "err": null, "slot": 5, "confirmationStatus": status }),
                        _ => Value::Null,
                    };
                    json!({ "value": q["params"][0].as_array().unwrap().iter().map(one).collect::<Vec<_>>() })
                }
                "isBlockhashValid" => json!({ "value": false }),
                "getTransaction" => json!({ "meta": { "computeUnitsConsumed": 7 } }),
                m => panic!("{m}"),
            };
            let text = json!({ "jsonrpc": "2.0", "id": 1, "result": result }).to_string();
            write!(stream, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}", text.len()).unwrap();
        }
    });
    (url, sent)
}

fn cluster(lands_at: usize) -> (String, Arc<AtomicUsize>) {
    cluster_of(lands_at, "confirmed")
}

const BAD: u64 = 666;

fn transaction() -> VersionedTransaction {
    of_lamports(1)
}

fn of_lamports(n: u64) -> VersionedTransaction {
    let k = Keypair::new_from_array([7; 32]);
    signed_tx(&[solana_system_interface::instruction::transfer(&k.pubkey(), &SYSTEM, n)], &[&k], 1_000, Hash::new_from_array([9; 32])).unwrap()
}

#[test]
fn a_dropped_transaction_is_sent_again() {
    let (url, sent) = cluster(2);
    assert_eq!(HttpRpc::new(url).submit(&transaction()), Ok(7));
    assert_eq!(sent.load(Ordering::SeqCst), 2);
}

/// Every one is lost once. Those a block has are not sent again, and nobody waits for more than was asked.
#[test]
fn many_go_out_at_once_and_each_is_sent_until_it_is_in_a_block() {
    let all: Vec<_> = (1..=300).map(of_lamports).collect();
    let (url, sent) = cluster_of(2, "processed");
    assert_eq!(HttpRpc::new(url).submit_all(&all, false), Ok(Landed { units: 0, slot: 5 }));
    assert_eq!(sent.load(Ordering::SeqCst), 600);
    // In a block is not confirmed: one that is to be sure is still waited for.
    let (url, _) = cluster_of(1, "processed");
    let (done, waits) = std::sync::mpsc::channel();
    let tx = all[0].clone();
    std::thread::spawn(move || done.send(HttpRpc::new(url).submit_all(&[tx], true)));
    assert_eq!(waits.recv_timeout(Duration::from_secs(3)), Err(std::sync::mpsc::RecvTimeoutError::Timeout));
    // One that failed is a refusal of all.
    let (url, _) = cluster(1);
    let r = HttpRpc::new(url).submit_all(&[of_lamports(1), of_lamports(BAD), of_lamports(2)], false);
    assert!(matches!(&r, Err(Unlanded::Refused(why)) if why.contains("Bad")), "{r:?}");
}

/// It is not refused: a client that took it for that would go on as if the batch could not settle.
#[test]
fn one_whose_blockhash_is_too_old_is_unanswered() {
    let (url, _) = cluster(usize::MAX);
    let begun = Instant::now();
    let r = HttpRpc::new(url).submit(&transaction());
    assert!(matches!(&r, Err(Unlanded::Unanswered(why)) if why.contains("too old")), "{r:?}");
    assert!(begun.elapsed() < CONFIRM_WITHIN / 2);
}

#[test]
fn a_providers_key_is_in_no_error() {
    let key = "0123abcd-secret";
    for url in ["http://127.0.0.1:1", "http://no-such-host.invalid"] {
        let rpc = HttpRpc { key: Ok(Some(key.into())), ..HttpRpc::new(url) };
        let e = rpc.call("getSlot", json!([])).unwrap_err();
        assert!(!e.contains(key) && !e.contains("api-key"), "{e}");
    }
}

#[test]
fn only_the_provider_is_sent_its_key() {
    for url in ["https://api.devnet.solana.com", "https://devnet.helius-rpc.com.example.org", "https://example.org/devnet.helius-rpc.com", "http://127.0.0.1:8899"] {
        assert_eq!(provider_key(url), Ok(None), "{url}");
    }
    assert!(provider_key("http://devnet.helius-rpc.com").unwrap_err().contains("https alone"));
    assert!(is_local("http://127.0.0.1:8899/") && is_local("http://[::1]:1") && !is_local("https://api.devnet.solana.com") && !is_local("http://127.0.0.1@example.org"));
}
