// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a cluster does to a client that LiteSVM never does: it drops transactions, lets their blockhashes grow old, and is reached with a key.

use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::TcpListener;
use std::sync::atomic::AtomicUsize;

use super::*;

/// A cluster that puts a transaction in a block only when it was sent `lands_at` times: its URL, and how often it was sent one.
fn cluster(lands_at: usize) -> (String, Arc<AtomicUsize>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let sent = Arc::new(AtomicUsize::new(0));
    let count = sent.clone();
    std::thread::spawn(move || {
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
                    json!("sent")
                }
                "getSignatureStatuses" if count.load(Ordering::SeqCst) >= lands_at => json!({ "value": [{ "err": null, "confirmationStatus": "confirmed" }] }),
                "getSignatureStatuses" => json!({ "value": [null] }),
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

fn transaction() -> VersionedTransaction {
    let k = Keypair::new_from_array([7; 32]);
    signed_tx(&[solana_system_interface::instruction::transfer(&k.pubkey(), &SYSTEM, 1)], &[&k], 1_000, Hash::new_from_array([9; 32])).unwrap()
}

#[test]
fn a_dropped_transaction_is_sent_again() {
    let (url, sent) = cluster(2);
    assert_eq!(HttpRpc::new(url).submit(&transaction()), Ok(7));
    assert_eq!(sent.load(Ordering::SeqCst), 2);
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
