// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a cluster does to a client that LiteSVM never does: it drops transactions, lets their blockhashes grow old, and is reached with a key.

use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::TcpListener;
use std::sync::atomic::AtomicUsize;

use super::*;

fn request(stream: &std::net::TcpStream) -> Value {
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
    serde_json::from_slice(&body).unwrap()
}

#[test]
fn epoch_hints_only_follow_finalized_inbox_records() {
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use panzk_zkvm::solana_squared::slot_encrypt::{L1EpochPublicKey, seal_l1_epoch_envelope};

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let rpc = Arc::new(HttpRpc::new(format!("http://{}", listener.local_addr().unwrap())));
    let dir = tempfile::tempdir().unwrap();
    let m = generate_cluster_configs(&KeygenOptions {
        // The finalized bank below serves VaultV3. Its custody committee needs a
        // batch for the next keys and another for the handover.
        custody: true, max_seqs: 2, max_rounds: 1, ticket_bits: 0, tickets: 0, pool: false,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap().manifest;
    let client = VaultClient::new(rpc, &m, None, None).unwrap();
    let (key, mut seats) = L1EpochPublicKey::deal(0, 2, &[1, 1], &[12; 32]).unwrap();
    let seal = |seed| seal_l1_epoch_envelope(&key, &client.vault_address, b"order", &[seed; 32]).unwrap();
    let (fork, final_env) = (seal(1), seal(2));
    let account = |data: &[u8]| json!({
        "owner": client.program().to_string(), "lamports": 1, "executable": false,
        "data": [BASE64.encode(data), "base64"]
    });
    let mut vault_data = [0u8; vault::VAULT_V3_LEN];
    vault_data[..8].copy_from_slice(vault::VAULT_SEED);
    vault_data[8..40].copy_from_slice(&client.authority);
    vault_data[40..72].copy_from_slice(&m.namespace().unwrap());
    vault_data[232..264].copy_from_slice(&key.key_hash());
    vault_data[312..320].copy_from_slice(&1u64.to_le_bytes());
    let bank = account(&vault_data);
    vault_data[232] ^= 1;
    let wrong_key = account(&vault_data);
    let record = |kind, payload: Vec<u8>| {
        let hash = vault::inbox_payload_hash_v3(&HostKeccak256, &payload);
        let r = vault::InboxRecordV3 {
            seq: 0, posted_slot: 1, mint: [0; 32], amount: 0, refund_to: [1; 32], l2_recipient: hash,
            kind, decimals: 0, payload_hash: hash, chain: [2; 32],
        };
        account(&[r.header_to_bytes().as_slice(), &payload].concat())
    };
    let kind = vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE;
    let provisional = record(kind, fork.to_bytes());
    let other = record(vault::INBOX_KIND_FORCED_PUBLIC_TX, final_env.to_bytes());
    let rooted = record(kind, final_env.to_bytes());
    let pda = client.record(vault::INBOX_V3_SEED, 0).to_string();
    let vault = client.vault().to_string();
    let server = std::thread::spawn(move || {
        let mut seen = vec![];
        for value in [
            json!([provisional]),
            json!([bank, null]),
            json!([bank, other]),
            json!([wrong_key, rooted]),
            json!([bank, rooted]),
            json!([bank, rooted]),
            json!([bank, rooted]),
        ] {
            let (mut stream, _) = listener.accept().unwrap();
            let q = request(&stream);
            let text = json!({"jsonrpc":"2.0", "id":q["id"], "result":{"value":value}}).to_string();
            write!(stream, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}", text.len()).unwrap();
            seen.push(q);
        }
        seen
    });
    let seat = &mut seats[0];
    let hints = seat.remaining_hints();
    assert_eq!(client.inbox_record(0).unwrap().payload, fork.to_bytes());
    assert!(client.record_finalized_epoch(0, seat).is_err()); // absent from the rooted bank
    assert!(client.record_finalized_epoch(0, seat).is_err()); // same bytes, wrong kind
    assert!(client.record_finalized_epoch(0, seat).is_err()); // wrong finalized key
    assert_eq!(seat.remaining_hints(), hints);
    let (_, mut other_seats) = L1EpochPublicKey::deal(0, 2, &[1, 1], &[13; 32]).unwrap();
    assert!(client.record_finalized_epoch(0, &mut other_seats[0]).is_err());
    assert_eq!(other_seats[0].remaining_hints(), hints);
    for _ in 0..2 {
        assert_eq!(client.record_finalized_epoch(0, seat).unwrap(), final_env);
        assert_eq!(seat.remaining_hints(), hints - 1);
    }
    for (i, q) in server.join().unwrap().into_iter().enumerate() {
        assert_eq!(q["method"], "getMultipleAccounts");
        assert_eq!(q["params"][0], if i == 0 { json!([pda]) } else { json!([vault, pda]) });
        assert_eq!(q["params"][1]["commitment"], if i == 0 { "confirmed" } else { "finalized" });
    }
}

/// A cluster that puts a transaction in a block only when it was sent `lands_at` times: its URL, and how often it was sent one. What it says of one that is in a block is
/// `status`, or that it failed if it moves `BAD` lamports. One of `NEVER` it always drops, and one of `ONCE` the first time.
fn cluster_of(lands_at: usize, status: &'static str) -> (String, Arc<AtomicUsize>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let sent = Arc::new(AtomicUsize::new(0));
    let count = sent.clone();
    std::thread::spawn(move || {
        let mut held: BTreeMap<String, (isize, bool)> = BTreeMap::new();
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let q = request(&stream);
            let result = match q["method"].as_str().unwrap() {
                "sendTransaction" => {
                    count.fetch_add(1, Ordering::SeqCst);
                    let tx = decode_transaction(&BASE64.decode(q["params"][0].as_str().unwrap()).unwrap()).unwrap();
                    let is = |n: u64| tx.message.instructions()[0].data.ends_with(&n.to_le_bytes());
                    let lost = if is(NEVER) { usize::MAX / 2 } else { usize::from(is(ONCE)) };
                    let sent = held.entry(tx.signatures[0].to_string()).or_insert((-(lost as isize), is(BAD)));
                    sent.0 += 1;
                    json!("sent")
                }
                "getSignatureStatuses" => {
                    let one = |s: &Value| match held.get(s.as_str().unwrap()) {
                        Some((n, true)) if *n >= isize::try_from(lands_at).unwrap_or(isize::MAX) => json!({ "err": "Bad", "slot": 5, "confirmationStatus": "confirmed" }),
                        Some((n, false)) if *n >= isize::try_from(lands_at).unwrap_or(isize::MAX) => json!({ "err": null, "slot": 5, "confirmationStatus": status }),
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
const NEVER: u64 = 777;
const ONCE: u64 = 555;

fn transaction() -> VersionedTransaction {
    of_lamports(1)
}

fn of_lamports(n: u64) -> VersionedTransaction {
    let k = Keypair::new_from_array([7; 32]);
    signed_tx(&[solana_system_interface::instruction::transfer(&k.pubkey(), &SYSTEM, n)], &[&k], 1_000, Hash::new_from_array([9; 32])).unwrap()
}

#[test]
fn wide_packets_refused_at_submission_never_wait_for_confirmation() {
    let payer = Keypair::new_from_array([7; 32]);
    let ix = Instruction { program_id: SYSTEM, accounts: vec![], data: vec![1; 3600] };
    let tx = signed_tx(&[ix], &[&payer], 1_000, Hash::new_from_array([9; 32])).unwrap();
    assert!(matches!(&tx.message, VersionedMessage::V1(_)));
    for (code, message) in [(-32602, "transaction too large: max 1232"), (-32015, "Transaction version (1) is not supported"), (413, "")] {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let rpc = HttpRpc::new(format!("http://{}", listener.local_addr().unwrap()));
        let peer = std::thread::spawn(move || {
            for _ in 0..2 {
                let (mut stream, _) = listener.accept().unwrap();
                let q = request(&stream);
                assert_eq!(q["method"], "sendTransaction");
                let body = json!({"jsonrpc": "2.0", "id": q["id"], "error": {"code": code, "message": message}}).to_string();
                let status = if code == 413 { "413 Payload Too Large" } else { "200 OK" };
                write!(stream, "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len()).unwrap();
            }
        });
        assert!(matches!(rpc.submit(&tx), Err(Unlanded::Refused(e)) if slab::packet_refused(&e)));
        let sent = rpc.submit_all(std::slice::from_ref(&tx), Until::Confirmed);
        assert!(matches!(sent, Err(Unlanded::Refused(e)) if slab::packet_refused(&e)));
        peer.join().unwrap();
    }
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
    assert_eq!(HttpRpc::new(url).submit_all(&all, Until::Block { ahead: 0, behind: all.len() }), Ok(Landed { units: 0, slot: 5 }));
    assert_eq!(sent.load(Ordering::SeqCst), 600);
    // In a block is not confirmed: one that is to be sure is still waited for.
    let (url, _) = cluster_of(1, "processed");
    let (done, waits) = std::sync::mpsc::channel();
    let tx = all[0].clone();
    std::thread::spawn(move || done.send(HttpRpc::new(url).submit_all(&[tx], Until::Confirmed)));
    assert_eq!(waits.recv_timeout(Duration::from_secs(3)), Err(std::sync::mpsc::RecvTimeoutError::Timeout));
    // One that failed is a refusal of all.
    let (url, _) = cluster(1);
    let r = HttpRpc::new(url).submit_all(&[of_lamports(1), of_lamports(BAD), of_lamports(2)], Until::Block { ahead: 0, behind: 3 });
    assert!(matches!(&r, Err(Unlanded::Refused(why)) if why.contains("Bad")), "{r:?}");
}

/// Whoever goes on when most have landed does not wait for the rest. One that the others need is waited for, and sent again by itself, before the rest are.
#[test]
fn most_are_enough_when_what_they_need_is_there() {
    let all = [ONCE, 1, 2, 3, NEVER].map(of_lamports);
    let (url, sent) = cluster_of(1, "processed");
    let rpc = HttpRpc::new(&url);
    assert_eq!(rpc.submit_all(&all[1..], Until::Block { ahead: 1, behind: 2 }), Ok(Landed { units: 0, slot: 5 }));
    assert_eq!(sent.load(Ordering::SeqCst), 4);
    let (url, sent) = cluster_of(1, "processed");
    assert_eq!(HttpRpc::new(url).submit_all(&all, Until::Block { ahead: 1, behind: 3 }), Ok(Landed { units: 0, slot: 5 }));
    assert_eq!(sent.load(Ordering::SeqCst), 6, "only the one that was lost and is needed is sent twice");
}

/// A settlement that goes out behind the calls of a check is answered by itself: whatever becomes of those, one that was lost is sent again meanwhile, and nobody waits for it.
#[test]
fn what_goes_out_behind_others_is_answered_by_itself() {
    let before = [NEVER, BAD, 1].map(of_lamports);
    let (url, _) = cluster(1);
    assert_eq!(HttpRpc::new(url).submit_behind(&of_lamports(2), &before), Ok(Landed { units: 0, slot: 5 }));
    let (url, _) = cluster(1);
    let r = HttpRpc::new(url).submit_behind(&of_lamports(BAD), &before[..1]);
    assert!(matches!(&r, Err(Unlanded::Refused(why)) if why.contains("Bad")), "{r:?}");
    // The last needs a second try here, and so does what is before it.
    let (url, sent) = cluster(2);
    assert_eq!(HttpRpc::new(url).submit_behind(&of_lamports(2), &before[2..]), Ok(Landed { units: 0, slot: 5 }));
    assert_eq!(sent.load(Ordering::SeqCst), 3);
}

/// It is not refused: a client that took it for that would go on as if the batch could not settle.
#[test]
fn one_whose_blockhash_is_too_old_has_expired() {
    let (url, _) = cluster(usize::MAX);
    let begun = Instant::now();
    let r = HttpRpc::new(url).submit(&transaction());
    assert!(matches!(&r, Err(Unlanded::Expired(why)) if why.contains("too old")), "{r:?}");
    assert!(begun.elapsed() < CONFIRM_WITHIN / 2);
}

/// Of a cluster on which no blockhash is good any more: what is in no block never will be.
#[test]
fn what_became_of_a_transaction_is_asked_later() {
    let (tx, bad) = (transaction(), of_lamports(BAD));
    let fate = |rpc: &HttpRpc, tx: &VersionedTransaction| rpc.fate(&tx.signatures[0].to_string(), tx.message.recent_blockhash()).unwrap();
    let rpc = HttpRpc::new(cluster(1).0);
    assert_eq!(fate(&rpc, &tx), Fate::Never);
    rpc.submit(&tx).unwrap();
    rpc.submit(&bad).unwrap_err();
    assert_eq!((fate(&rpc, &tx), fate(&rpc, &bad)), (Fate::Landed, Fate::Never));
    // In a block that may still go it is open, whatever its blockhash.
    let rpc = HttpRpc::new(cluster_of(1, "processed").0);
    rpc.submit_all(std::slice::from_ref(&tx), Until::Block { ahead: 0, behind: 1 }).unwrap();
    assert_eq!(fate(&rpc, &tx), Fate::Open);
}

/// A cluster that limits its callers and then fails is given up on, in whatever order its errors come: it is asked no more than five times in all once it fails otherwise, and eight at the most.
#[test]
fn a_call_ends_whatever_order_the_errors_come_in() {
    // How often a server is asked that says 429 the first `limits` times and 503 from then on.
    let asked = |limits: usize| {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let count = Arc::new(AtomicUsize::new(0));
        let seen = count.clone();
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let mut stream = stream.unwrap();
                request(&stream);
                let status = if seen.fetch_add(1, Ordering::SeqCst) < limits { "429 Too Many Requests" } else { "503 Service Unavailable" };
                write!(stream, "HTTP/1.1 {status}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n").unwrap();
            }
        });
        let (done, ended) = std::sync::mpsc::channel();
        std::thread::spawn(move || done.send(HttpRpc::new(url).call("getSlot", json!([]))));
        move || {
            let e = ended.recv_timeout(Duration::from_secs(60)).expect("the call ends").unwrap_err();
            (count.load(Ordering::SeqCst), e)
        }
    };
    let all = [0, 2, 4, 5, 6, 7, usize::MAX].map(asked).map(|end| end());
    assert_eq!(all.each_ref().map(|a| a.0), [5, 5, 5, 6, 7, 8, 8]);
    assert!(all[..6].iter().all(|a| a.1 == "getSlot: HTTP 503") && all[6].1 == "getSlot: HTTP 429", "{all:?}");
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

/// A refusal has the end of the transaction's log, and a number of Solana's own program is not read as one of the vault's.
#[test]
fn a_refusal_says_which_program_it_is_of() {
    let failed = |by: &str| json!({ "code": -32002, "message": "Transaction simulation failed: Error processing Instruction 0: custom program error: 0x1", "data": { "logs": [
        "Program Vau1t invoke [1]", "Program 11111111111111111111111111111111 invoke [2]", "Transfer: insufficient lamports 5, need 890880", format!("Program {by} failed: custom program error: 0x1"),
    ] } });
    let said = |e: &Value| explained(format!("sendTransaction: {}{} (-32002)", e["message"].as_str().unwrap(), who_refused(e)));
    let system = said(&failed("11111111111111111111111111111111"));
    assert!(system.contains("insufficient lamports 5, need 890880") && system.ends_with("(-32002)") && ran_and_failed(&system), "{system}");
    assert!(said(&failed("Vau1t")).ends_with("(a key that is none)"));
    assert_eq!(who_refused(&json!({ "code": -32002, "message": "Blockhash not found" })), "");
}

/// A number that a program fails with is said in words too, and no two kinds of refusal share one.
#[test]
fn a_refusal_says_what_its_number_stands_for() {
    let ran = explained("transaction 5h: {\"InstructionError\":[2,{\"Custom\":301}]}".into());
    assert!(ran.starts_with("transaction 5h: ") && ran.ends_with("(a claim that the batch leaves: Shape)"), "{ran}");
    let tried = explained("sendTransaction: Error processing Instruction 0: custom program error: 0x4 (-32002)".into());
    assert!(tried.ends_with("(not all of it is written)"), "{tried}");
    for other in ["transaction 5h: {\"InstructionError\":[0,\"InvalidAccountData\"]}", "a line that was cut", "{\"Custom\":99999}"] {
        assert_eq!(explained(other.into()), other);
    }
    let all: Vec<String> = (0..1_000).filter_map(meaning).collect();
    let alike = all.iter().filter(|m| *m == "a proof that does not check").count();
    assert_eq!(all.iter().collect::<std::collections::BTreeSet<_>>().len(), all.len() - alike + 1);
    // As many as the programs have, one after another from the first.
    let from = |first: u32| (first..).take_while(|c| meaning(*c).is_some()).count();
    assert_eq!([200, 300, 330, 360].map(from), [9, 15, 5, 12]);
}
