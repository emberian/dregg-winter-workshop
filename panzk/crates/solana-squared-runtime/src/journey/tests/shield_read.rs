// SPDX-License-Identifier: AGPL-3.0-or-later
//! Synthetic heads for the native shield reader. The committee signs fixture
//! ledgers, not a run of the sequencer. No external node or funding is involved.

use super::*;
use crate::book::NoteLog;
use crate::core::Headed;
use panzk_zkvm::solana_squared::step;

struct Fixture {
    pool: PoolEnv,
    inst: Root,
    keys: Vec<SigningKey>,
    handoff: Handoff,
    payer: Root,
    vk: Root,
    notes_vk: Root,
}

struct View {
    header: Header,
    payer: Value,
    batch: Value,
    history: Told,
    account: Value,
}

impl Fixture {
    fn new(m: &NetworkManifest, payer: &Holder) -> Self {
        let keys: Vec<_> = (1u8..=4).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let members: Vec<_> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let handoff = Handoff {
            members_root: members_root(&HostKeccak256, members.as_flattened()),
            committee_size: 4, fault_bound: 1, quorum: 3, epoch: 0,
            ..m.handoff().unwrap()
        };
        let pool = PoolEnv::of(m).unwrap().unwrap();
        let notes_vk = narrow(&m.genesis_ledger().unwrap().get(&pool.notes).unwrap().as_vk().unwrap().vk).unwrap();
        Self {
            pool, notes_vk, inst: m.step_chain().unwrap().instance(),
            keys, handoff, payer: payer.account, vk: payer.first,
        }
    }

    fn view(&self, seq: u64, leaves: &[[u8; 32]]) -> View {
        let pool = &self.pool;
        let notes = amm::Shielded::restore(pool.shielded, self.inst, pool.notes, 0, leaves, vec![], &[], 0).unwrap();
        let history = Told::of(seq + 1, &notes, &NoteLog::from(leaves.to_vec()), &NoteLog::from(vec![]), std::iter::empty(), [0; 3]).with_flow(&notes);
        let ledger = Ledger::genesis(vec![
            (self.payer, step::account(&self.vk, &COMMITMENT)),
            (pool.notes, step::account(&self.notes_vk, &notes.commitment())),
        ], &[]).unwrap();
        let mut batch = step::Batch::new(self.inst, &ledger);
        if leaves.is_empty() {
            batch.deposit(self.payer, DEFAULT_SHIELD_LAMPORTS + SHIELD_FEE).unwrap();
        }
        let data = batch.proving_tape().published();
        let (zoda, coded) = publish(&data).unwrap();
        let header = Header {
            instance: self.handoff.instance, epoch: 0, seq, prev_state: ledger.commitment(), post_state: batch.ledger().commitment(),
            zoda, inbox: batch.ledger().inbox, inbox_chain: [0; 32], exits_root: [0; 32], exits_total: 0,
            tip: Tip::from_bytes(&[0; TIP_BYTES]), trail: [0; 32],
        };
        let availability = Availability::open(&header, &data, &coded).unwrap();
        let msg = cert_message(&header.digest(&HostKeccak256));
        let cert = Certificate {
            members: self.keys.iter().map(|k| k.verifying_key().to_bytes()).collect(), stakes: vec![],
            signatures: (0..3u32).map(|i| (i, self.keys[i as usize].sign(&msg).to_bytes())).collect(),
        };
        let headed = Headed { walk: &[], header: &header, cert: &cert, availability: &availability };
        let opened = |key| headed.account(&self.handoff, batch.ledger(), None, &key).unwrap();
        View { header, payer: opened(self.payer), batch: headed.batch(&data, false).unwrap(), history, account: opened(pool.notes) }
    }
}

fn client() -> (tempfile::TempDir, Journey, User, Fixture) {
    let dir = tempfile::tempdir().unwrap();
    let made = crate::cli::generate_cluster_configs(&crate::cli::KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 0, tickets: 0,
        ..crate::cli::KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let mut j = Journey::open(&made.network, &made.keys_dir.join("payer.key"), Duration::from_secs(3)).unwrap();
    let from = User { address: [8; 32], keys: Holder::new([9; 32], &j.m.step_chain().unwrap().instance()) };
    from.keys.opened().unwrap();
    let f = Fixture::new(&j.m, &from.keys);
    j.m.handoff_hex = hex::encode(f.handoff.to_bytes());
    (dir, j, from, f)
}

#[test]
fn shield_posts_once_when_the_account_advances_between_reads() {
    use std::io::{BufRead as _, Read as _, Write as _};
    use std::net::{TcpListener, TcpStream};
    use sha2::{Digest as _, Sha256};

    let (dir, mut j, from, f) = client();
    let mut buyer = ShieldedWallet::open(dir.path(), "fixture").unwrap();
    let pool = f.pool.clone();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    j.m.light_client_url = format!("http://{addr}");
    let server = std::thread::spawn(move || {
        let payer = format!("/light/account/{}", hex::encode(address_of(&f.payer)));
        let account = format!("/light/account/{}", hex::encode(f.pool.notes_address));
        let mut view = f.view(0, &[]);
        let mut state = Value::Null;
        let mut later = None;
        let mut posted = None;
        let mut package_reads = 0;
        let mut reads = vec![];
        for stream in listener.incoming() {
            let mut s = stream.unwrap();
            let mut r = std::io::BufReader::new(&s);
            let mut line = String::new();
            if r.read_line(&mut line).unwrap() == 0 { break; }
            let mut parts = line.split_whitespace();
            let (method, path) = (parts.next().unwrap(), parts.next().unwrap());
            let mut len = 0;
            for h in r.by_ref().lines() {
                let h = h.unwrap();
                if h.is_empty() { break; }
                if let Some(n) = h.to_ascii_lowercase().strip_prefix("content-length:") {
                    len = n.trim().parse().unwrap();
                }
            }
            if !reads.is_empty() {
                assert!(method == "GET" && (path == "/light/notes" || path == account), "unexpected {method} {path} during shield verification");
            }
            let next = view.header.seq + 1;
            let reply = match (method, path) {
                ("GET", "/next") => json!({"seq": next, "slot": next}),
                ("GET", "/status") => json!({"batches": next}),
                ("GET", p) if p == payer => view.payer.clone(),
                ("GET", p) if p == format!("/light/batch/{}", view.header.seq) => view.batch.clone(),
                // Older gateways ignore the projection and send the complete batch.
                ("GET", p) if p == format!("/light/batch/{}?package=1", view.header.seq) => {
                    package_reads += 1;
                    view.batch.clone()
                }
                ("POST", "/submit") => {
                    assert!(posted.is_none(), "the shield was submitted again");
                    let mut body = vec![0; len];
                    r.read_exact(&mut body).unwrap();
                    let MempoolAction::Shield { records, .. } = serde_json::from_slice(&body).unwrap() else { panic!("expected a shield") };
                    let rec = &records[0];
                    let cm = decode_hex_exact::<32>("fixture", &rec.commitment_hex).unwrap();
                    posted = Some(cm);
                    view = f.view(1, &[cm]);
                    // Exercise the numbered-batch fallback for the wallet scan.
                    let digest = Sha256::digest(unhex(&view.account["package_hex"]).unwrap());
                    state = json!({
                        "batches": "2", "commitment": hex::encode(view.header.post_state), "light": format!("batch:1:{digest:x}"),
                        "of": {"account": view.account["key_hex"], "recordsWhole": true, "leaves": view.history.leaves,
                            "records": [{"ciphertext": rec.ciphertext_hex, "body": rec.body_hex, "commitment": rec.commitment_hex}]}
                    });
                    later = Some(f.view(2, &[cm, [77; 32]]));
                    json!({"seq": 1})
                }
                ("GET", "/state") => state.clone(),
                ("GET", "/light/notes") => {
                    reads.push("history");
                    let told = view.history.json();
                    if let Some(next) = later.take() { view = next; }
                    told
                }
                ("GET", p) if p == account => {
                    reads.push("account");
                    view.account.clone()
                }
                _ => panic!("unexpected {method} {path}"),
            };
            let body = json!({"ok": reply}).to_string();
            write!(s, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len()).unwrap();
        }
        assert_eq!(package_reads, 1, "one package read for the pinned shield scan");
        (posted, reads)
    });
    let result = j.shield_lamports(&from, &mut buyer, &pool, DEFAULT_SHIELD_LAMPORTS);
    drop(TcpStream::connect(addr).unwrap());
    let (posted, reads) = server.join().unwrap();
    assert_eq!(result, Ok((1, posted.unwrap())));
    assert_eq!(reads, ["history", "account", "history", "account"]);
}

#[test]
fn only_head_skew_retries_and_a_matching_pair_must_prove_this_shield() {
    let (_dir, _, _, f) = client();
    let cm = [33; 32];
    let first = f.view(0, &[cm]);
    let second = f.view(1, &[cm, [44; 32]]);
    let mut scan = json!({"batches": "1", "commitment": hex::encode(first.header.post_state),
        "of": {"account": first.account["key_hex"], "recordsWhole": true}});
    assert_eq!(check_shield_scan(&scan, &f.pool, &first.header, 0, 1), Ok(()));
    assert!(check_shield_scan(&scan, &f.pool, &first.header, 1, 1).is_err());
    assert!(check_shield_scan(&scan, &f.pool, &first.header, 0, 2).is_err());
    scan["batches"] = json!(2);
    assert!(check_shield_scan(&scan, &f.pool, &first.header, 1, 2).is_err());
    assert!(check_shield_scan(&scan, &f.pool, &second.header, 1, 2).is_err());
    let path = format!("/light/account/{}", hex::encode(f.pool.notes_address));
    let read = |head, history: &Told, proof: &Value, pairs| {
        let mut calls = 0;
        let result = check_shield_history(&f.handoff, &f.pool, f.inst, head, (0, cm), |p| {
            calls += 1;
            assert!(calls <= pairs * 2, "unexpected retry at {p}");
            if calls % 2 == 1 {
                assert_eq!(p, "/light/notes");
                Ok(history.json())
            } else {
                assert_eq!(p, path);
                Ok(proof.clone())
            }
        });
        assert_eq!(calls, pairs * 2);
        result
    };
    // Reproduce the old comparison on a planted change. Both responses
    // are valid at their own heads, and header zero is one batch.
    let claimed = key_of(&decode_hex_exact("notes commitment", second.account["commitment_hex"].as_str().unwrap()).unwrap());
    let mismatch = "it is not the history of the account that the ledger has";
    assert_eq!(History::of(&first.history).unwrap().account(&f.pool, f.inst, &claimed).unwrap_err(), mismatch);
    assert_eq!(read(first.header, &first.history, &first.account, 1), Ok(()));
    assert_eq!(read(first.header, &second.history, &second.account, 1), Ok(()));
    let err = read(first.header, &first.history, &second.account, SHIELD_READ_ATTEMPTS).unwrap_err();
    assert!(err.contains("after 3 attempts") && err.contains("history 1") && err.contains("account 2"), "{err}");
    // A newer history with an older account is skew too, even if the commitment did not change.
    let mut different = first.history.clone();
    different.seq = 2;
    assert!(read(first.header, &different, &first.account, SHIELD_READ_ATTEMPTS).is_err());
    assert_eq!(read(first.header, &different, &second.account, 1).unwrap_err(), mismatch);
    different.leaves[0] = "00".into();
    assert!(read(first.header, &different, &second.account, 1).is_err());
    assert!(read(second.header, &first.history, &first.account, 1).unwrap_err().contains("precedes"));
    let absent = f.view(2, &[[55; 32]]);
    assert!(read(first.header, &absent.history, &absent.account, 1).unwrap_err().contains("scanned position"));
    let conflict = f.view(0, &[cm, [55; 32]]);
    assert!(read(first.header, &conflict.history, &conflict.account, 1).unwrap_err().contains("conflicting"));

    // Even on skew, a raw seq, commitment, or key cannot stand in for the proof.
    for (field, bad) in [
        ("seq", json!("0")), ("key_hex", second.payer["key_hex"].clone()),
        ("package_hex", Value::Null), ("commitment_hex", first.account["commitment_hex"].clone()),
        ("opening_hex", json!("ff")), ("account_hex", first.account["account_hex"].clone()),
    ] {
        let mut forged = second.account.clone();
        forged[field] = bad;
        assert!(read(first.header, &first.history, &forged, 1).is_err(), "{field}");
    }
    let mut unsigned = second.account.clone();
    let mut package = unhex(&unsigned["package_hex"]).unwrap();
    // Empty walk, header, committee counts, four keys, stake flag, first signer index.
    package[1 + HEADER_BYTES + 2 + 4 * 32 + 1 + 1] ^= 1;
    unsigned["package_hex"] = json!(hex::encode(package));
    assert!(read(first.header, &second.history, &unsigned, 1).unwrap_err().contains("certificate invalid"));
    let mut wrong = second.payer.clone();
    wrong["key_hex"] = second.account["key_hex"].clone();
    assert!(read(first.header, &second.history, &wrong, 1).unwrap_err().contains("does not open"));
    for field in ["opening_hex", "package_hex"] {
        let mut tampered = second.account.clone();
        let mut bytes = unhex(&tampered[field]).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        tampered[field] = json!(hex::encode(bytes));
        assert!(read(first.header, &second.history, &tampered, 1).is_err(), "{field}");
    }
}


#[test]
fn shield_rejects_an_older_matching_pair_after_a_newer_proof() {
    let (_dir, _, _, f) = client();
    let cm = [33; 32];
    let first = f.view(0, &[cm]);
    let second = f.view(1, &[cm, [44; 32]]);
    let mut replies = [first.history.json(), second.account.clone(), first.history.json(), first.account.clone()].into_iter();
    let stale = check_shield_history(&f.handoff, &f.pool, f.inst, first.header, (0, cm), |_| Ok(replies.next().expect("extra GET")));
    assert_eq!(replies.len(), 0);
    assert_eq!(stale.unwrap_err(), "notes account at batch 0 precedes certified batch 1");
}
