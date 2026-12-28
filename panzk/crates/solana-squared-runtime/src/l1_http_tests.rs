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
    use crate::l1::clean::EpochKeyDescriptor;
    use panzk_zkvm::solana_squared::slot_encrypt::{
        GgmTicketMaster, GgmTicketVerdict, L1WindowEpoch, L1WindowKeys, L1WindowSeatTree, Setup,
        l1_entry_header, l1_window_slab_ticket, open_l1_window_ticket, seal_l1_window_ticket,
    };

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
    let seed = [12u8; 32];
    let setup = Setup::new_single_use(seed, 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 0, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, 2, 0, 1).unwrap()).collect();
    let wkeys = L1WindowKeys {
        seed, epoch: 0, threshold: 3, tickets_log2: 2, slabs_log2: 1, first_slab: 0,
        roots: trees.iter().map(L1WindowSeatTree::root).collect(),
    };
    let w_epoch = L1WindowEpoch::new(wkeys.clone()).unwrap();
    let cols: Vec<_> = (0..4).map(|i| trees[i].column(&setup, &masters[i], 0).unwrap()).collect();
    let ticket = w_epoch.ticket(0, &cols).unwrap();
    let recipient = [0x22; 32];
    let kind = vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE;
    let header = l1_entry_header(&[0; 32], 0, &[1; 32], &recipient, kind, 0);
    let seal = |s: u8| seal_l1_window_ticket(&ticket, &client.vault_address, &header, b"order", &[s; 32]).unwrap().0;
    let (fork, final_payload) = (seal(1), seal(2));
    let account = |data: &[u8]| json!({
        "owner": client.program().to_string(), "lamports": 1, "executable": false,
        "data": [BASE64.encode(data), "base64"]
    });
    let mut vault_data = [0u8; vault::VAULT_V3_LEN];
    vault_data[..8].copy_from_slice(vault::VAULT_SEED);
    vault_data[8..40].copy_from_slice(&client.authority);
    vault_data[40..72].copy_from_slice(&m.namespace().unwrap());
    vault_data[232..264].copy_from_slice(&w_epoch.key_hash());
    vault_data[312..320].copy_from_slice(&1u64.to_le_bytes());
    vault_data[vault::V3_SEAL_WINDOW_LOG2] = 6;
    let bank = account(&vault_data);
    let mut untimed_data = vault_data;
    untimed_data[vault::V3_SEAL_WINDOW_LOG2] = 0;
    let untimed_bank = account(&untimed_data);
    let mut wrong_epoch_data = vault_data;
    wrong_epoch_data[296..304].copy_from_slice(&1u64.to_le_bytes());
    let wrong_epoch_bank = account(&wrong_epoch_data);
    let mut wrong_key_data = vault_data;
    wrong_key_data[232] ^= 1;
    let wrong_key_bank = account(&wrong_key_data);
    let record = |k: u32, payload: Vec<u8>| {
        let hash = vault::inbox_payload_hash_v3(&HostKeccak256, &payload);
        let r = vault::InboxRecordV3 {
            seq: 0, posted_slot: 1, mint: [0; 32], amount: 0, refund_to: [1; 32], l2_recipient: recipient,
            kind: k, decimals: 0, payload_hash: hash, chain: [2; 32],
        };
        account(&[r.header_to_bytes().as_slice(), &payload].concat())
    };
    let provisional = record(kind, fork.clone());
    let other = record(vault::INBOX_KIND_FORCED_PUBLIC_TX, final_payload.clone());
    let rooted = record(kind, final_payload.clone());
    let mut wrong_window = final_payload.clone();
    wrong_window[..8].copy_from_slice(&1u64.to_le_bytes());
    let bad_window_rec = record(kind, wrong_window);
    let pda = client.record(vault::INBOX_V3_SEED, 0).to_string();
    let vault = client.vault().to_string();
    let server = std::thread::spawn(move || {
        let mut seen = vec![];
        for value in [
            json!([provisional]),
            json!([bank, null]),
            json!([bank, other]),
            json!([untimed_bank, rooted]),
            json!([wrong_epoch_bank, rooted]),
            json!([bank, bad_window_rec]),
            json!([wrong_key_bank, rooted]),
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
    assert_eq!(client.inbox_record(0).unwrap().payload, fork);
    assert!(client.finalized_window_record(0).is_err()); // absent from rooted bank
    assert!(client.finalized_window_record(0).is_err()); // wrong kind
    assert!(client.finalized_window_record(0).unwrap_err().contains("window")); // K=0 refused
    assert!(client.finalized_window_record(0).unwrap_err().contains("epoch")); // wrong finalized epoch
    assert!(client.finalized_window_record(0).unwrap_err().contains("window")); // wrong window prefix
    let desc = EpochKeyDescriptor::from_window_keys(client.vault_address, 6, &wkeys).unwrap();
    let (v_wrong, _) = client.finalized_window_record(0).unwrap();
    assert!(desc.verify_against(&client.vault_address, v_wrong.epoch, &v_wrong.epoch_enc_key_hash, v_wrong.seal_window_log2).is_err());
    for _ in 0..2 {
        let (v, r) = client.finalized_window_record(0).unwrap();
        desc.verify_against(&client.vault_address, v.epoch, &v.epoch_enc_key_hash, v.seal_window_log2).unwrap();
        assert_eq!(r.payload, final_payload);
    }
    let (slab_id, ticket_j) = l1_window_slab_ticket(0, 2).unwrap();
    let mut open_ticket = w_epoch.ticket(0, &cols).unwrap();
    for m in &mut masters[..3] {
        open_ticket.admit_release(&m.release_and_puncture(&setup, slab_id, ticket_j).unwrap().into_release()).unwrap();
    }
    match open_l1_window_ticket(&open_ticket, &client.vault_address, &header, &final_payload).unwrap() {
        GgmTicketVerdict::Valid { plaintext, .. } => assert_eq!(plaintext, b"order"),
        GgmTicketVerdict::Void => panic!("expected valid window ticket opening"),
    }
    for (i, q) in server.join().unwrap().into_iter().enumerate() {
        assert_eq!(q["method"], "getMultipleAccounts");
        assert_eq!(q["params"][0], if i == 0 { json!([pda]) } else { json!([vault, pda]) });
        assert_eq!(q["params"][1]["commitment"], if i == 0 { "confirmed" } else { "finalized" });
    }
}

#[test]
fn epoch_hints_replay_across_closed_consumed_inbox() {
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::l1::clean::{ConsumedInboxRecord, EpochKeyDescriptor, FinalizedInboxArchive};
    use panzk_zkvm::solana_squared::slot_encrypt::{
        GgmTicketMaster, GgmTicketVerdict, L1WindowEpoch, L1WindowKeys, L1WindowSeatTree, Setup,
        l1_entry_header, l1_window_slab_ticket, open_l1_window_ticket, seal_l1_window_ticket,
    };

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let rpc = Arc::new(HttpRpc::new(format!("http://{}", listener.local_addr().unwrap())));
    let dir = tempfile::tempdir().unwrap();
    let m = generate_cluster_configs(&KeygenOptions {
        custody: true, max_seqs: 2, max_rounds: 1, ticket_bits: 0, tickets: 0, pool: false,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap().manifest;
    let base_client = VaultClient::new(rpc.clone(), &m, None, None).unwrap();
    let seed = [12u8; 32];
    let setup = Setup::new_single_use(seed, 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 0, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, 2, 0, 1).unwrap()).collect();
    let wkeys = L1WindowKeys {
        seed, epoch: 0, threshold: 3, tickets_log2: 2, slabs_log2: 1, first_slab: 0,
        roots: trees.iter().map(L1WindowSeatTree::root).collect(),
    };
    let w_epoch = L1WindowEpoch::new(wkeys.clone()).unwrap();
    let cols: Vec<_> = (0..4).map(|i| trees[i].column(&setup, &masters[i], 0).unwrap()).collect();
    let ticket = w_epoch.ticket(0, &cols).unwrap();
    let recipient = [0x33; 32];
    let header = l1_entry_header(&[0; 32], 0, &[1; 32], &recipient, vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
    let (payload, _) = seal_l1_window_ticket(&ticket, &base_client.vault_address, &header, b"closed-order", &[7; 32]).unwrap();
    let payload_hash = vault::inbox_payload_hash_v3(&HostKeccak256, &payload);
    let chain0 = vault::inbox_chain_link_v3(
        &HostKeccak256, &[0; 32], 0, 1, &[0; 32], 0, &[1; 32], &recipient,
        vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0, &payload_hash,
    );
    let rec0 = ConsumedInboxRecord {
        seq: 0, posted_slot: 1, mint: [0; 32], amount: 0, refund: [1; 32], recipient,
        kind: vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE, decimals: 0, chain: chain0, payload: payload.clone(),
    };
    // Build a real finalized OP_ENQUEUE transaction for seq 0 so stale-fork eviction can recover from finalized history.
    let payer = Keypair::new_from_array([0x55; 32]);
    let pda0 = base_client.record(vault::INBOX_V3_SEED, 0);
    let enqueue_accounts = vault::enqueue_sol_v3_accounts(
        payer.pubkey().to_bytes(), base_client.vault_address, pda0.to_bytes(), [0; 32],
    ).map(|m| AccountMeta { pubkey: m.pubkey.into(), is_signer: m.is_signer, is_writable: m.is_writable }).to_vec();
    let enqueue_ix = Instruction {
        program_id: base_client.program(),
        accounts: enqueue_accounts,
        data: vault::encode_enqueue_v3(
            &[0; 32], 0, &[1; 32], &recipient, vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0, &rec0.payload,
        ),
    };
    let enqueue_tx = signed_tx(&[enqueue_ix], &[&payer], 200_000, Hash::new_from_array([9; 32])).unwrap();
    let enqueue_tx_b64 = BASE64.encode(encode_transaction(&enqueue_tx).unwrap());
    let enqueue_sig = enqueue_tx.signatures[0].to_string();

    let mut vault_data = [0u8; vault::VAULT_V3_LEN];
    vault_data[..8].copy_from_slice(vault::VAULT_SEED);
    vault_data[8..40].copy_from_slice(&base_client.authority);
    vault_data[40..72].copy_from_slice(&m.namespace().unwrap());
    vault_data[232..264].copy_from_slice(&w_epoch.key_hash());
    vault_data[312..320].copy_from_slice(&1u64.to_le_bytes()); // inbox_seq = 1
    vault_data[320..352].copy_from_slice(&chain0);              // inbox_chain = chain0
    vault_data[352..360].copy_from_slice(&1u64.to_le_bytes()); // consumed_seq = 1 (PDA 0 closed!)
    vault_data[vault::V3_SEAL_WINDOW_LOG2] = 6;
    let bank = json!({
        "owner": base_client.program().to_string(), "lamports": 1, "executable": false,
        "data": [BASE64.encode(vault_data), "base64"]
    });
    let (stop_tx, stop_rx) = std::sync::mpsc::channel::<()>();
    let serve_history = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let serve_history_bg = serve_history.clone();
    let server = std::thread::spawn(move || {
        listener.set_nonblocking(true).unwrap();
        loop {
            if stop_rx.try_recv().is_ok() {
                break;
            }
            let Ok((mut stream, _)) = listener.accept() else {
                std::thread::sleep(Duration::from_millis(5));
                continue;
            };
            stream.set_nonblocking(false).unwrap();
            let q = request(&stream);
            let result = match q["method"].as_str().unwrap() {
                "getMultipleAccounts" => {
                    assert_eq!(q["params"][1]["commitment"], "finalized");
                    let n = q["params"][0].as_array().unwrap().len();
                    if n == 2 {
                        json!({"value":[bank, null]})
                    } else {
                        json!({"value":[null]})
                    }
                }
                "getSignaturesForAddress" => {
                    assert_eq!(q["params"][1]["commitment"], "finalized");
                    if serve_history_bg.load(Ordering::SeqCst) {
                        json!([{"signature": enqueue_sig, "slot": 1, "err": null}])
                    } else {
                        json!([])
                    }
                }
                "getTransaction" => {
                    json!({"slot": 1, "meta": {"err": null}, "transaction": [enqueue_tx_b64, "base64"]})
                }
                other => panic!("unexpected RPC method {other}"),
            };
            let text = json!({"jsonrpc":"2.0", "id":q["id"], "result":result}).to_string();
            write!(stream, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}", text.len()).unwrap();
        }
    });
    let good_arch = Arc::new(FinalizedInboxArchive::default());
    good_arch.record_descriptor(EpochKeyDescriptor::from_window_keys(base_client.vault_address, 6, &wkeys).unwrap()).unwrap();
    good_arch.record_inbox(rec0.clone()).unwrap();
    let cold_good = VaultClient::new(rpc.clone(), &m, None, None).unwrap().with_inbox_archive(good_arch.clone());
    assert_eq!(cold_good.finalized_window_record(0).unwrap().1.payload, payload);
    // Once finalized-verified, an unauthenticated poisoned hint cannot overwrite seq 0.
    let mut poisoned = rec0.clone();
    poisoned.payload[0] ^= 0xff;
    good_arch.record_inbox(poisoned.clone()).unwrap();
    assert_eq!(good_arch.inbox(0).unwrap().payload, rec0.payload);

    // Tampered unverified archive with NO finalized history must be rejected.
    let bad_arch = Arc::new(FinalizedInboxArchive::default());
    bad_arch.record_inbox(poisoned.clone()).unwrap();
    let cold_bad = VaultClient::new(rpc.clone(), &m, None, None).unwrap().with_inbox_archive(bad_arch);
    assert!(cold_bad.finalized_window_record(0).is_err());

    // Stale-fork / poisoned archive WITH finalized L1 history: evicts bad hint and recovers finalized Fork B!
    serve_history.store(true, Ordering::SeqCst);
    let fork_arch = Arc::new(FinalizedInboxArchive::default());
    let mut fork_a = poisoned;
    fork_a.chain = [0; 32];
    fork_arch.record_inbox(fork_a).unwrap();
    let cold_fork = VaultClient::new(rpc, &m, None, None).unwrap().with_inbox_archive(fork_arch.clone());
    let recovered = cold_fork.finalized_window_record(0).unwrap().1.payload;
    assert_eq!(recovered, payload);
    assert!(fork_arch.is_inbox_verified(0));
    assert_eq!(fork_arch.inbox(0).unwrap().payload, rec0.payload);
    let (slab_id, ticket_j) = l1_window_slab_ticket(0, 2).unwrap();
    let mut open_ticket = w_epoch.ticket(0, &cols).unwrap();
    for m in &mut masters[..3] {
        open_ticket.admit_release(&m.release_and_puncture(&setup, slab_id, ticket_j).unwrap().into_release()).unwrap();
    }
    match open_l1_window_ticket(&open_ticket, &base_client.vault_address, &header, &recovered).unwrap() {
        GgmTicketVerdict::Valid { plaintext, .. } => assert_eq!(plaintext, b"closed-order"),
        GgmTicketVerdict::Void => panic!("expected valid recovered window ticket opening"),
    }
    let _ = stop_tx.send(());
    server.join().unwrap();
}

#[test]
fn token2022_transfer_fee_tx_recovery_uses_net_reserve_delta() {
    use crate::l1::clean::enqueue_record_from_tx;
    let program = [0x11; 32];
    let vault_addr = [0x22; 32];
    let payer = Keypair::new_from_array([0x33; 32]);
    let record_pda = Pubkey::new_from_array([0x44; 32]);
    let source = [0x55; 32];
    let mint = [0x66; 32];
    let reserve = [0x77; 32];
    let token_2022 = Pubkey::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb").to_bytes();
    let accounts = vault::enqueue_spl_v3_accounts(
        payer.pubkey().to_bytes(), vault_addr, record_pda.to_bytes(), [0; 32], source, mint, reserve, token_2022,
    ).map(|m| AccountMeta { pubkey: m.pubkey.into(), is_signer: m.is_signer, is_writable: m.is_writable }).to_vec();
    // Gross requested amount is 10_000, Token-2022 withholds 1_000 so reserve receives net 9_000.
    let ix = Instruction {
        program_id: Pubkey::new_from_array(program),
        accounts,
        data: vault::encode_enqueue_v3(&mint, 10_000, &[0x88; 32], &[0x99; 32], vault::INBOX_KIND_DEPOSIT, 6, &[]),
    };
    let tx = signed_tx(&[ix], &[&payer], 200_000, Hash::new_from_array([9; 32])).unwrap();
    let reserve_idx = tx
        .message
        .static_account_keys()
        .iter()
        .position(|k| k.to_bytes() == reserve)
        .expect("reserve key in static keys");
    let mut token_deltas = BTreeMap::new();
    token_deltas.insert(reserve_idx, 9_000);
    let ftx = FinalizedTx { slot: 42, tx, token_deltas };
    let rec = enqueue_record_from_tx(&program, &vault_addr, &record_pda, 0, &ftx).unwrap();
    assert_eq!(rec.amount, 9_000);
    let expected_chain = vault::inbox_chain_link_v3(
        &HostKeccak256, &[0; 32], 0, 42, &mint, 9_000, &[0x88; 32], &[0x99; 32],
        vault::INBOX_KIND_DEPOSIT, 6, &vault::inbox_payload_hash_v3(&HostKeccak256, &[]),
    );
    assert_eq!(rec.computed_chain(&[0; 32]), expected_chain);
}

#[test]
fn window_descriptor_sealing_rejects_unfinalized_fork_key() {
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::l1::clean::EpochKeyDescriptor;
    use panzk_zkvm::solana_squared::slot_encrypt::{
        GgmTicketMaster, L1WindowKeys, L1WindowSeatTree, Setup, l1_window_key_hash,
    };

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let rpc = Arc::new(HttpRpc::new(format!("http://{}", listener.local_addr().unwrap())));
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        custody: true, max_seqs: 2, max_rounds: 1, ticket_bits: 0, tickets: 0, pool: false,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let setup_a = Setup::new_single_use([0xAA; 32], 4).unwrap();
    let setup_b = Setup::new_single_use([0xBB; 32], 4).unwrap();
    let mk_keys = |setup: &Setup, seed: [u8; 32], tag: u8| {
        let masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 0, [tag + i as u8; 32])).collect();
        let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(setup, m, 2, 0, 1).unwrap()).collect();
        let keys = L1WindowKeys {
            seed, epoch: 0, threshold: 3, tickets_log2: 2, slabs_log2: 1, first_slab: 0,
            roots: trees.iter().map(|t| t.root()).collect(),
        };
        let cols: Vec<_> = (0..4).map(|i| trees[i].column(setup, &masters[i], 0).unwrap()).collect();
        (keys, cols)
    };
    let (keys_a, cols_a) = mk_keys(&setup_a, [0xAA; 32], 1);
    let (keys_b, _cols_b) = mk_keys(&setup_b, [0xBB; 32], 9);
    let hash_a = l1_window_key_hash(&keys_a);
    let hash_b = l1_window_key_hash(&keys_b);
    assert_ne!(hash_a, hash_b);
    // Manifest pins Fork B (finalized); unfinalized confirmed head advertises Fork A.
    made.manifest.forced_windows = None;
    made.manifest.custody.as_mut().unwrap().epoch_key_hash = hash_b;
    made.manifest.custody.as_mut().unwrap().seal_window_log2 = 8;
    let m = &made.manifest;
    let payer = Arc::new(Keypair::new_from_array([0x44; 32]));
    let client = VaultClient::new(rpc, m, Some(payer), None).unwrap();
    let p = m.proof_programs().unwrap();
    let mk_vault_bytes = |key_hash: [u8; 32]| {
        let mut v = [0u8; vault::VAULT_V3_LEN];
        v[..8].copy_from_slice(vault::VAULT_SEED);
        v[8..40].copy_from_slice(&client.authority);
        v[40..72].copy_from_slice(&m.namespace().unwrap());
        v[72..104].copy_from_slice(&p.decider);
        v[104..136].copy_from_slice(&m.trampoline_program_id().unwrap().unwrap());
        v[136..168].copy_from_slice(&vault::settle_vk_hash_v3(&HostKeccak256, &p.decider, &p.batch_circuit, &client.vault_address));
        v[168..200].copy_from_slice(&vault::escape_vk_hash_v3(&HostKeccak256, &p.verifier(true), &p.escape_circuit, &client.vault_address));
        v[200..232].copy_from_slice(&m.roster_or_qax_root().unwrap());
        v[232..264].copy_from_slice(&key_hash);
        v[376..384].copy_from_slice(&m.lease_slots.to_le_bytes());
        v[384..392].copy_from_slice(&p.force_window.to_le_bytes());
        v[392..400].copy_from_slice(&m.wind_slots.to_le_bytes());
        v[423] = 8; // seal_window_log2 = 8
        v
    };
    let vault_finalized_b = mk_vault_bytes(hash_b);
    let vault_unfinalized_a = mk_vault_bytes(hash_a);
    let mut clock = [0u8; 40];
    clock[..8].copy_from_slice(&10u64.to_le_bytes());
    let mk_acct = |owner: String, data: &[u8]| json!({
        "owner": owner, "lamports": 1, "executable": false, "data": [BASE64.encode(data), "base64"]
    });
    let prog = client.program().to_string();
    let sys = SYSTEM.to_string();
    let (stop_tx, stop_rx) = std::sync::mpsc::channel::<()>();
    let server = std::thread::spawn(move || {
        listener.set_nonblocking(true).unwrap();
        loop {
            if stop_rx.try_recv().is_ok() {
                break;
            }
            let Ok((mut stream, _)) = listener.accept() else {
                std::thread::sleep(Duration::from_millis(5));
                continue;
            };
            stream.set_nonblocking(false).unwrap();
            let q = request(&stream);
            let is_final = q["params"][1]["commitment"] == "finalized";
            let v_bytes = if is_final { &vault_finalized_b[..] } else { &vault_unfinalized_a[..] };
            let text = json!({
                "jsonrpc": "2.0", "id": q["id"],
                "result": {"value": [mk_acct(prog.clone(), v_bytes), mk_acct(sys.clone(), &clock)]}
            }).to_string();
            write!(stream, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}", text.len()).unwrap();
        }
    });
    // Descriptor A matches unfinalized head A, NOT finalized vault B -> must be rejected!
    let desc_a = EpochKeyDescriptor::from_window_keys(client.vault_address, 8, &keys_a).unwrap();
    assert!(client.seal_window_ticket_with_descriptor(&desc_a, &cols_a, [1; 32], 0, None, b"fork-test", &[5; 32], None).is_err());
    // Even Descriptor B (matches finalized B) must be rejected while unfinalized head disagrees (shows A)!
    let desc_b = EpochKeyDescriptor::from_window_keys(client.vault_address, 8, &keys_b).unwrap();
    assert!(client.seal_window_ticket_with_descriptor(&desc_b, &cols_a, [1; 32], 0, None, b"fork-test", &[5; 32], None).is_err());
    let _ = stop_tx.send(());
    server.join().unwrap();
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
