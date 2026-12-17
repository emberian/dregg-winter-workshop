// Transport only. The SDK's pool5_payword102_and_relayer_litesvm
// exercises proof verification and CPI independently.
use super::*;
use dreggference_wire::pool5::{Pool5Params, POOL5_STATE_LEN};
use std::{
    io::{BufRead, BufReader, Read},
    net::TcpListener,
    thread,
};

pub(super) type Reply = (&'static str, Value);
pub(super) fn mock(script: Vec<Reply>) -> (RpcChainClient, thread::JoinHandle<Vec<Value>>) {
    mock_delivery(script, |_| {})
}
fn mock_delivery(
    script: Vec<Reply>,
    mut delivered: impl FnMut(&Value) + Send + 'static,
) -> (RpcChainClient, thread::JoinHandle<Vec<Value>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let client = RpcChainClient::new(format!("http://{}", listener.local_addr().unwrap())).unwrap();
    let server = thread::spawn(move || {
        let mut calls = vec![];
        for (method, result) in script {
            let (mut stream, _) = listener.accept().unwrap();
            let mut r = BufReader::new(&stream);
            let mut len = 0;
            loop {
                let mut line = String::new();
                assert_ne!(r.read_line(&mut line).unwrap(), 0);
                if line == "\r\n" {
                    break;
                }
                if let Some(n) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                    len = n.trim().parse().unwrap()
                }
            }
            let mut bytes = vec![0; len];
            r.read_exact(&mut bytes).unwrap();
            let req: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(req["method"], method);
            let result = if result == "echo" {
                let bytes = BASE64.decode(req["params"][0].as_str().unwrap()).unwrap();
                assert!(bytes.len() <= 4096);
                let tx: solana_transaction::versioned::VersionedTransaction =
                    wincode::deserialize(&bytes).unwrap();
                assert_eq!(tx.verify_with_results(), vec![true]);
                delivered(&req["params"]);
                json!(tx.signatures[0].to_string())
            } else {
                result
            };
            calls.push(req["params"].clone());
            let body = if let Some(error) = result.get("mock_error") {
                json!({"jsonrpc":"2.0","id":1,"error":error})
            } else {
                json!({"jsonrpc":"2.0","id":1,"result":result})
            }
            .to_string();
            write!(stream,"HTTP/1.1 200 OK\r\nContent-Length: {}\r\nContent-Type: application/json\r\nConnection: close\r\n\r\n{}",body.len(),body).unwrap();
        }
        calls
    });
    (client, server)
}
fn genesis() -> Reply {
    ("getGenesisHash", json!(bs58::encode([3; 32]).into_string()))
}
fn status(v: Value) -> Reply {
    ("getSignatureStatuses", json!({"value":[v]}))
}
fn account(owner: [u8; 32], data: &[u8]) -> Value {
    json!({"owner":Address::from(owner).to_string(),"executable":false,"lamports":3,"data":[BASE64.encode(data),"base64"]})
}
fn bank(slot: u64, values: Value) -> Reply {
    (
        "getMultipleAccounts",
        json!({"context":{"slot":slot},"value":values}),
    )
}
fn fixture() -> (Job, Value, Value) {
    let route = Route {
        program: [4; 32],
        pool_id: [2; 32],
        verifier: [5; 32],
        vk: [6; 32],
        recipient: [7; 32],
        recipient_token: None,
        memo_hash: [9; 32],
    };
    let key = sbf_key_digest();
    let mut data = vec![0; POOL5_STATE_LEN];
    let pool = Pool5State::init(
        &mut data,
        &Pool5Params {
            pool_id: route.pool_id,
            cluster_genesis: [3; 32],
            verifier_program: route.verifier,
            spend_vk_digest: [11; 32],
            coreceipt_fill_vk_digest: [12; 32],
            payword_vk_digest: key,
            joinsplit_vk_digest: [13; 32],
            association_vk_digest: [14; 32],
            depth: 12,
            bump: 1,
            min_security_tier: 1,
        },
    )
    .unwrap();
    let args = Args {
        pool_root: pool.current_root(),
        nullifier: [8; 32],
        payee_proceeds_cm: [0; 32],
        payer_refund_cm: [10; 32],
        expiry_slot: 50,
        settle_mode: PAYWORD_SETTLE_MODE_REFUND,
        memo_hash: route.memo_hash,
    };
    let job = Job {
        scope: pool.pool_scope(&route.program),
        route,
        tier: 1,
        args: args.encode_bytes().to_vec(),
        proof: vec![4; 8000],
        ledger: None,
        spend: false,
        prefix: None,
    };
    let mut vk = vec![0; VK_HEADER_BYTES];
    vk[..8].copy_from_slice(VK_MAGIC);
    vk[VK_PHASE] = PHASE_FROZEN;
    vk[VK_DIGEST..VK_PHASE].copy_from_slice(&key);
    (
        job,
        account(route.program, &data),
        account(route.verifier, &vk),
    )
}

#[test]
fn refund_gate_missing_root_and_spent_are_checked_before_signing() {
    let (mut job, pool, _) = fixture();
    let payer = Keypair::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("job");
    SponsorBook::create(&path, payer.pubkey(), 2_000_000).unwrap();
    let (mut rpc, server) = mock(vec![
        genesis(),
        bank(49, json!([null, pool, null])),
        genesis(),
        bank(50, json!([null, pool, pool])),
        genesis(),
        bank(50, json!([null, pool, null])),
    ]);
    assert_eq!(
        job.step(&mut rpc, &payer, &path).unwrap(),
        Progress::WaitingForExpiry(50)
    );
    assert!(job
        .step(&mut rpc, &payer, &path)
        .unwrap_err()
        .to_string()
        .contains("nullifier"));
    job.args[1] ^= 1;
    assert!(job
        .step(&mut rpc, &payer, &path)
        .unwrap_err()
        .to_string()
        .contains("stale opening"));
    assert_eq!(SponsorBook::read(&path).unwrap().committed(), 0);
    server.join().unwrap();
}

#[test]
fn restart_after_ambiguous_upload_replays_exact_bytes_then_advances_once() {
    let (job, pool, vk) = fixture();
    let payer = Keypair::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("job");
    SponsorBook::create(&path, payer.pubkey(), 2_000_000).unwrap();
    let (mut rpc, server) = mock(vec![
        genesis(),
        bank(50, json!([null, pool, null])),
        bank(50, json!([vk])),
        (
            "getLatestBlockhash",
            json!({"value":{"blockhash":Hash::new_from_array([9;32]).to_string(),"lastValidBlockHeight":250}}),
        ),
        ("sendTransaction", json!("lost")),
    ]);
    assert!(job
        .step(&mut rpc, &payer, &path)
        .unwrap_err()
        .to_string()
        .contains("unexpected submission"));
    let first = server.join().unwrap();
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!((book.committed(), book.unresolved()), (5_000, 1));
    assert_eq!(first[2][1]["dataSlice"]["length"], VK_HEADER_BYTES);
    let job: Job = serde_json::from_slice(&serde_json::to_vec(&job).unwrap()).unwrap();
    let (mut rpc, server) = mock(vec![
        genesis(),
        genesis(),
        status(Value::Null),
        ("isBlockhashValid", json!({"value":true})),
        ("sendTransaction", json!("echo")),
        genesis(),
        status(json!({"slot":51,"confirmationStatus":"confirmed","err":null})),
    ]);
    assert!(job.step(&mut rpc, &Keypair::new(), &path).is_err());
    let Progress::Pending(sig) = job.step(&mut rpc, &payer, &path).unwrap() else {
        panic!()
    };
    assert_eq!(
        job.step(&mut rpc, &payer, &path).unwrap(),
        Progress::Advanced(1)
    );
    let second = server.join().unwrap();
    assert_eq!(first[4], second[4]);
    assert_eq!(second[2][0][0], sig);
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!((book.committed(), book.unresolved()), (5_000, 0));
    let state = book.states().next().unwrap();
    assert_eq!(state.uploaded, 1);
    assert!(state.pending.is_none());
    assert!(state.settled.is_none());
}

fn packet(kind: Kind, serial: u64) -> Packet {
    Packet {
        kind,
        serial,
        signature: format!("sig-{serial}"),
        bytes: String::new(),
        hash: String::new(),
        last_valid: 123,
    }
}

fn marker(job: &Job, spent_slot: u64) -> Value {
    use dreggference_sdk::coreceipt_flash::pool5_nullifier_pda;
    use dreggference_wire::anon_pool::PoolNullifierRecord;
    let (args, _) = job.statement().unwrap();
    let pool_id = job.route.pool_id;
    let (_, bump) = pool5_nullifier_pda(&job.route.program.into(), &pool_id, &args.nullifier);
    let mut data = [0; PoolNullifierRecord::LEN];
    PoolNullifierRecord {
        pool_id,
        nullifier: args.nullifier,
        chan_nym: [0; 32],
        channel_pda: [0; 32],
        spent_slot,
        bump,
    }
    .pack(&mut data)
    .unwrap();
    account(job.route.program, &data)
}

#[test]
fn only_confirmed_successful_consumer_records_payment() {
    let (job, _, _) = fixture();
    let payer = Keypair::new().pubkey();
    for (kind, err) in [
        (Kind::Consume, false),
        (Kind::Consume, true),
        (Kind::Close, false),
        (Kind::Crank, false),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("book");
        SponsorBook::create(&path, payer, 10_000).unwrap();
        let mut j = Journal::open(&path, payer, &job, "a".into(), false).unwrap();
        j.prepare(packet(kind, 0)).unwrap();
        let mut script = vec![
            status(json!({"confirmationStatus":"processed","slot":2,"err":null})),
            status(
                json!({"confirmationStatus":"confirmed","slot":3,"err":err.then_some("failed")}),
            ),
        ];
        if kind == Kind::Consume && !err {
            script.push(bank(3, json!([marker(&job, 3)])));
        }
        let (rpc, server) = mock(script);
        assert!(matches!(
            reconcile(&rpc, &job, &mut j, false, true),
            Ok(Progress::Pending(_))
        ));
        assert_eq!(reconcile(&rpc, &job, &mut j, false, true).is_err(), err);
        server.join().unwrap();
        let book = SponsorBook::read(&path).unwrap();
        assert_eq!((book.committed(), book.unresolved()), (5_000, 0));
        let saved = book.states().next().unwrap();
        assert_eq!(saved.settled.is_some(), kind == Kind::Consume && !err);
        assert_eq!(saved.closed, kind == Kind::Close);
    }
}

#[test]
fn cancellation_never_resends_an_unresolved_spend() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("book");
    let (job, _, _) = fixture();
    let payer = Keypair::new().pubkey();
    SponsorBook::create(&path, payer, 10_000).unwrap();
    let mut j = Journal::open(&path, payer, &job, "a".into(), false).unwrap();
    j.prepare(packet(Kind::Consume, 0)).unwrap();
    let (rpc, server) = mock(vec![
        status(Value::Null),
        ("isBlockhashValid", json!({"value":true})),
        status(Value::Null),
        ("isBlockhashValid", json!({"value":false})),
        ("getBlockHeight", json!(124)),
    ]);
    assert!(matches!(
        reconcile(&rpc, &job, &mut j, true, true),
        Ok(Progress::Pending(_))
    ));
    assert!(reconcile(&rpc, &job, &mut j, true, true).is_err());
    drop(j);
    let book = SponsorBook::read(&path).unwrap();
    let s = book.states().next().unwrap();
    assert!(s.pending.is_none() && s.settled.is_none() && !s.closed);
    assert_eq!((book.committed(), book.unresolved()), (5_000, 1));
    server.join().unwrap();
}

#[test]
#[ignore = "two full D12 proofs"]
fn d12_jobs_reopen_with_one_shared_nullifier_and_different_effects() {
    use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf, SparsePool5Tree};
    use dsig_solana_wire::prover::{verify_solana_slab_host, ProvedSlab};
    let (base, _, _) = fixture();
    let owner = |sk| pool5_owner_root(&pool5_pk_prf(&[sk; 32]), &[22; 32]);
    let mut payer =
        ShieldedPayWordPayer::new([11; 32], base.scope, 14, 10, 500, owner(20), owner(21)).unwrap();
    let terms = *payer.terms();
    let mut worker = ShieldedPayWordVerifier::new(terms, base.scope, 16).unwrap();
    for i in 1..=3 {
        worker
            .verify_wire_tick(&payer.issue_tick(i).unwrap().to_wire_bytes())
            .unwrap();
    }
    let mut tree = SparsePool5Tree::new(12).unwrap();
    let (index, pool_root) = tree
        .insert(
            terms
                .channel_note([18; 32], 140, &[19; 32], [31; 24])
                .commitment(),
        )
        .unwrap();
    let mut nf = None;
    let mut obligation = None;
    for k in [3, 0] {
        let witness = Pool5PayWordSettleWitness {
            depth: 12,
            max_steps: 16,
            pool_root,
            pool_scope: base.scope,
            asset_id: [18; 32],
            deposit_amt: 140,
            salt_in: [31; 24],
            leaf_idx: index.into(),
            chan_secret: [19; 32],
            terms,
            path: tree.opening(index).unwrap().0,
            k,
            tick_preimage: if k == 0 {
                terms.pay_root
            } else {
                worker.current_voucher().preimage
            },
            payee_salt: [33; 24],
            auth_sk: [if k == 0 { 21 } else { 20 }; 32],
            auth_guardian_policy_root: [22; 32],
            binding: [0; 32],
        };
        let job = Job::prove(base.route, &witness, SolanaSecurityTier::Everyday80).unwrap();
        let job: Job = serde_json::from_slice(&serde_json::to_vec(&job).unwrap()).unwrap();
        job.verify().unwrap();
        let id = job.obligation().unwrap();
        assert_eq!(obligation.get_or_insert(id.clone()), &id);
        let a = Args::decode(&job.args[1..]).unwrap();
        assert_eq!(a.payee_proceeds_cm == [0; 32], k == 0);
        assert_ne!(a.payer_refund_cm, [0; 32]);
        assert_eq!(*nf.get_or_insert(a.nullifier), a.nullifier);
        let (vk, digest) = pool5_payword_d12_vk();
        let root = |r: Route| {
            a.to_public(
                job.scope,
                r.binding(&job.scope, a.expiry_slot, a.settle_mode),
            )
            .statements_root()
        };
        let mut proof = ProvedSlab {
            proof_bytes: job.proof,
            statements_root: root(job.route),
            vk_digest: sbf_key_digest(),
            batch_count: 1,
            security_tier: job.tier,
        };
        eprintln!("D12 k={k} proof={} bytes", proof.proof_bytes.len());
        verify_solana_slab_host(vk, &proof).unwrap();
        assert_ne!(proof.vk_digest, *digest);
        proof.vk_digest = *digest;
        assert!(verify_solana_slab_host(vk, &proof).is_err());
        proof.vk_digest = sbf_key_digest();
        let mut changed = job.route;
        changed.recipient[0] ^= 1;
        proof.statements_root = root(changed);
        assert!(verify_solana_slab_host(vk, &proof).is_err());
    }
}

#[test]
fn resume_uses_the_stage_byte_cursor_after_lost_history() {
    let (job, _, _) = fixture();
    let r = job.route;
    let plan = zk_stage_packets_v1(
        &r.verifier.into(),
        &Address::new_unique(),
        &r.vk.into(),
        &[7; 32],
        &job.statement().unwrap().1,
        1,
        &job.proof,
        0,
        1,
    )
    .unwrap();
    let mut d = vec![0; STAGE_STATE_OFF];
    let mut offset = 0u32;
    for packet in &plan {
        d[STAGE_WRITTEN..STAGE_WRITTEN + 4].copy_from_slice(&offset.to_le_bytes());
        let data = if offset == 0 {
            None
        } else {
            Some(d.as_slice())
        };
        assert_eq!(&next_upload(&plan, data).unwrap(), packet);
        for ix in packet {
            if ix.data[0] == OP_WRITE_STAGE {
                offset += (ix.data.len() - 5) as u32;
            }
        }
    }
    assert_eq!(offset as usize, job.proof.len());
    d[STAGE_WRITTEN..STAGE_WRITTEN + 4].copy_from_slice(&1u32.to_le_bytes());
    assert!(next_upload(&plan, Some(&d)).is_err());
}

#[test]
fn verified_header_drives_opcode_102_and_rechecks_confirmation_after_restart() {
    exercise_verified_header(false);
    exercise_verified_header(true);
}

fn verified_stage(job: &Job, payer: &Keypair) -> Vec<u8> {
    let mut stage = vec![0; STAGE_STATE_OFF];
    stage[..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_WRITER..STAGE_VK_KEY].copy_from_slice(payer.pubkey().as_ref());
    stage[STAGE_VK_KEY..STAGE_VK_DIGEST].copy_from_slice(&job.route.vk);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&sbf_key_digest());
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&job.statement().unwrap().1);
    stage[STAGE_TIER] = job.tier;
    stage[STAGE_PHASE] = PHASE_VERIFIED;
    stage
}

fn exercise_verified_header(delayed: bool) {
    let (mut job, mut pool, _) = fixture();
    let payer = Keypair::new();
    if delayed {
        use dreggference_wire::pool5::{SparsePool5Tree, POOL5_RECENT_ROOTS_CAP};
        let mut data = BASE64.decode(pool["data"][0].as_str().unwrap()).unwrap();
        let mut ledger = Pool5State::load(&mut data).unwrap();
        let mut mirror = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        for i in 1..=POOL5_RECENT_ROOTS_CAP + 1 {
            let leaf = [i as u8; 32];
            ledger.insert_leaf(leaf).unwrap();
            mirror.insert(leaf).unwrap();
            if i == 1 {
                job.args[1..33].copy_from_slice(&mirror.root());
            }
        }
        let root = job.spend_root().unwrap();
        assert!(!ledger.is_known_root(&root));
        let salt = Session::salt(&job, payer.pubkey()).unwrap();
        let serialized = serde_json::to_vec(&job).unwrap();
        job.attach_prefix(mirror.prefix_proof(1, &root).unwrap());
        assert_eq!(salt, Session::salt(&job, payer.pubkey()).unwrap());
        assert_eq!(serialized, serde_json::to_vec(&job).unwrap());
        pool = account(job.route.program, &data);
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("job");
    SponsorBook::create(&path, payer.pubkey(), 2_000_000).unwrap();
    let stage = verified_stage(&job, &payer);
    let confirmed = status(json!({"slot":55,"confirmationStatus":"confirmed","err":null}));
    let (mut rpc, server) = mock(vec![
        genesis(),
        bank(51, json!([account(job.route.verifier, &stage), pool, null])),
        (
            "getLatestBlockhash",
            json!({"value":{"blockhash":Hash::new_from_array([33;32]).to_string(),"lastValidBlockHeight":250}}),
        ),
        ("sendTransaction", json!("echo")),
        genesis(),
        confirmed.clone(),
        bank(55, json!([marker(&job, 54)])),
        genesis(),
        confirmed.clone(),
        bank(55, json!([marker(&job, 55)])),
        genesis(),
        confirmed,
        bank(56, json!([marker(&job, 55)])),
        genesis(),
        status(Value::Null),
    ]);
    let Progress::Pending(signature) = job.step(&mut rpc, &payer, &path).unwrap() else {
        panic!()
    };
    assert!(job
        .step(&mut rpc, &payer, &path)
        .unwrap_err()
        .to_string()
        .contains("spend marker"));
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!((book.committed(), book.unresolved()), (5_000, 1));
    for _ in 0..2 {
        assert_eq!(
            job.step(&mut rpc, &payer, &path).unwrap(),
            Progress::Confirmed {
                signature: signature.clone(),
                slot: 55
            }
        );
    }
    assert!(job
        .step(&mut rpc, &payer, &path)
        .unwrap_err()
        .to_string()
        .contains("no longer confirmed"));
    let calls = server.join().unwrap();
    let bytes = BASE64.decode(calls[3][0].as_str().unwrap()).unwrap();
    let tx: solana_transaction::versioned::VersionedTransaction =
        wincode::deserialize(&bytes).unwrap();
    let ix = &tx.message.instructions()[0];
    assert_eq!(ix.data[0], 102);
    assert_eq!(&ix.data[..job.args.len()], job.args.as_slice());
    assert_eq!(
        &ix.data[job.args.len()..],
        job.prefix.as_deref().map_or(&[][..], |p| p.as_slice())
    );
    assert_eq!(
        tx.message.static_account_keys()[ix.program_id_index as usize],
        job.route.program.into()
    );
}

#[path = "session_tests.rs"]
mod transport;

#[test]
fn restaging_keeps_one_obligation_and_cannot_spend_another_jobs_cleanup_reserve() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("book");
    let (mut a, _, _) = fixture();
    let (mut b, _, _) = fixture();
    let (mut args, _) = b.statement().unwrap();
    args.nullifier[0] ^= 1;
    b.args = args.encode_bytes().to_vec();
    let payer = Keypair::new().pubkey();
    let key = a.obligation().unwrap();
    assert_ne!(key, b.obligation().unwrap());
    SponsorBook::create(&path, payer, 20_000).unwrap();
    let mut j = Journal::open(&path, payer, &a, "proof1".into(), false).unwrap();
    // The original controller holds the exclusive file lock.
    assert!(Journal::open(&path, payer, &b, "other".into(), false).is_err());
    j.prepare(packet(Kind::Upload, 0)).unwrap();
    drop(j);
    a.proof[0] ^= 1;
    assert_eq!(a.obligation().unwrap(), key);
    assert!(Journal::open(&path, payer, &a, "proof2".into(), false).is_err());
    // A close request for the wrong proof cannot strand the real pending ticket.
    assert!(Journal::open(&path, payer, &a, "proof2".into(), true).is_err());
    let mut j = Journal::open(&path, payer, &b, "other".into(), false).unwrap();
    let mut duplicate = packet(Kind::Upload, 1);
    duplicate.signature = "sig-0".into();
    assert!(j.prepare(duplicate).is_err());
    j.prepare(packet(Kind::Upload, 1)).unwrap();
    drop(j);
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!((book.obligations(), book.unresolved()), (2, 2));
    assert_eq!((book.committed(), book.cleanup_reserve()), (10_000, 10_000));
    let mut j = Journal::open(&path, payer, &a, "proof1".into(), true).unwrap();
    let (rpc, server) = mock(vec![
        status(json!({"confirmationStatus":"confirmed","slot":3,"err":null})),
        status(json!({"confirmationStatus":"confirmed","slot":4,"err":null})),
    ]);
    assert_eq!(
        reconcile(&rpc, &a, &mut j, true, true).unwrap(),
        Progress::Advanced(1)
    );
    assert!(j.prepare(packet(Kind::Crank, 2)).is_err());
    j.prepare(packet(Kind::Close, 2)).unwrap();
    assert_eq!(
        reconcile(&rpc, &a, &mut j, true, true).unwrap(),
        Progress::Closed
    );
    server.join().unwrap();
    drop(j);
    let j = Journal::open(&path, payer, &a, "proof2".into(), false).unwrap();
    assert!(j.ticket(Kind::Upload).is_err());
    drop(j);
    assert!(SponsorBook::raise_limit(&path, Keypair::new().pubkey(), 30_000).is_err());
    SponsorBook::raise_limit(&path, payer, 30_000).unwrap();
    let mut j = Journal::open(&path, payer, &a, "proof2".into(), false).unwrap();
    j.prepare(packet(Kind::Upload, 3)).unwrap();
    drop(j);
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!((book.obligations(), book.unresolved()), (2, 2));
    assert_eq!(book.states().count(), 3);
    assert_eq!((book.committed(), book.cleanup_reserve()), (20_000, 10_000));
}

#[test]
fn expired_receipt_recovers_late_without_disclosing_the_payer_key_or_signing_again() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("book");
    let (mut job, pool, _) = fixture();
    let payer = Keypair::new();
    let id = bs58::encode(Session::salt(&job, payer.pubkey()).unwrap()).into_string();
    SponsorBook::create(&path, payer.pubkey(), 10_000).unwrap();
    let mut j = Journal::open(&path, payer.pubkey(), &job, id, false).unwrap();
    j.prepare(packet(Kind::Consume, 0)).unwrap();
    drop(j);
    let confirmed = status(json!({"slot":55,"confirmationStatus":"finalized","err":null}));
    let (mut rpc, server) = mock(vec![
        genesis(),
        status(Value::Null),
        ("isBlockhashValid", json!({"value":false})),
        ("getBlockHeight", json!(124)),
        genesis(),
        status(Value::Null),
        genesis(),
        confirmed.clone(),
        bank(56, json!([marker(&job, 55)])),
        genesis(),
        bank(57, json!([null, pool, marker(&job, 55)])),
        confirmed,
        bank(58, json!([marker(&job, 55)])),
    ]);
    assert!(job
        .step(&mut rpc, &payer, &path)
        .unwrap_err()
        .to_string()
        .contains("expired"));
    let before = std::fs::read(&path).unwrap();
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!(
        (book.committed(), book.cleanup_reserve(), book.unresolved()),
        (5_000, 5_000, 1)
    );
    job.proof[0] ^= 1;
    assert!(job.observe(&mut rpc, &path).is_err());
    job.proof[0] ^= 1;
    assert_eq!(job.observe(&mut rpc, &path).unwrap(), None);
    let expected = Progress::Confirmed {
        signature: "sig-0".into(),
        slot: 55,
    };
    assert_eq!(
        job.observe(&mut rpc, &path).unwrap().as_ref(),
        Some(&expected)
    );
    assert_eq!(before, std::fs::read(&path).unwrap());
    assert_eq!(job.step(&mut rpc, &payer, &path).unwrap(), expected);
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!(
        (book.committed(), book.cleanup_reserve(), book.unresolved()),
        (5_000, 0, 0)
    );
    server.join().unwrap();
}

#[test]
fn restart_keeps_ambiguous_signatures_charged_across_jobs() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("budget");
    let (a, _, _) = fixture();
    let (mut b, _, _) = fixture();
    let (mut args, _) = b.statement().unwrap();
    args.nullifier[1] ^= 1;
    b.args = args.encode_bytes().to_vec();
    let payer = Keypair::new().pubkey();
    SponsorBook::create(&file, payer, 10_000).unwrap();
    let open = |job: &Job| Journal::open(&file, payer, job, "proof".into(), false).unwrap();
    open(&a).prepare(packet(Kind::Upload, 0)).unwrap();
    // Before dispatch and after an ambiguous dispatch the same signed
    // bytes are the only permissible retry. Another job gets no credit.
    for _ in 0..2 {
        let j = open(&a);
        assert_eq!(j.state().pending.as_ref().unwrap().serial, 0);
        assert!(j.ticket(Kind::Upload).is_err());
        drop(j);
        assert!(open(&b).ticket(Kind::Upload).is_err());
    }
    let mut j = open(&a);
    j.record(true).unwrap();
    j.save().unwrap();
    drop(j);
    assert!(open(&a).record(false).is_err());
    assert!(open(&b).ticket(Kind::Upload).is_err());
    let book = SponsorBook::read(&file).unwrap();
    assert_eq!(
        (book.committed(), book.cleanup_reserve(), book.unresolved()),
        (5000, 5000, 1)
    );
}

#[path = "disruption.rs"]
pub(super) mod disruption;

#[test]
fn delivery_templates_and_exact_memo_pins_have_distinct_roles() {
    let (job, _, _) = fixture();
    let digest = job.memo_hash();
    let template = Route {
        memo_hash: [0; 32],
        ..job.route
    };
    assert!(template.bind_delivery(digest).unwrap() == job.route);
    assert!(job.route.bind_delivery(digest).unwrap() == job.route);
    let mut changed = digest;
    changed[0] ^= 1;
    assert!(job.route.bind_delivery(changed).is_err());
}

#[test]
fn cancellation_waits_for_late_payment_status_when_marker_already_exists() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("book");
    let (job, pool, _) = fixture();
    let payer = Keypair::new();
    let id = bs58::encode(Session::salt(&job, payer.pubkey()).unwrap()).into_string();
    SponsorBook::create(&path, payer.pubkey(), 10_000).unwrap();
    Journal::open(&path, payer.pubkey(), &job, id, false)
        .unwrap()
        .prepare(packet(Kind::Consume, 0))
        .unwrap();
    let (mut rpc, server) = mock(vec![
        genesis(),
        status(Value::Null),
        ("isBlockhashValid", json!({"value":false})),
        ("getBlockHeight", json!(124)),
        genesis(),
        bank(57, json!([null, pool, marker(&job, 55)])),
        status(Value::Null),
        genesis(),
        bank(56, json!([null, pool, null])),
        genesis(),
        bank(58, json!([null, pool, marker(&job, 55)])),
        status(json!({"slot":55,"confirmationStatus":"confirmed","err":null})),
        bank(58, json!([marker(&job, 55)])),
    ]);
    for expected in ["expired", "payment outcome unknown", "stale bank"] {
        let error = job.close(&mut rpc, &payer, &path).unwrap_err();
        assert!(error.to_string().contains(expected), "{error}");
        let book = SponsorBook::read(&path).unwrap();
        assert_eq!(
            (book.committed(), book.cleanup_reserve(), book.unresolved()),
            (5_000, 5_000, 1)
        );
        assert!(!book.states().next().unwrap().closed);
    }
    assert_eq!(
        job.close(&mut rpc, &payer, &path).unwrap(),
        Progress::Confirmed {
            signature: "sig-0".into(),
            slot: 55
        }
    );
    let book = SponsorBook::read(&path).unwrap();
    assert_eq!(
        (book.committed(), book.cleanup_reserve(), book.unresolved()),
        (5_000, 0, 0)
    );
    server.join().unwrap();
}

#[test]
fn malformed_validity_is_an_error_without_spending_or_releasing_the_ticket() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("book");
    let (job, _, _) = fixture();
    let payer = Keypair::new();
    let id = bs58::encode(Session::salt(&job, payer.pubkey()).unwrap()).into_string();
    SponsorBook::create(&path, payer.pubkey(), 10_000).unwrap();
    Journal::open(&path, payer.pubkey(), &job, id, false)
        .unwrap()
        .prepare(packet(Kind::Consume, 0))
        .unwrap();
    let original = std::fs::read(&path).unwrap();
    for malformed in [json!({"value":null}), json!({}), json!({"value":"false"})] {
        let (mut rpc, server) = mock(vec![
            genesis(),
            status(Value::Null),
            ("isBlockhashValid", malformed),
        ]);
        let err = job.step(&mut rpc, &payer, &path).unwrap_err();
        assert!(err.to_string().contains("blockhash validity"));
        assert_eq!(std::fs::read(&path).unwrap(), original);
        server.join().unwrap();
    }
}

#[test]
fn already_processed_replay_reconciles_the_same_ticket() {
    let (job, _, _) = fixture();
    let payer = Address::from([1; 32]);
    for kind in [Kind::Crank, Kind::Consume] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("book");
        SponsorBook::create(&path, payer, 10_000).unwrap();
        let mut j = Journal::open(&path, payer, &job, "a".into(), false).unwrap();
        j.prepare(packet(kind, 0)).unwrap();
        let mut script = vec![
            status(Value::Null),
            ("isBlockhashValid", json!({"value":true})),
            (
                "sendTransaction",
                json!({"mock_error": {
                    "code":-32002, "data":{"err":"AlreadyProcessed"},
                    "message":"Transaction simulation failed: This transaction has already been processed"
                }}),
            ),
            status(json!({"confirmationStatus":"confirmed","slot":3,"err":null})),
        ];
        if kind == Kind::Consume {
            script.push(bank(3, json!([marker(&job, 3)])));
        }
        let (rpc, server) = mock(script);
        assert_eq!(
            reconcile(&rpc, &job, &mut j, false, true).unwrap(),
            Progress::Pending("sig-0".into())
        );
        let book = SponsorBook::read(&path).unwrap();
        assert_eq!((book.committed(), book.unresolved()), (5000, 1));
        assert!(j.state().settled.is_none());
        drop(j);
        let mut restored = Journal::open(&path, payer, &job, "a".into(), false).unwrap();
        let progress = reconcile(&rpc, &job, &mut restored, false, true).unwrap();
        assert_eq!(
            progress,
            if kind == Kind::Consume {
                Progress::Confirmed {
                    signature: "sig-0".into(),
                    slot: 3,
                }
            } else {
                Progress::Advanced(1)
            }
        );
        let book = SponsorBook::read(&path).unwrap();
        assert_eq!((book.committed(), book.unresolved()), (5000, 0));
        let calls = server.join().unwrap();
        assert_eq!(calls[0], calls[3]);
    }
}

#[test]
fn unrelated_preflight_errors_never_count_as_already_processed() {
    let message = "Transaction simulation failed: This transaction has already been processed";
    assert!(already_processed(&json!({"code":-32002,"message":message})));
    assert!(transient_rpc_error(&json!({"code":-32016})));
    assert!(transient_rpc_error(&json!({"code":-32429})));
    let err = json!({"code":-32002, "message":message,
        "data":{"err":{"InstructionError":[0, {"Custom":429}]}, "logs":["AlreadyProcessed"]}});
    assert!(!already_processed(&err));
    assert!(!transient_rpc_error(&err));
    let (rpc, server) = mock(vec![("sendTransaction", json!({"mock_error":err}))]);
    assert!(matches!(
        broadcast(&rpc, &packet(Kind::Crank, 0)),
        Err(ChainError::Rpc(_))
    ));
    server.join().unwrap();
}

#[test]
fn marker_history_only_returns_matched_success_at_spend_slot() {
    let marker = Address::from([12; 32]);
    let signatures =
        [1u8, 2, 3, 4, 5].map(|v| solana_signature::Signature::from([v; 64]).to_string());
    let listed:Vec<_>=signatures.iter().enumerate().map(|(i,s)|
        json!({"slot":if i==0 {69} else {70},"err":if i==1 {json!("failure")} else {Value::Null},"signature":s})
    ).collect();
    let result = |slot: u64, sig: &str| {
        (
            "getTransaction",
            json!({"slot":slot,"meta":{"err":null},"transaction":{"signatures":[sig]}}),
        )
    };
    let (rpc, server) = mock(vec![
        ("getSignaturesForAddress", json!(listed)),
        result(71, &signatures[2]),
        result(70, &signatures[1]),
        result(70, &signatures[4]),
    ]);
    let history = marker_history(&rpc, marker, 70).unwrap();
    assert_eq!(history.len(), 1);
    assert_eq!(history[0].0, signatures[4]);
    let calls = server.join().unwrap();
    assert_eq!(calls[0][0], marker.to_string());
    assert_eq!(calls[0][1]["minContextSlot"], 70);
    assert_eq!(calls[1][1]["maxSupportedTransactionVersion"], 1);
}
