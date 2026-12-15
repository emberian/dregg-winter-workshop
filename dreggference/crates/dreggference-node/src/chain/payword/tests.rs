// Transport only. The SDK's pool5_payword102_and_relayer_litesvm
// exercises proof verification and CPI independently.
use super::*;
use dreggference_wire::pool5::{Pool5Params, POOL5_STATE_LEN};
use std::{
    io::{BufRead, BufReader, Read},
    net::TcpListener,
    thread,
};

type Reply = (&'static str, Value);
fn mock(script: Vec<Reply>) -> (RpcChainClient, thread::JoinHandle<Vec<Value>>) {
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
                json!(tx.signatures[0].to_string())
            } else {
                result
            };
            calls.push(req["params"].clone());
            let body = json!({"jsonrpc":"2.0","id":1,"result":result}).to_string();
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
    assert!(!path.exists());
    server.join().unwrap();
}

#[test]
fn restart_after_ambiguous_upload_replays_exact_bytes_then_advances_once() {
    let (job, pool, vk) = fixture();
    let payer = Keypair::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("job");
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
    let state: State = serde_json::from_reader(File::open(path).unwrap()).unwrap();
    assert_eq!(state.uploaded, 1);
    assert!(state.pending.is_none());
    assert!(state.settled.is_none());
}

fn pending(kind: Kind) -> State {
    State {
        pending: Some(Packet {
            kind,
            signature: "sig".into(),
            bytes: String::new(),
            hash: String::new(),
            last_valid: 123,
        }),
        ..Default::default()
    }
}
#[test]
fn only_confirmed_successful_consumer_records_payment() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("job");
    for (kind, err) in [
        (Kind::Consume, false),
        (Kind::Consume, true),
        (Kind::Close, false),
        (Kind::Crank, false),
    ] {
        let mut s = pending(kind);
        let (rpc, server) = mock(vec![
            status(json!({"confirmationStatus":"processed","slot":2,"err":null})),
            status(
                json!({"confirmationStatus":"confirmed","slot":3,"err":err.then_some("failed")}),
            ),
        ]);
        assert!(matches!(
            reconcile(&rpc, &path, &mut s, false),
            Ok(Progress::Pending(_))
        ));
        assert_eq!(reconcile(&rpc, &path, &mut s, false).is_err(), err);
        server.join().unwrap();
        let saved: State = serde_json::from_reader(File::open(&path).unwrap()).unwrap();
        assert_eq!(saved.settled.is_some(), kind == Kind::Consume && !err);
        assert_eq!(saved.closed, kind == Kind::Close);
    }
}

#[test]
fn cancellation_never_resends_an_unresolved_spend() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("job");
    let mut s = pending(Kind::Consume);
    let (rpc, server) = mock(vec![
        status(Value::Null),
        ("isBlockhashValid", json!({"value":true})),
        status(Value::Null),
        ("isBlockhashValid", json!({"value":false})),
        ("getBlockHeight", json!(124)),
    ]);
    assert!(matches!(
        reconcile(&rpc, &path, &mut s, true),
        Ok(Progress::Pending(_))
    ));
    assert!(reconcile(&rpc, &path, &mut s, true).is_err());
    assert!(s.pending.is_none() && s.settled.is_none() && !s.closed);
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
        assert_eq!(&next_upload(plan.clone(), data).unwrap(), packet);
        for ix in packet {
            if ix.data[0] == OP_WRITE_STAGE {
                offset += (ix.data.len() - 5) as u32;
            }
        }
    }
    assert_eq!(offset as usize, job.proof.len());
    d[STAGE_WRITTEN..STAGE_WRITTEN + 4].copy_from_slice(&1u32.to_le_bytes());
    assert!(next_upload(plan, Some(&d)).is_err());
}

#[test]
fn verified_header_drives_opcode_102_and_rechecks_confirmation_after_restart() {
    let (job, pool, _) = fixture();
    let payer = Keypair::new();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("job");
    let mut stage = vec![0; STAGE_STATE_OFF];
    stage[..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_WRITER..STAGE_VK_KEY].copy_from_slice(payer.pubkey().as_ref());
    stage[STAGE_VK_KEY..STAGE_VK_DIGEST].copy_from_slice(&job.route.vk);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&sbf_key_digest());
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&job.statement().unwrap().1);
    stage[STAGE_TIER] = job.tier;
    stage[STAGE_PHASE] = PHASE_VERIFIED;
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
        genesis(),
        confirmed,
        genesis(),
        status(Value::Null),
    ]);
    let Progress::Pending(signature) = job.step(&mut rpc, &payer, &path).unwrap() else {
        panic!()
    };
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
    assert_eq!(ix.data, job.args);
    assert_eq!(
        tx.message.static_account_keys()[ix.program_id_index as usize],
        job.route.program.into()
    );
}
