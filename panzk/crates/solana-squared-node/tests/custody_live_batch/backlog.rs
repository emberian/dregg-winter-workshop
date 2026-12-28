// SPDX-License-Identifier: AGPL-3.0-or-later
//! Build a certified backlog while the settlement worker is offline. The
//! outside prover can certify steps, but cannot submit custody settlements.
use super::*;
use solana_squared_node::prove::{Outside, Turn};

#[test]
#[ignore = "nine processes, real committee and settlement proofs"]
fn five_waiting_batches() {
    backlog(5);
}

fn backlog(count: usize) {
    let dir = tempfile::tempdir().unwrap();
    let home = dir.path().join("network");
    let boot = std::thread::spawn(move || {
        let art = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
        let pin = fs::read_to_string(art.join("last_proof_span.name")).unwrap();
        generate_cluster_configs(&KeygenOptions {
            custody: true, batch_circuit: Some(hex::decode(pin.trim()).unwrap().try_into().unwrap()),
            execution: solana_squared_node::config::KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(pin.trim()).unwrap()),
            relays: Some(0), pool: false, committee_size: 4, fault_bound: 1, provers: 1,
            tickets: 0, ticket_bits: 0, base_port: free_ports(),
            ..KeygenOptions::new(&home)
        }).unwrap();
        localnet_up(&LocalnetOptions {
            binary: Some(PathBuf::from(env!("CARGO_BIN_EXE_solana-squared"))),
            ..LocalnetOptions::new(&home)
        }).unwrap()
    }).join().unwrap();
    let guard = LiveGuard { net: Some(boot) };
    let net = guard.net.as_ref().unwrap();
    let m = &net.manifest;
    assert_eq!(net.processes.len(), 9);
    let key = |n: &str| net.dir.join(format!("keys/{n}.key"));
    let client = SolanaRpcL1Client::from_manifest(m, Some(&key("payer")), None).unwrap();
    let worker = load_solana_keypair(key("prover-0")).unwrap().pubkey();
    let verifier = Pubkey::new_from_array(m.custody.as_ref().unwrap().decider);
    let bearer = format!("Bearer {}", RoleConfig::load(net.dir.join("sequencer.toml")).unwrap().auth_token.unwrap());
    let state = format!("{}/state", m.light_client_url.trim_end_matches('/'));
    let secret = dir.path().join("outside.key");
    solana_squared_node::config::write_secret_0600(&secret, &[0x98; 32]).unwrap();
    let outside = Outside::new(&m.sequencer_url, m.vault_address().unwrap(), &secret).unwrap();
    net.stop("prover-0").unwrap();
    let mut certified = Vec::new();
    for seq in 0..count {
        let account = account_of(&Keys::of_generation([0x40 + seq as u8; 32], 0, 0));
        client.deposit(DEPOSIT_LAMPORTS, &wide(&account), None).unwrap();
        match outside.turn(Duration::from_secs(25), false).unwrap() {
            Turn::Proved(name, _) => assert_eq!(name, format!("batch {seq}")),
            other => panic!("committee proof {seq}: {other:?}"),
        }
        until("certified header at the light client", || {
            let reply = ask("GET", &state, None).ok()?;
            (num(&reply["batches"]) == seq as u64 + 1).then_some(())
        });
        let at = Instant::now();
        let (header, _, _, _) = served_batch(m, &bearer, seq as u64);
        assert_eq!((header.seq, header.inbox), (seq as u64, seq as u64 + 1));
        certified.push((at, header.post_state));
        eprintln!("certified {seq}");
    }
    // "seq" at the RPC is the vault's proof count, not the light client's
    // header number. Here each deposit made one distinct certified header.
    let pending = client.observe_vault().unwrap();
    assert_eq!((pending.seq, pending.inbox, pending.deposits_total_count), (0, 0, count as u64));
    let prior: BTreeSet<_> = list_sigs_newest_first(&client, &worker).into_iter().collect();
    let begun = Instant::now();
    net.start("prover-0").unwrap();
    let mut delays = Vec::new();
    let mut spans = Vec::new();
    let proofs = until("the certified prefix on the vault", || {
        let v = client.observe_vault().ok()?;
        assert!(!v.frozen);
        if v.inbox as usize > delays.len() {
            let stop = Instant::now();
            let end = v.inbox as usize;
            assert_eq!(v.state[..], certified[end - 1].1[..]);
            spans.push(end - delays.len());
            for (at, _) in &certified[delays.len()..end] {
                delays.push(stop.duration_since(*at).as_secs_f64());
            }
            eprintln!("vault {} inbox {} delays {delays:.2?}", v.seq, end);
        }
        (delays.len() == count).then_some(v.seq)
    });
    let seconds = begun.elapsed().as_secs_f64();
    let fresh = || list_sigs_newest_first(&client, &worker).into_iter().filter(|s| !prior.contains(s)).collect::<Vec<_>>();
    let transaction = |s: &str| client.rpc.call("getTransaction", json!([s, {"encoding":"base64","maxSupportedTransactionVersion":1}])).unwrap();
    let sigs = until("last receipt closed", || {
        let got = fresh();
        let tx = transaction(got.first()?);
        let bytes = BASE64.decode(tx["transaction"][0].as_str()?).unwrap();
        let message = decode_transaction(&bytes).unwrap().message;
        message.instructions().iter().any(|i| message.static_account_keys()[i.program_id_index as usize] == verifier && i.data.first() == Some(&2)).then_some(got)
    });
    let (mut units, mut fees) = (0u64, 0u64);
    for sig in &sigs {
        let tx = transaction(sig);
        let bytes = BASE64.decode(tx["transaction"][0].as_str().unwrap()).unwrap();
        assert_eq!(decode_transaction(&bytes).unwrap().message.static_account_keys()[0], worker);
        let meta = &tx["meta"];
        assert!(meta["err"].is_null());
        units += num(&meta["computeUnitsConsumed"]);
        fees += num(&meta["fee"]);
    }
    let peak = net.pid("prover-0").and_then(|pid| fs::read_to_string(format!("/proc/{pid}/status")).ok())
        .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM:")).map(str::to_owned));
    eprintln!("backlog {count} settlements {proofs} spans {spans:?} tx {} units {units} fees {fees} delays {delays:.2?} from_restart {seconds:.2} worker {peak:?}", sigs.len());
    assert_eq!((proofs, spans), (1, vec![count]));
    assert!(net.status().unwrap().iter().all(|p| p.alive));
    assert!(units > 0 && fees > 0);
}
