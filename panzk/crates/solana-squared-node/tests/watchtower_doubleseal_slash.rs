// SPDX-License-Identifier: AGPL-3.0-or-later
//! One of four seats seals two inputs for one batch. A watchtower that peers tell of both signatures finds it by itself and has the stake's own program take the bond: a tenth to the finder, the rest
//! burnt, the record convicted for good. The three others are a quorum from the watchtower's next look at L1, in the same epoch, and nothing that the vault holds for its users has moved.
//!
//! The programs are Lean's `vault_node.so` and `stake.so` in LiteSVM, the watchtower is a [`NodeCore`] and then a whole node over HTTP, and what it submits goes through the client that a node has.
//!
//!     cargo test -p solana-squared-node --test watchtower_doubleseal_slash -- --nocapture
#![cfg(feature = "litesvm-backend")]

use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use dsig_solana_wire::bridge_vault as v;
use dsig_solana_wire::finality::AnchorSeal;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use ed25519_dalek::{Signer as _, SigningKey};
use solana_address::Address as Pubkey;
use solana_signer::Signer as _;
use solana_squared_node::anchor::{AnchorVote, WitnessSeal, batch_seal};
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{L1ExecutionKind, RoleConfig, load_ed25519_signing_key, load_solana_keypair};
use solana_squared_node::core::{NodeCore, NodeEffect, NodeIn, vrf_secret};
use solana_squared_node::l1::{InMemoryLiteSvmL1, L1Action, L1Adapter as _, L1Rpc as _, LiteSvmRpcServer, associated_token_address, clean::Kind};
use solana_squared_node::net::spawn_daemon_with_shutdown;
use solana_squared_node::{peers, vault_program};
use solana_squared_node::wire::{PeerId, RpcRequest, WireMsg, WsEvent};

fn vote(seat: u16, key: &SigningKey, seal: &AnchorSeal) -> AnchorVote {
    AnchorVote::Ed25519 { seat, voter_pk: key.verifying_key().to_bytes(), sig: key.sign(&seal.to_bytes()).to_bytes() }
}

fn report(seal: &AnchorSeal, vote: &AnchorVote) -> WireMsg {
    let AnchorVote::Ed25519 { voter_pk, sig, .. } = vote else { unreachable!() };
    WireMsg::anchor_signed(seal, &[(*voter_pk, *sig)])
}

fn peer(seal: &AnchorSeal, vote: &AnchorVote) -> NodeIn {
    let msg = report(seal, vote);
    NodeIn::ClientRpc { req_id: 1, req: RpcRequest::PeerMessage { from: PeerId::Producer(1), msg } }
}

fn submissions(effects: &[NodeEffect]) -> Vec<&L1Action> {
    effects.iter().filter_map(|e| match e {
        NodeEffect::SubmitL1(a) => Some(a),
        _ => None,
    }).collect()
}

fn quiet(tower: &mut NodeCore, input: NodeIn) {
    let effects = tower.handle(input).unwrap();
    assert!(submissions(&effects).is_empty(), "{effects:?}");
    assert!(!effects.iter().any(|e| matches!(e, NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, .. }) if kind == "two_seals")));
}

// Wait on the actual L1 observation, independent of polling speed on the host.
fn wait_for_stake(base: &str, amount: u64) {
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let status: serde_json::Value = ureq::get(&format!("{base}/status"))
            .timeout(Duration::from_secs(5)).call().unwrap().into_json().unwrap();
        if status["ok"]["vault"]["staked"].as_u64() == Some(amount) {
            return;
        }
        assert!(Instant::now() < deadline, "watchtower did not see {amount}: {status}");
        std::thread::sleep(Duration::from_millis(25));
    }
}

#[test]
fn checks_reports_batch_equivocation_without_masking_a_log_fault() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([0x39; 32]), producers: vec![3, 2, 2, 1], seats: 8,
        pool: false, tickets: 0, max_seqs: 4, provers: 1, relays: Some(0),
        custody: false, execution: L1ExecutionKind::in_room("open"),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    assert!(m.custody.is_none());
    let program = std::env::var_os("SOLANA_SQUARED_SBF_SO").map(std::path::PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"));
    let l1 = solana_squared_node::cli::bootstrap_l1(m, &std::fs::read(program).unwrap(), &made.keys_dir).unwrap();
    l1.warp_slots(m.slot_len).unwrap();
    let was = l1.observe_vault().unwrap();
    let key = load_ed25519_signing_key(made.keys_dir.join("committee-2.ed25519.key")).unwrap();
    let voter = key.verifying_key().to_bytes();
    let mut tower = NodeCore::open(&RoleConfig::load(&made.watchtower).unwrap(), m).unwrap();
    quiet(&mut tower, NodeIn::L1Observed(was.clone()));
    let vault = m.vault_address().unwrap();
    let a = batch_seal(&vault, was.seq, b"batch A").unwrap();
    let b = batch_seal(&vault, was.seq, b"batch B").unwrap();
    let input = |s: &AnchorSeal| peer(s, &vote(2, &key, s));
    quiet(&mut tower, input(&a));
    quiet(&mut tower, input(&a));
    quiet(&mut tower, peer(&b, &vote(2, &key, &a)));
    let found = tower.handle(input(&b)).unwrap();
    assert_eq!(found.iter().filter(|e| matches!(e, NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, .. }) if kind == "two_seals")).count(), 1);
    assert!(submissions(&found).is_empty());
    quiet(&mut tower, input(&b));

    // No collision with the slashable domain, even at the same number.
    let log = |s| AnchorSeal { vault, log_seq: was.log_seq, ..s };
    quiet(&mut tower, input(&log(a)));
    let slash = tower.handle(input(&log(b))).unwrap();
    assert!(matches!(submissions(&slash).as_slice(), [L1Action::Slash { staker, .. }] if *staker == voter));
}

#[test]
fn watchtower_slashes_batch_equivocation_on_stake_so() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([0x52; 32]),
        producers: vec![3, 2, 2, 1],
        seats: 8,
        pool: false,
        tickets: 0,
        max_seqs: 4,
        provers: 1,
        relays: Some(0),
        custody: true,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([0x77; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let programs = made.manifest.custody.as_mut().unwrap();
    programs.batch_circuit = [0x61; 32];
    programs.escape_circuit = [0x62; 32];
    programs.epoch_key_hash = [0x63; 32];
    let stake = Pubkey::new_from_array(programs.stake);
    let m = &made.manifest;
    let (vault, mint, unit) = (m.vault_address().unwrap(), m.dregg_mint().unwrap(), m.min_bond);
    let key = |name: &str| load_solana_keypair(made.keys_dir.join(name)).unwrap();
    let seats: Vec<_> = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let voter = seats[2].verifying_key().to_bytes();
    let operator = m.operator_pubkey().unwrap();
    assert_ne!(operator, voter);

    // Open with the first producer. The same operator funds seat 2 with its
    // separate voter's approval. The remaining producers fund themselves.
    assert_eq!(vault_program::has().collect::<Vec<_>>(), [1, 2, 3, 4, 5, 6, 7]);
    let verifier = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
    let l1 = InMemoryLiteSvmL1::open_with_verifier(
        m, vault_program::LEAN, key("authority.key"), key("payer.key"), key("operator.key"), Some(&verifier),
    ).unwrap();
    let client = |name: &str| {
        let owner = Arc::new(key(name));
        l1.airdrop(owner.pubkey().as_array(), 1_000_000_000).unwrap();
        InMemoryLiteSvmL1::new(l1.rpc.clone(), m, Some(owner.clone()), Some(owner)).unwrap()
    };
    let bond = 2 * unit;
    client("producer-1.key").stake(2 * unit, &vrf_secret(&seats[1]).public().0).unwrap();
    l1.bond_for(bond, &vrf_secret(&seats[2]).public().0, &key("producer-2.key")).unwrap();
    client("producer-3.key").stake(unit, &vrf_secret(&seats[3]).public().0).unwrap();
    let pool = Pubkey::find_program_address(&[b"SSQSTPOL", &vault, &mint], &stake).0;
    let record = |who: &[u8; 32]| Pubkey::find_program_address(&[b"SSQSTAKR", pool.as_ref(), who], &stake).0;
    let escrow = Pubkey::find_program_address(&[b"SSQSTBND", pool.as_ref()], &stake).0;
    let account = |at: Pubkey| l1.rpc.accounts(&[at]).unwrap().pop().unwrap().unwrap();
    let tokens = |at| u64::from_le_bytes(account(at).data[64..72].try_into().unwrap());
    let read_pool = || v::StakePoolV3::from_bytes(&account(pool).data).unwrap();
    let seat = || v::StakerRecordV3::from_bytes(&account(record(&voter)).data).unwrap();
    let bonds = l1.rpc.naming(&pool, 8).unwrap();
    assert_eq!(bonds.len(), 4);
    for tx in bonds {
        let ix = &tx.message.instructions()[0];
        assert_eq!((tx.message.static_account_keys()[ix.program_id_index as usize], ix.data[0]), (stake, v::OP_BOND));
    }
    let before = seat();
    assert_eq!((before.operator_owner, before.voter_ed25519, before.bonded_amount, before.convicted), (operator, voter, bond, false));
    assert_eq!((read_pool().total_active_stake, tokens(escrow)), (8 * unit, 8 * unit));

    // Deposit the very same mint into the independent custody PDA.
    let user = client("producer-1.key");
    let source = associated_token_address(&seats[1].verifying_key().to_bytes(), &mint);
    user.enqueue(Kind::Deposit, [0x81; 32], 5_000_000, None, &[], None).unwrap();
    user.enqueue(Kind::Deposit, [0x82; 32], 123_456, None, &[], Some((mint, source))).unwrap();
    let reserve = Pubkey::find_program_address(&[b"SSQRESRV", &vault, &mint], &m.program_id().unwrap().into()).0;
    assert_eq!((l1.head().unwrap().reserve, tokens(reserve)), (5_000_000, 123_456));
    let custody = || (account(vault.into()), account(reserve));
    let reserves = custody();
    let operator_record = account(record(&operator));

    let cfg = RoleConfig::load(&made.watchtower).unwrap();
    let finder = load_solana_keypair(cfg.payer_key_file.as_ref().unwrap()).unwrap();
    let bounty = Pubkey::new_from_array(associated_token_address(finder.pubkey().as_array(), &mint));
    assert_eq!(bounty.to_bytes(), m.finder_tokens().unwrap());
    l1.airdrop(finder.pubkey().as_array(), 1_000_000_000).unwrap();
    let watcher = InMemoryLiteSvmL1::new(l1.rpc.clone(), m, Some(Arc::new(finder)), None).unwrap();
    let was = watcher.observe_vault().unwrap();
    let mut tower = NodeCore::open(&cfg, m).unwrap();
    quiet(&mut tower, NodeIn::L1Observed(was.clone()));
    let old = tower.anchor_roster();
    assert_eq!((old.active_stake(), old.seats[2].stake), (8 * unit, bond));
    let a = batch_seal(&vault, was.seq, b"batch A").unwrap();
    let b = batch_seal(&vault, was.seq, b"batch B").unwrap();
    assert_eq!(a.vault, HostKeccak256.keccak256_slices(&[b"SSQBATCH", &vault]));
    let (one, two) = (vote(2, &seats[2], &a), vote(2, &seats[2], &b));
    let direct = AnchorSeal { vault, ..b };
    quiet(&mut tower, peer(&direct, &vote(2, &seats[2], &direct)));
    quiet(&mut tower, peer(&a, &one));
    quiet(&mut tower, peer(&a, &one));
    quiet(&mut tower, peer(&b, &one));
    let foreign = batch_seal(&[0x55; 32], was.seq, b"foreign").unwrap();
    assert!(tower.handle(peer(&foreign, &vote(2, &seats[2], &foreign))).is_err());
    let found = tower.handle(peer(&b, &two)).unwrap();
    assert_eq!(found.iter().filter(|e| matches!(e, NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, .. }) if kind == "two_seals")).count(), 1);
    assert!(matches!(submissions(&found).as_slice(), [L1Action::Slash { staker, .. }] if *staker == voter));
    quiet(&mut tower, peer(&b, &two));
    assert_eq!(tower.anchor_roster(), old, "an accusation has no voting effect");

    // Simulate a crash before submission. The durable copy must independently
    // recover the action, even if neither peer returns.
    drop(tower);
    let mut tower = NodeCore::open(&cfg, m).unwrap();
    let replayed = tower.handle(NodeIn::L1Observed(was.clone())).unwrap();
    assert!(matches!(submissions(&replayed).as_slice(), [L1Action::Slash { staker, .. }] if *staker == voter));

    // An independent daemon receives only the two signed HTTP reports. It
    // submits the transaction and refreshes its own view through Solana RPC.
    let rpc = LiteSvmRpcServer::spawn(&l1, "127.0.0.1:0").unwrap();
    let mut local = m.clone();
    local.l1_rpc_url = rpc.url.clone();
    assert_eq!(solana_squared_node::l1::rpc_url(&local), rpc.url);
    let live = RoleConfig {
        wal_dir: dir.path().join("live"),
        bind_addr: "127.0.0.1:0".into(),
        auth_token: None,
        outside: true,
        poll_interval_ms: 100,
        ..cfg.clone()
    };
    let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
    let daemon = rt.block_on(spawn_daemon_with_shutdown(live, local)).unwrap();
    let base = format!("http://{}", daemon.addr);
    wait_for_stake(&base, 8 * unit);
    let send = |seal, vote| peers::post(
        &format!("{base}/peer"), &seats[1], &vault, PeerId::Producer(1), PeerId::Watchtower(0), &report(seal, vote),
    ).unwrap();
    send(&a, &one);
    assert!(!seat().convicted);
    send(&b, &two);
    wait_for_stake(&base, 6 * unit);
    rt.block_on(daemon.shutdown());
    drop(rpc);
    let now = watcher.observe_vault().unwrap();
    quiet(&mut tower, NodeIn::L1Observed(now.clone()));

    // Inspect the landed instructions, including each signature, key and message reference.
    let tx = l1.rpc.naming(&record(&voter), 1).unwrap().pop().unwrap();
    let keys = tx.message.static_account_keys();
    assert_eq!(keys[0].to_bytes(), m.finder_pubkey().unwrap());
    let [ed, slash, ..] = tx.message.instructions() else { panic!("missing slash") };
    assert_eq!(keys[ed.program_id_index as usize], Pubkey::from_str_const("Ed25519SigVerify111111111111111111111111111"));
    assert_eq!(ed.data[..2], [2, 0]);
    for (i, (seal, signed)) in [(a, one), (b, two)].into_iter().enumerate() {
        let AnchorVote::Ed25519 { sig, .. } = signed else { unreachable!() };
        let field = |n: usize| {
            let at = 2 + 14 * i + 2 * n;
            u16::from_le_bytes(ed.data[at..at + 2].try_into().unwrap()) as usize
        };
        assert_eq!([field(1), field(3), field(5), field(6)], [0xffff, 0xffff, 112, 0xffff]);
        assert_eq!(ed.data[field(0)..field(0) + 64], sig);
        assert_eq!(ed.data[field(2)..field(2) + 32], voter);
        assert_eq!(ed.data[field(4)..field(4) + 112], seal.to_bytes());
    }
    assert_eq!(keys[slash.program_id_index as usize], stake);
    assert_eq!(slash.data, [v::OP_SLASH_EQUIVOCATION, 0]);
    let named: Vec<_> = slash.accounts.iter().map(|i| keys[*i as usize]).collect();
    assert_eq!(named, [pool, record(&voter), escrow, bounty, mint.into(), account(mint.into()).owner.into(),
        Pubkey::from_str_const("Sysvar1nstructions1111111111111111111111111")]);
    assert!(!keys.contains(&vault.into()) && !keys.contains(&reserve));

    // Whoever shows the same again is refused before anything is sent: the program would take the fee and nothing else.
    let again = submissions(&found)[0].clone();
    assert!(watcher.execute_action(&again).unwrap_err().contains("taken before"));
    assert_eq!(l1.rpc.naming(&record(&voter), 8).unwrap().len(), 2, "the bond and what took it");

    let after = seat();
    assert!(after.convicted);
    assert_eq!((after.bonded_amount, after.unbonding_amount), (0, 0));
    assert_eq!(was.dregg_supply - now.dregg_supply, bond * 9 / 10);
    assert_eq!((now.finder_dregg - was.finder_dregg, tokens(bounty)), (bond / 10, bond / 10));
    assert_eq!((read_pool().total_active_stake, tokens(escrow)), (6 * unit, 6 * unit));
    assert_eq!(account(record(&operator)), operator_record);
    assert_eq!(custody(), reserves);
    assert_eq!((now.slot, now.tables[0].epoch, now.tables[0].left), (was.slot, was.tables[0].epoch, 6 * unit));
    let left = tower.anchor_roster();
    assert_eq!((left.active_stake(), left.seats[2].stake, left.others), (6 * unit, 0, 0));
    let next = batch_seal(&vault, was.seq + 1, b"next").unwrap();
    let honest = [vote(0, &seats[0], &next), vote(1, &seats[1], &next)];
    assert!(WitnessSeal::assemble_ed25519(&next, &old, &honest).is_err());
    WitnessSeal::assemble_ed25519(&next, &left, &honest).unwrap().verify(&next, &left).unwrap();
    l1.warp_slots(151).unwrap();
    quiet(&mut tower, NodeIn::L1Observed(watcher.observe_vault().unwrap()));
    drop(tower);
    let mut restarted = NodeCore::open(&cfg, m).unwrap();
    quiet(&mut restarted, NodeIn::L1Observed(watcher.observe_vault().unwrap()));
    quiet(&mut restarted, peer(&a, &vote(2, &seats[2], &a)));
    quiet(&mut restarted, peer(&b, &vote(2, &seats[2], &b)));
}
