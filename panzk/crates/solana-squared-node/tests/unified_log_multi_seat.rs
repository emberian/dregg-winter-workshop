// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unequal producer weights, the public inbox and the three independent
//! programs that hold user reserves, stake, and execute call exits.

#![cfg(feature = "litesvm-backend")]

use std::path::Path;
use std::time::{Duration, Instant};

use dreggference_wire::pool5::DrgPool5Note;
use dsig_agg::qax::{self, Kinds, Params};
use dsig_lastproof::{circuit::sample, prover::Plan, wired};
use dsig_solana_wire::bridge_vault::{self as v, VAULT_NODE_OPCODES};
use dsig_solana_wire::finality::{AnchorSeal, quorum};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::ledger_run::bytes as word_bytes;
use dsig_solana_wire::sealed::MAX_DIRECT_SEAL_ENVELOPE;
use panzk_zkvm::solana_squared::slot_encrypt::{
    GgmTicketVerdict, L1_WINDOW_LOG2_DEFAULT, L1WindowEpoch, L1WindowKeys, L1WindowSeatTree,
    l1_entry_header, l1_window_key_hash, l1_window_of_slot, l1_window_slab_ticket,
    open_l1_window_ticket, seal_l1_window_ticket,
};
use solana_squared_node::cli::{GeneratedCluster, bootstrap_l1_with_verifier};
use solana_squared_node::config::load_solana_keypair;
use solana_squared_node::l1::{
    Evidence, InMemoryLiteSvmL1, L1Action, L1Rpc as _, associated_token_address,
    clean::{ExitLeaf, Frame, Kind, QAxCommittee, Rotation},
};
use solana_squared_node::vault_program;

use ed25519_dalek::{Signer as _, SigningKey};

use panzk_zkvm::solana_squared::flow_curve::{
    FLOW_BATCH_SHARE_PAYLOAD_BYTES, FLOW_TICKS, FlowError, FlowKeyDeal, FlowOrderSpec, FlowSide,
    encrypt_flow_limit_order, flow_escrow_app_tag, reconstruct_excess_demand, try_sum_flow_batch,
    verify_flow_order_ntt_relation,
};
use panzk_zkvm::solana_squared::flow_keeper::{FlowPayee, flow_terms};
use panzk_zkvm::solana_squared::slot_encrypt::{
    GGM_COMPACT_WRAP_BYTES, GGM_SHARED_C1_BYTES, GgmEnvelopeError, GgmTicketMaster, Setup,
    SingleUseTicketEnvelope, TicketSlabTree, open_single_use_ticket, seal_single_use_ticket,
    verify_all_ticket_columns,
};
use panzk_zkvm::solana_squared::solana_key;
use serde_json::{Value, json};

use solana_address::Address as Pubkey;
use solana_instruction::AccountMeta;
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_squared_node::anchor::{
    AnchorError, AnchorRoster, AnchorSeat, AnchorVote, DoubleSealEvidence, QAX_ANCHOR_KIND,
    QAX_DEFAULT_GRIND_BOUND, SealWire, SeatQAxSigner, SmoothWeightedSchedule, WitnessSeal, batch_seal,
    sign_anchor_ed25519_once, sign_anchor_qax_once,
};
use solana_squared_node::book::{PublicPart, draft_runs_begun};
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{L1ExecutionKind, RoleConfig, load_ed25519_signing_key};
use solana_squared_node::l1::{L1Adapter as _, LiteSvmRpcServer};
use solana_squared_node::net::spawn_daemon_with_shutdown;
use solana_squared_node::peers;
use solana_squared_node::wal::{ReplayState, Wal};
use solana_squared_node::wire::{PeerId, WireMsg};

const SEAT_STAKES: [u64; 7] = [310, 210, 140, 120, 90, 70, 60];
/// Nearly the same parts for a committee whose word is proved: each place is a signature in the proof, so it has 64 at the most. These have as many of the 20 seats as those above.
const PLACES: [u64; 7] = [19, 13, 9, 8, 6, 4, 4];

fn cluster(dir: &Path, epoch_key_hash: [u8; 32], seal_window_log2: u8, circuit: [u8; 32]) -> GeneratedCluster {
    let mut made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 4,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        seats: 20,
        pool: false,
        producers: PLACES.to_vec(),
        custody: true,
        execution: L1ExecutionKind::in_room("open"),
        ..KeygenOptions::new(dir.join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    m.forced_windows = None;
    m.lease_slots = 5;
    m.wind_slots = 120;
    m.unbond_slots = 3;
    let p = m.custody.as_mut().unwrap();
    p.batch_circuit = circuit;
    p.escape_circuit = [0xE3; 32];
    p.force_window = 20;
    p.epoch_key_hash = epoch_key_hash;
    p.seal_window_log2 = seal_window_log2;
    made
}

fn artifact(name: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../dsig-v2/crates/dsig-lastproof/artifacts")
        .join(name);
    std::fs::read(path).unwrap()
}

fn open(made: &GeneratedCluster) -> InMemoryLiteSvmL1 {
    assert_eq!(
        vault_program::has().collect::<Vec<_>>(),
        [1, 2, 3, 4, 5, 6, 7]
    );
    assert_eq!(v::STAKE_OPCODES, [1, 2, 3, 4]);
    let so = vault_program::of(&made.manifest, None).unwrap();
    bootstrap_l1_with_verifier(
        &made.manifest,
        &so,
        &made.keys_dir,
        Some(&artifact("wired-9.so")),
    )
    .unwrap()
}

fn data(l: &InMemoryLiteSvmL1, at: [u8; 32]) -> Vec<u8> {
    l.rpc
        .accounts(&[at.into()])
        .unwrap()
        .pop()
        .unwrap()
        .unwrap()
        .data
}

fn tokens(l: &InMemoryLiteSvmL1, at: [u8; 32]) -> u64 {
    u64::from_le_bytes(data(l, at)[64..72].try_into().unwrap())
}

fn stake_lifecycle(l: &InMemoryLiteSvmL1, made: &GeneratedCluster) {
    let m = &made.manifest;
    let start = l.observe_vault().unwrap();
    assert_eq!(start.stakers.len(), 7);
    assert_eq!(start.staked, PLACES.iter().sum::<u64>() * m.min_bond);
    let vault = data(l, l.vault_address);
    let operator = m.operator_pubkey().unwrap();
    let bonds = m.bond_account().unwrap();
    assert_eq!(tokens(l, bonds), start.staked);
    let amount = PLACES[0] * m.min_bond;
    let before = tokens(l, m.operator_tokens().unwrap());
    l.unstake(amount).unwrap();
    assert!(l.release_stake(&operator).is_err());
    l.warp_slots(m.unbond_slots).unwrap();
    assert!(l.release_stake(&operator).is_err());
    l.warp_slots(1).unwrap();
    l.release_stake(&operator).unwrap();
    assert_eq!(tokens(l, m.operator_tokens().unwrap()), before + amount);
    assert!(l.staker(&operator).unwrap().is_none());
    let sk = load_ed25519_signing_key(made.keys_dir.join("producer-1.key")).unwrap();
    let voter = sk.verifying_key().to_bytes();
    let signed = |root| {
        let seal = solana_squared_node::anchor::batch_seal(&l.vault_address, 2, &[root; 32]).unwrap();
        let sig = sk.sign(&seal.to_bytes()).to_bytes();
        (seal, sig)
    };
    let slash = |a, b| {
        l.execute_action(&L1Action::Slash {
            staker: voter,
            evidence: Evidence::DoubleSeal([signed(a), signed(b)]),
        })
    };
    assert!(slash(1, 1).is_err());
    slash(1, 2).unwrap();
    let end = l.observe_vault().unwrap();
    let slashed = PLACES[1] * m.min_bond;
    assert_eq!(end.finder_dregg - start.finder_dregg, slashed / 10);
    assert_eq!(
        start.dregg_supply - end.dregg_supply,
        slashed - slashed / 10
    );
    assert_eq!(end.staked, start.staked - amount - slashed);
    assert_eq!(tokens(l, bonds), end.staked);
    assert!(l.staker(&voter).unwrap().unwrap().convicted);
    assert!(slash(1, 2).is_err());
    assert_eq!(data(l, l.vault_address), vault);
}

fn http_req(
    method: &str,
    url: &str,
    headers: &[(&str, &str)],
    body: Option<&[u8]>,
) -> (u16, String) {
    let agent = ureq::AgentBuilder::new()
        .timeout(Duration::from_secs(5))
        .build();
    let res = match method {
        "GET" => {
            let mut r = agent.get(url);
            for (k, val) in headers {
                r = r.set(k, val);
            }
            r.call()
        }
        "POST" => {
            let mut r = agent.post(url);
            for (k, val) in headers {
                r = r.set(k, val);
            }
            r.send_bytes(body.unwrap_or(&[]))
        }
        other => panic!("unsupported method {other}"),
    };
    let resp = match res {
        Ok(r) | Err(ureq::Error::Status(_, r)) => r,
        Err(e) => panic!("HTTP {method} {url} transport error: {e}"),
    };
    let status = resp.status();
    let text = resp.into_string().unwrap_or_default();
    (status, text)
}

#[test]
fn multi_seat_swrr_anchor_qax_double_seal_and_signed_peer_auth() {
    assert!(VAULT_NODE_OPCODES.is_sorted());

    // 1. Seven independent seats with unequal raw u64 stakes summing to 1,000 (`> 2/3` requires >= 667).
    let mut seat_kps: Vec<(Keypair, SigningKey, u64)> = SEAT_STAKES
        .iter()
        .enumerate()
        .map(|(i, &stake)| {
            let seed = [0x40 + i as u8; 32];
            (
                Keypair::new_from_array(seed),
                SigningKey::from_bytes(&seed),
                stake,
            )
        })
        .collect();
    // Sort by pubkey so seat indices match ascending key order cleanly.
    seat_kps.sort_by_key(|(kp, _, _)| kp.pubkey().to_bytes());
    let stakes: Vec<u64> = seat_kps.iter().map(|(_, _, s)| *s).collect();
    assert_eq!(stakes.iter().sum::<u64>(), 1_000);
    assert!(!quorum(666, 1_000) && quorum(667, 1_000));

    // Smooth-weighted schedule proportionality & view-1 failover skipping stalled primary.
    let mut sched = SmoothWeightedSchedule::new(stakes.clone());
    let mut counts = vec![0u64; 7];
    for seq in 0..1_000u64 {
        let primary = sched.leader_at(seq, 0).unwrap();
        let failover = sched.leader_at(seq, 1).unwrap();
        assert_ne!(
            primary, failover,
            "view=1 failover must skip stalled primary at seq {seq}"
        );
        counts[primary] += 1;
    }
    assert_eq!(
        counts, stakes,
        "SWRR must match exact raw u64 stake proportions over 1,000 micro-batches"
    );

    // 2. Live HTTP `/peer` with `outside = true` and `auth_token = None` (zero shared bearer token!):
    //    Use a member-only query. FetchHandoffs is public even without a signature.
    //    The first member receives queries from the other six seats.
    let dir = tempfile::tempdir().unwrap();
    let rt = tokio::runtime::Runtime::new().unwrap();
    let cluster = generate_cluster_configs(&KeygenOptions {
        committee_size: 7,
        fault_bound: 2,
        max_seqs: 4,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        pool: false,
        ..KeygenOptions::new(dir.path().join("seven_seat_net"))
    })
    .unwrap();
    let manifest = cluster.manifest.clone();
    let committee_keys: Vec<SigningKey> = (0..7)
        .map(|i| {
            load_ed25519_signing_key(cluster.keys_dir.join(format!("committee-{i}.ed25519.key")))
                .unwrap()
        })
        .collect();
    let vault_addr = manifest.vault_address().unwrap();
    let mut member_cfg = RoleConfig::load(&cluster.committee[0]).unwrap();
    member_cfg.bind_addr = "127.0.0.1:0".into();
    member_cfg.auth_token = None;
    member_cfg.outside = true;
    member_cfg.wal_dir = dir.path().join("member0_wal");

    let daemon = rt
        .block_on(spawn_daemon_with_shutdown(member_cfg, manifest.clone()))
        .unwrap();
    let peer_url = format!("http://{}/peer", daemon.addr);
    let query = |from| {
        let msg = WireMsg::FetchAdmission {
            floor_hex: hex::encode([0; 50]),
            circuit_hex: hex::encode([0; 50]),
        };
        assert!(!peers::is_open(&msg));
        serde_json::to_vec(&json!({ "from": from, "msg": msg })).unwrap()
    };
    let body = query(PeerId::Committee(1));

    assert_eq!(
        http_req(
            "POST",
            &peer_url,
            &[("Content-Type", "application/json")],
            Some(&body)
        )
        .0,
        401,
        "missing auth refused"
    );
    assert_eq!(
        http_req(
            "POST",
            &peer_url,
            &[
                ("Content-Type", "application/json"),
                ("Authorization", "Bearer shared-secret-token")
            ],
            Some(&body),
        )
        .0,
        401,
        "shared bearer token refused when auth_token = None"
    );
    let stranger = SigningKey::from_bytes(&[0xEE; 32]);
    let bad_sig = peers::sign(
        &stranger,
        &vault_addr,
        PeerId::Committee(1),
        PeerId::Committee(0),
        &body,
    );
    assert_eq!(
        http_req(
            "POST",
            &peer_url,
            &[
                ("Content-Type", "application/json"),
                ("Authorization", &bad_sig)
            ],
            Some(&body)
        )
        .0,
        401,
        "foreign seat key refused"
    );

    // Every external seat key (seats 1..7) signs its own `/peer` request with zero shared bearer token.
    for seat_idx in 1..7usize {
        let from = PeerId::Committee(seat_idx as u32);
        let msg_body = query(from);
        let auth = peers::sign(
            &committee_keys[seat_idx],
            &vault_addr,
            from,
            PeerId::Committee(0),
            &msg_body,
        );
        let (st, resp) = http_req(
            "POST",
            &peer_url,
            &[
                ("Content-Type", "application/json"),
                ("Authorization", &auth),
            ],
            Some(&msg_body),
        );
        assert_eq!(
            st, 200,
            "external seat {seat_idx} signed /peer must succeed: {resp}"
        );
        // Replaying the exact signed Authorization header is rejected by `Heard`.
        let (replay_st, _) = http_req(
            "POST",
            &peer_url,
            &[
                ("Content-Type", "application/json"),
                ("Authorization", &auth),
            ],
            Some(&msg_body),
        );
        assert_eq!(replay_st, 409, "replayed /peer signature must be refused");
    }
    rt.block_on(daemon.shutdown());

    let roster_ed = AnchorRoster::from_ed25519_stakes(
        seat_kps
            .iter()
            .map(|(_, sk, stake)| (sk.verifying_key().to_bytes(), *stake)),
    );

    let mut wals: Vec<(Wal, ReplayState)> = (0..7)
        .map(|i| {
            let (w, recs) = Wal::open(dir.path().join(format!("seat_{i}.wal"))).unwrap();
            (w, ReplayState::from_records(&recs))
        })
        .collect();

    let seal0 = AnchorSeal {
        vault: vault_addr,
        log_seq: 0,
        inputs_root: [0xA1; 32],
        zoda_da_root: [0xB1; 32],
    };

    // Measure `< 150 ms` WAL-before-sign `SignsOnce` + `WitnessSeal::assemble_ed25519` + `verify`!
    let t0 = Instant::now();
    let mut votes0 = Vec::with_capacity(7);
    for i in 0..7 {
        let (wal, rep) = &mut wals[i];
        votes0.push(sign_anchor_ed25519_once(wal, rep, &seat_kps[i].1, i as u16, &seal0).unwrap());
    }
    let cert0 = WitnessSeal::assemble_ed25519(&seal0, &roster_ed, &votes0).unwrap();
    cert0.verify(&seal0, &roster_ed).unwrap();
    let anchor_ms = t0.elapsed();
    assert!(
        anchor_ms < Duration::from_millis(150),
        "7-seat WAL-before-sign ANCHOR assembly exceeded 150 ms: {anchor_ms:?}"
    );

    // Pick a sub-quorum subset summing <= 666 (`<= 2/3`).
    let mut by_stake_desc: Vec<usize> = (0..7).collect();
    by_stake_desc.sort_by(|&a, &b| stakes[b].cmp(&stakes[a]));
    let sub_idx = &by_stake_desc[..3]; // 310 + 210 + 140 = 660 <= 666
    let sub_votes: Vec<AnchorVote> = sub_idx.iter().map(|&i| votes0[i].clone()).collect();
    assert!(matches!(
        WitnessSeal::assemble_ed25519(&seal0, &roster_ed, &sub_votes),
        Err(AnchorError::InsufficientStake {
            signed_stake: 660,
            active_stake: 1000
        })
    ));

    let seal1_a = AnchorSeal {
        vault: vault_addr,
        log_seq: 1,
        inputs_root: [0xA2; 32],
        zoda_da_root: [0xB2; 32],
    };
    let seal1_b = AnchorSeal {
        zoda_da_root: [0xFF; 32],
        ..seal1_a
    };
    let honest_seat = by_stake_desc[1]; // stake 210
    {
        let (wal, rep) = &mut wals[honest_seat];
        let v_a = sign_anchor_ed25519_once(
            wal,
            rep,
            &seat_kps[honest_seat].1,
            honest_seat as u16,
            &seal1_a,
        )
        .unwrap();
        let v_a2 = sign_anchor_ed25519_once(
            wal,
            rep,
            &seat_kps[honest_seat].1,
            honest_seat as u16,
            &seal1_a,
        )
        .unwrap();
        assert_eq!(v_a, v_a2, "identical seal replay is idempotent");
        let err = sign_anchor_ed25519_once(
            wal,
            rep,
            &seat_kps[honest_seat].1,
            honest_seat as u16,
            &seal1_b,
        )
        .unwrap_err();
        assert!(
            err.contains("SignsOnce"),
            "honest seat must refuse conflicting seal: {err}"
        );
    }

    // Corrupt top seat (stake 310) bypasses WAL and signs both `seal1_a` and `seal1_b`!
    let corrupt = by_stake_desc[0];
    assert_eq!(stakes[corrupt], 310);
    let bad_sig_a = seat_kps[corrupt].1.sign(&seal1_a.to_bytes()).to_bytes();
    let bad_sig_b = seat_kps[corrupt].1.sign(&seal1_b.to_bytes()).to_bytes();
    let _evidence = DoubleSealEvidence::extract(
        seat_kps[corrupt].1.verifying_key().to_bytes(),
        (&seal1_a, &bad_sig_a),
        (&seal1_b, &bad_sig_b),
    )
    .expect("conflicting seals extract DoubleSealEvidence");

    // 5. Succinct `QAx` certificate verification over the 7 unequal-stake seats (`0` L1 signature bytes + tamper tooth).
    let qax_params = Params {
        epoch_slots: 1024,
        height: 4,
        ..qax::tiny()
    };
    let qax_kinds = Kinds { zero_bit: 0 };
    let mut qax_kps = Vec::with_capacity(7);
    let mut qax_trees = Vec::with_capacity(7);
    let mut qax_seats = Vec::with_capacity(7);
    for i in 0..7 {
        let mut sk = vec![0u8; qax_params.n];
        let mut seed = vec![0u8; qax_params.n];
        sk[0..2].copy_from_slice(&(i as u16 + 11).to_le_bytes());
        seed[0..2].copy_from_slice(&(i as u16 + 701).to_le_bytes());
        let kp = qax::KeyPair {
            params: qax_params,
            kinds: qax_kinds,
            sk,
            seed,
        };
        let (pub_key, tree) = kp.key_and_tree();
        qax_seats.push(AnchorSeat {
            seat: i as u16,
            stake: stakes[i],
            voter_ed25519: seat_kps[i].1.verifying_key().to_bytes(),
            qax_key: Some(pub_key),
        });
        qax_kps.push(kp);
        qax_trees.push(tree);
    }
    let qax_roster = AnchorRoster {
        seats: qax_seats,
        others: 0,
    };
    let qax_seal = AnchorSeal {
        vault: vault_addr,
        log_seq: 2,
        inputs_root: [0xC1; 32],
        zoda_da_root: [0xD1; 32],
    };
    let leaf = qax_params.leaf_of(qax_seal.log_seq, u64::from(QAX_ANCHOR_KIND));
    let mut qax_votes = Vec::new();
    for &i in &by_stake_desc[..4] {
        let (mut wal, recs) = Wal::open(dir.path().join(format!("qax_seat_{i}.wal"))).unwrap();
        let mut rep = ReplayState::from_records(&recs);
        let qk = qax_roster.seats[i].qax_key.as_ref().unwrap();
        let root = &qk[qax_params.n..];
        let path = qax::KeyPair::path_of(&qax_trees[i], leaf);
        let vote = sign_anchor_qax_once(
            &mut wal,
            &mut rep,
            &qax_kps[i],
            root,
            &path,
            i as u16,
            &qax_seal,
            QAX_DEFAULT_GRIND_BOUND,
        )
        .unwrap()
        .expect("QAx grind finds vote");
        qax_votes.push(vote);
    }
    let qax_cert =
        WitnessSeal::assemble_qax(&qax_seal, &qax_roster, qax_params, qax_kinds, &qax_votes)
            .unwrap();
    qax_cert.verify(&qax_seal, &qax_roster).unwrap();
    let bad_seal = AnchorSeal {
        inputs_root: [0xFE; 32],
        ..qax_seal
    };
    assert!(matches!(
        qax_cert.verify(&bad_seal, &qax_roster),
        Err(AnchorError::QAxStatementMismatch)
    ));
}

#[test]
fn direct_l1_unified_log_and_240_deposit_anti_dos_flood() {
    let dir = tempfile::tempdir().unwrap();
    let epoch_key_hash = l1_window_key_hash(&L1WindowKeys {
        seed: [0x55; 32],
        epoch: 0,
        threshold: 5,
        tickets_log2: 4,
        slabs_log2: 1,
        first_slab: 0,
        roots: (0..7u8).map(|i| [i + 1; 32]).collect(),
    });
    let cluster = cluster(dir.path(), epoch_key_hash, L1_WINDOW_LOG2_DEFAULT, [0x77; 32]);
    let l1 = open(&cluster);
    // Flood 240 refundable-rent deposits of 1,000 lamports each onto L1!
    for i in 0..240u64 {
        l1.deposit(1_000 + (i % 17), &solana_key(&[0x99; 32]), None)
            .unwrap();
    }
    let snap = l1.observe_vault().unwrap();
    assert!(
        snap.pending_deposits.len() >= 240,
        "expected >= 240 pending deposits, got {}",
        snap.pending_deposits.len()
    );

    let rt = tokio::runtime::Runtime::new().unwrap();
    let rpc_srv = LiteSvmRpcServer::spawn(&l1, "127.0.0.1:0").unwrap();
    let mut manifest = cluster.manifest.clone();
    manifest.l1_rpc_url = rpc_srv.url.clone();
    let mut seq_cfg = RoleConfig::load(&cluster.sequencer).unwrap();
    seq_cfg.bind_addr = "127.0.0.1:0".into();
    seq_cfg.wal_dir = dir.path().join("seq_flood_wal");
    seq_cfg.poll_interval_ms = 50;

    let before_runs = draft_runs_begun();
    let daemon = rt
        .block_on(spawn_daemon_with_shutdown(seq_cfg, manifest.clone()))
        .unwrap();
    let base = format!("http://{}", daemon.addr);

    // Poll `/status` and `/manifest` until the sequencer has seen the flood and begun its first draft over it, and then for 40 of its poll ticks more: how many deposits fit is searched for
    // once, and no tick may search again.
    const FIRST_DRAFT: Duration = Duration::from_secs(60);
    let begun = Instant::now();
    let mut saw_pending_240 = false;
    let mut drafted: Option<Instant> = None;
    while drafted.is_none_or(|t| t.elapsed() < Duration::from_secs(2)) {
        let t_req = Instant::now();
        let (st_status, body_status) = http_req("GET", &format!("{base}/status"), &[], None);
        let (st_manifest, body_manifest) = http_req("GET", &format!("{base}/manifest"), &[], None);
        let elapsed = t_req.elapsed();
        assert_eq!(
            st_status, 200,
            "/status must stay 200 OK under 240-deposit flood: {body_status}"
        );
        assert_eq!(
            st_manifest, 200,
            "/manifest must stay 200 OK under 240-deposit flood: {body_manifest}"
        );
        assert!(
            elapsed < Duration::from_millis(500),
            "/status + /manifest stalled for {elapsed:?}"
        );
        let v_status: Value = serde_json::from_str(&body_status).unwrap();
        let v_manifest: Value = serde_json::from_str(&body_manifest).unwrap();
        assert_eq!(
            v_manifest["ok"]["vault_address_hex"],
            manifest.vault_address_hex
        );
        assert_eq!(v_status["ok"]["role"], "sequencer");
        if v_status["ok"]["vault"]["deposits_waiting"]
            .as_u64()
            .unwrap_or(0)
            >= 240
        {
            saw_pending_240 = true;
            if draft_runs_begun() > before_runs {
                drafted.get_or_insert_with(Instant::now);
            }
        }
        assert!(
            drafted.is_some() || begun.elapsed() < FIRST_DRAFT,
            "no draft over the 240-deposit queue in {FIRST_DRAFT:?} (queue seen: {saw_pending_240}): {body_status}"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
    let runs_during_flood = draft_runs_begun() - before_runs;
    println!("{runs_during_flood} drafts begun over the 240-deposit queue, the first {:?} after the sequencer started", drafted.unwrap() - begun);
    rt.block_on(daemon.shutdown());
    drop(rpc_srv);

    assert!(
        saw_pending_240,
        "sequencer must observe the 240-deposit L1 queue"
    );
    assert!(
        (1..=10).contains(&runs_during_flood),
        "expected 1 to 10 Draft::new runs for the 240-deposit flood, got {runs_during_flood}"
    );
}

#[test]
fn confidential_flow_curve_ggm_s2_decider_settle_and_trampoline_exit() {
    // 1. Confidential `FlowCurveOrder` batch summation (`7` seats, `t = 5`, `4,096 B` `FlowBatchShare` -> `AggregateExcessDemand`,
    //    `0` individual orders decrypted!).
    let deal = FlowKeyDeal::deal_seeded([0x51; 32], 7, 5, 0, 0).unwrap();
    let venue_id = [0x33; 32];
    let collateral_per_lot = 100u64;
    let specs = [
        FlowOrderSpec {
            side: FlowSide::Buy,
            limit_tick: 64,
            lot_qty: 10,
        },
        FlowOrderSpec {
            side: FlowSide::Buy,
            limit_tick: 60,
            lot_qty: 15,
        },
        FlowOrderSpec {
            side: FlowSide::Buy,
            limit_tick: 55,
            lot_qty: 20,
        },
        FlowOrderSpec {
            side: FlowSide::Sell,
            limit_tick: 58,
            lot_qty: 12,
        },
        FlowOrderSpec {
            side: FlowSide::Sell,
            limit_tick: 62,
            lot_qty: 18,
        },
    ];
    let mut ciphertexts = Vec::with_capacity(specs.len());
    for (idx, &spec) in specs.iter().enumerate() {
        let payee = FlowPayee {
            money_owner: [0x10 + idx as u8; 32],
            goods_owner: [0x20 + idx as u8; 32],
            salt: [0x30 + idx as u8; 24],
        };
        let app_tag =
            flow_escrow_app_tag(&venue_id, &flow_terms(&spec, &payee), collateral_per_lot);
        let escrow = DrgPool5Note {
            asset_id: [0u8; 32],
            amount: spec.lot_qty * collateral_per_lot,
            owner_root: [0x40 + idx as u8; 32],
            app_tag,
            salt: [0x50 + idx as u8; 24],
        };
        let (ct, witness) = encrypt_flow_limit_order(
            &deal.epoch_key,
            venue_id,
            spec,
            collateral_per_lot,
            escrow,
            payee,
            &[0x60 + idx as u8; 32],
        )
        .unwrap();
        verify_flow_order_ntt_relation(&deal.epoch_key, &ct, &witness).unwrap();
        ciphertexts.push(ct);
    }
    let agg = try_sum_flow_batch(venue_id, &ciphertexts).unwrap();
    assert_eq!(agg.order_count, 5);
    let shares: Vec<_> = (0..5)
        .map(|s| {
            let sh = deal.seat_secrets[s].partial_decrypt(&agg, 0).unwrap();
            assert_eq!(FLOW_BATCH_SHARE_PAYLOAD_BYTES, 4_096);
            assert_eq!(sh.d_share.len() * 16, 4_096);
            sh
        })
        .collect();
    // `t - 1 = 4` shares MUST fail!
    assert!(matches!(
        reconstruct_excess_demand(&deal.epoch_key, &agg, 0, &shares[..4]),
        Err(FlowError::InsufficientQuorumWeight { got: 4, need: 5 })
    ));
    // Tampered share signature MUST fail!
    let mut tampered_shares = shares.clone();
    tampered_shares[0].d_share[0][0] ^= 1;
    assert!(matches!(
        reconstruct_excess_demand(&deal.epoch_key, &agg, 0, &tampered_shares),
        Err(FlowError::InvalidShareSignature(0))
    ));
    // 5 honest shares reconstruct ONLY the aggregate excess-demand curve (`0` individual orders decrypted).
    let demand = reconstruct_excess_demand(&deal.epoch_key, &agg, 0, &shares).unwrap();
    assert_eq!(demand.buy_demand_by_tick[60], 25); // 10 (tick 64) + 15 (tick 60)
    assert_eq!(demand.buy_demand_by_tick[55], 45); // 10 + 15 + 20
    assert_eq!(demand.sell_supply_by_tick[60], 12); // 12 (tick 58)
    assert_eq!(demand.sell_supply_by_tick[62], 30); // 12 (tick 58) + 18 (tick 62)
    assert_eq!(demand.clearable_volume_at(60), 12);
    assert_eq!(demand.buy_demand_by_tick.len(), FLOW_TICKS);

    // 2. `SingleUseTicketEnvelope` `S2` leave-out secrecy at `N = 27, t = 19` (`2,062 B` compact header) AND `N = 7, t = 5`:
    {
        let setup27 = Setup::new_single_use([0x27; 32], 27).unwrap();
        let masters27: Vec<GgmTicketMaster> = (0..27)
            .map(|i| GgmTicketMaster::from_seed(i, 1, [0x10 + i as u8; 32]))
            .collect();
        let trees27: Vec<TicketSlabTree> = masters27
            .iter()
            .map(|m| m.build_slab_tree(&setup27, 0, 4).unwrap())
            .collect();
        let roots27: Vec<_> = trees27.iter().map(TicketSlabTree::root).collect();
        let cols27: Vec<_> = trees27.iter().map(|t| t.open_column(0).unwrap()).collect();
        let u_keys_0 = verify_all_ticket_columns(&setup27, 1, 0, 0, 4, &roots27, &cols27).unwrap();
        let (env27, _) = seal_single_use_ticket(
            &setup27,
            1,
            0,
            0,
            19,
            &u_keys_0,
            None,
            b"order-27",
            &[0xAA; 32],
        )
        .unwrap();
        assert_eq!(SingleUseTicketEnvelope::header_bytes_for(27, 19), 2_062);
        assert_eq!(GGM_SHARED_C1_BYTES + 27 * GGM_COMPACT_WRAP_BYTES, 2_062);
        assert!(env27.ciphertext.len() <= MAX_DIRECT_SEAL_ENVELOPE);
    }

    let setup7 = Setup::new_single_use([0x07; 32], 7).unwrap();
    let mut masters7: Vec<GgmTicketMaster> = (0..7)
        .map(|i| GgmTicketMaster::from_seed(i, 1, [0x80 + i as u8; 32]))
        .collect();
    let trees7: Vec<TicketSlabTree> = masters7
        .iter()
        .map(|m| m.build_slab_tree(&setup7, 0, 4).unwrap())
        .collect();
    let roots7: Vec<_> = trees7.iter().map(TicketSlabTree::root).collect();
    let cols_t0: Vec<_> = trees7.iter().map(|t| t.open_column(0).unwrap()).collect();
    let cols_t1: Vec<_> = trees7.iter().map(|t| t.open_column(1).unwrap()).collect();
    let u_t0 = verify_all_ticket_columns(&setup7, 1, 0, 0, 4, &roots7, &cols_t0).unwrap();
    let u_t1 = verify_all_ticket_columns(&setup7, 1, 0, 1, 4, &roots7, &cols_t1).unwrap();
    let (env_included, _) = seal_single_use_ticket(
        &setup7,
        1,
        0,
        0,
        5,
        &u_t0,
        None,
        b"included-intent",
        &[0xBB; 32],
    )
    .unwrap();
    let (env_excluded, _) = seal_single_use_ticket(
        &setup7,
        1,
        0,
        1,
        5,
        &u_t1,
        None,
        b"excluded-secret",
        &[0xCC; 32],
    )
    .unwrap();

    // Honest seats (0..5) release & puncture ticket 0, and puncture excluded ticket 1 WITHOUT releasing!
    let mut rels_t0 = Vec::new();
    for m in &mut masters7[..5] {
        rels_t0.push(
            m.release_and_puncture(&setup7, 0, 0)
                .unwrap()
                .into_release(),
        );
        assert!(m.puncture_excluded(0, 1));
        assert!(matches!(
            m.release_and_puncture(&setup7, 0, 1),
            Err(GgmEnvelopeError::TicketAlreadyPunctured {
                slab_id: 0,
                ticket_j: 1
            })
        ));
    }
    let (_, opened_pt) =
        open_single_use_ticket(&setup7, 5, &u_t0, &env_included, &rels_t0).unwrap();
    assert_eq!(opened_pt, b"included-intent");
    // Corrupt seats (5, 6) only hold 2 < t=5 releases for excluded ticket 1 -> permanently sealed (`S2`)!
    let corrupt_rels: Vec<_> = masters7[5..7]
        .iter_mut()
        .map(|m| {
            m.release_and_puncture(&setup7, 0, 1)
                .unwrap()
                .into_release()
        })
        .collect();
    assert!(matches!(
        open_single_use_ticket(&setup7, 5, &u_t1, &env_excluded, &corrupt_rels),
        Err(GgmEnvelopeError::TooFewReleases { got: 2, need: 5 })
    ));

    // The arithmetic sample proves the receipt framing and transport. Its
    // circuit is confined to this embedded cluster.
    let dir = tempfile::tempdir().unwrap();
    let wseed = [0x55u8; 32];
    let wsetup = Setup::new_single_use(wseed, 7).unwrap();
    let clock0: solana_clock::Clock = litesvm::LiteSVM::new().get_sysvar();
    let first_slab = (l1_window_of_slot(clock0.slot, L1_WINDOW_LOG2_DEFAULT) >> 4) as u32;
    let mut wmasters: Vec<_> = (0..7).map(|i| GgmTicketMaster::from_seed(i, 0, [i as u8 + 1; 32])).collect();
    let wtrees: Vec<_> = wmasters.iter().map(|m| L1WindowSeatTree::build(&wsetup, m, 4, first_slab, 1).unwrap()).collect();
    let wkeys = L1WindowKeys {
        seed: wseed,
        epoch: 0,
        threshold: 5,
        tickets_log2: 4,
        slabs_log2: 1,
        first_slab,
        roots: wtrees.iter().map(L1WindowSeatTree::root).collect(),
    };
    let w_epoch = L1WindowEpoch::new(wkeys).unwrap();
    let (circuit, streams) = sample(9, 400);
    let plan = String::from_utf8(artifact("wired-9.plan")).unwrap();
    let size = plan
        .lines()
        .nth(2)
        .unwrap()
        .split_whitespace()
        .nth(3)
        .unwrap()
        .parse()
        .unwrap();
    let key = wired::Key::new(Plan::read(&plan).unwrap(), circuit).unwrap();
    let prove = |frame: &Frame| {
        let mut s = streams.clone();
        let words = frame.statement.to_words();
        for (i, &at) in key.circuit.statement.iter().enumerate() {
            s[0][at as usize] = words.get(i).copied().unwrap_or(0);
        }
        let (table, statement) = key.circuit.fill(&s).unwrap();
        [
            wired::statement_bytes(&statement),
            wired::prove(&key, &table, &statement),
        ]
        .concat()
    };
    let mut made = cluster(dir.path(), w_epoch.key_hash(), L1_WINDOW_LOG2_DEFAULT, key.name);
    // The vault's first committee: 28 seats of one stake each, held as the commitment of their table.
    let qax_params = Params { epoch_slots: 1024, height: 4, ..qax::tiny() };
    let qax_kinds = Kinds { zero_bit: 0 };
    let qax_signers: Vec<_> = (0..28).map(|i| SeatQAxSigner::from_seed(qax_params, qax_kinds, i, &[0x91; 32])).collect();
    let table = AnchorRoster::from_qax_stakes(qax_signers.iter().enumerate().map(|(i, s)| ([0xA0 + i as u8; 32], 1, s.pubkey.clone())));
    let handing_over = QAxCommittee::direct(table, qax_params, qax_kinds).unwrap();
    made.manifest.qax_roster_root_hex = hex::encode(handing_over.root());
    let m = &made.manifest;
    let l = open(&made);
    let vault = l.vault_address;
    let p = m.custody.as_ref().unwrap();
    let payer = load_solana_keypair(made.keys_dir.join("payer.key"))
        .unwrap()
        .pubkey()
        .to_bytes();
    let mint = m.dregg_mint().unwrap();
    let source = associated_token_address(&payer, &mint);
    let alice = m.finder_pubkey().unwrap();
    let dest = m.finder_tokens().unwrap();
    let reserve =
        Pubkey::find_program_address(&[v::RESERVE_V3_SEED, &vault, &mint], &l.program_id.into())
            .0
            .to_bytes();
    l.rpc.give_dregg(m, &payer, 5000).unwrap();
    let init = l.head().unwrap();
    assert_eq!(init.epoch_key_hash, w_epoch.key_hash());
    assert_eq!(data(&l, vault).len(), v::VAULT_V3_LEN);

    // Encrypt before the first entry even exists. It will land at index 2.
    let plaintext = b"l1-censorship-free-order";
    let w0 = l1_window_of_slot(init.slot, L1_WINDOW_LOG2_DEFAULT);
    let wcols: Vec<_> = (0..7).map(|i| wtrees[i].column(&wsetup, &wmasters[i], w0).unwrap()).collect();
    let seal_ticket = w_epoch.ticket(w0, &wcols).unwrap();
    let entry_header = l1_entry_header(&[0; 32], 0, &payer, &alice, v::INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
    let (payload, _) = seal_l1_window_ticket(&seal_ticket, &vault, &entry_header, plaintext, &[0xDD; 32]).unwrap();
    assert!((1233..=v::MAX_INBOX_V3_PAYLOAD).contains(&payload.len()));
    l.deposit(25_000_000, &solana_key(&alice), None).unwrap();
    l.enqueue(Kind::Deposit, alice, 2000, None, &[], Some((mint, source)))
        .unwrap();
    l.seal_envelope(0, &alice, &payload, None)
        .unwrap();
    let r = l.inbox_record(2).unwrap();
    assert_eq!(
        (r.kind, r.payload.as_slice()),
        (Kind::EpochEnvelope, payload.as_slice())
    );
    assert_eq!(tokens(&l, reserve), 2000);
    assert_eq!(tokens(&l, source), 3000);
    assert_eq!(l.head().unwrap().reserve, 25_000_000);
    let (_, finalized) = l.finalized_window_record(r.seq).unwrap();
    assert_eq!(finalized.payload, payload);
    assert_eq!(v::inbox_payload_hash_v3(&H, &r.payload), v::inbox_payload_hash_v3(&H, &finalized.payload));
    let (slab_id, ticket_j) = l1_window_slab_ticket(w0, 4).unwrap();
    let mut open_ticket = w_epoch.ticket(w0, &wcols).unwrap();
    for m in &mut wmasters[..5] {
        open_ticket.admit_release(&m.release_and_puncture(&wsetup, slab_id, ticket_j).unwrap().into_release()).unwrap();
    }
    match open_l1_window_ticket(&open_ticket, &vault, &entry_header, &finalized.payload).unwrap() {
        GgmTicketVerdict::Valid { plaintext: opened, .. } => assert_eq!(opened, plaintext),
        GgmTicketVerdict::Void => panic!("expected valid window ticket opening"),
    }

    stake_lifecycle(&l, &made);
    assert_eq!(tokens(&l, reserve), 2000);
    let from = [0x33; 32];
    let tramp = m.trampoline_program_id().unwrap().unwrap();
    let caller = Pubkey::find_program_address(&[v::CALLER_SEED, &vault, &from], &tramp.into()).0;
    let bob = Pubkey::new_from_array([0x52; 32]);
    l.airdrop(caller.as_array(), 2_000_000).unwrap();
    l.airdrop(bob.as_array(), 2_000_000).unwrap();
    let call = [
        &[0u8; 32][..],
        &[0, 2],
        caller.as_ref(),
        &[1],
        bob.as_ref(),
        &[1],
        &2u32.to_le_bytes(),
        &3_000_000u64.to_le_bytes(),
    ]
    .concat();
    let sol = ExitLeaf {
        mint: [0; 32],
        amount: 1_500_000,
        decimals: 0,
        recipient: alice,
        call_hash: [0; 32],
    };
    let exits = [
        sol,
        ExitLeaf {
            mint,
            amount: 400,
            decimals: 6,
            ..sol
        },
        ExitLeaf {
            recipient: caller.to_bytes(),
            amount: 4_000_000,
            call_hash: word_bytes(&v::call_digest(&from, &call)),
            ..sol
        },
    ];
    let rotation = Rotation {
        committee: [0x82; 32],
        epoch_key_hash: [0x83; 32],
    };
    // A statement hands over only by the certificate of the committee that the vault holds, on inputs that name the successor.
    let inputs = PublicPart { slot: 1, prices: [1, 1, 1000], rotation: Some(rotation), ..PublicPart::default() }.inputs();
    let seal = batch_seal(&vault, 0, &inputs).unwrap();
    let sealed_by = |count: usize| {
        let votes: Vec<_> = qax_signers
            .iter()
            .take(count)
            .enumerate()
            .map(|(i, s)| {
                let (mut wal, records) = Wal::open(dir.path().join(format!("handover-{i}.wal"))).unwrap();
                s.sign_once(&mut wal, &mut ReplayState::from_records(&records), i as u16, &seal).unwrap()
            })
            .collect();
        WitnessSeal::assemble_auto(&seal, handing_over.roster(), Some((qax_params, qax_kinds)), &votes)
    };
    // 18 of 28 are less than two thirds, 19 more.
    assert!(sealed_by(18).is_err());
    let wire = SealWire::of(&sealed_by(19).unwrap()).unwrap();
    let certified = handing_over.certify(&wire, &vault, 0, &inputs).unwrap();
    assert_eq!((certified.root(), certified.rotation()), (init.committee, Some(rotation)));
    let frame = l.settlement_frame([0x71; 32], &exits, 3, Some(&certified)).unwrap();
    assert_eq!(frame.rotation, Some(rotation));
    assert_eq!(frame.statement.proved_committee_root, init.committee);
    assert_eq!(frame.statement.consumed_inbox_chain, r.chain);
    l.warp_slots(1).unwrap();
    l.deposit(3_000_000, &solana_key(&alice), None).unwrap();
    let posted = l.inbox_record(3).unwrap().posted_slot;
    assert!(posted > frame.statement.l1_ref_slot);
    l.warp_slots(init.lag + 1).unwrap();
    assert_eq!(
        l.settlement_frame([0x71; 32], &exits, 3, None)
            .unwrap()
            .statement
            .l1_ref_slot,
        posted + init.lag - 1
    );
    let proof = prove(&frame);
    l.execute_action(&L1Action::SettleExternal {
        pair: None,
        frame,
        proof,
        state_size: size,
    })
    .unwrap();
    let head = l.head().unwrap();
    assert_eq!(
        (head.batch, head.consumed, head.total, head.last_ref),
        (1, 3, 4, frame.statement.l1_ref_slot)
    );
    assert!(l.close_consumed(3).is_err());
    // Atomic SETTLE + OP_CLOSE_CONSUMED_INBOX already closed consumed inbox entries 0..3
    // inside the SettleExternal transaction and refunded their rent.
    for i in 0..3 {
        assert!(l.inbox_record(i).is_err());
        assert!(l.close_consumed(i).is_err());
    }
    let unchanged = l.settlement_frame([0x72; 32], &[], 3, None).unwrap();
    assert_eq!(unchanged.statement.consumed_inbox_chain, [0; 32]);

    let before = l.balance(&alice).unwrap();
    l.claim_exit(0, &exits, 0, None).unwrap();
    assert_eq!(l.balance(&alice).unwrap(), before + sol.amount);
    assert!(l.claim_exit(0, &exits, 0, None).is_err());
    // This address already received the equivocation bounty.
    let before_tokens = tokens(&l, dest);
    l.claim_exit(0, &exits, 1, Some(dest)).unwrap();
    assert_eq!((tokens(&l, reserve), tokens(&l, dest) - before_tokens), (1600, 400));
    assert_eq!(l.unclaimed(0, 3).unwrap(), [2]);
    let metas = vec![
        AccountMeta::new(caller, false),
        AccountMeta::new(bob, false),
    ];
    l.invoke_exit(0, &exits, 2, &from, &call, [0; 32], metas)
        .unwrap();
    assert_eq!(l.balance(caller.as_array()).unwrap(), 3_000_000);
    assert_eq!(l.balance(bob.as_array()).unwrap(), 5_000_000);
    assert!(l.unclaimed(0, 3).unwrap().is_empty());

    // Leave the same reference slot and cursor in place until the deadline.
    // A committee settlement must refresh wind-out without postponing self-proposal.
    // Default-closed vault (`allow_forced_public_tx == false`) refuses native (`mint == [0; 32]`)
    // `Kind::Public` (`kind == 1`), even for a valid 1-signer legacy message, leaving `total` and
    // `tip` unchanged.
    let mut message = vec![1, 0, 0, 1];
    message.extend(payer);
    message.extend([0; 33]);
    let before_pub = l.head().unwrap();
    assert!(!before_pub.allow_forced_public_tx);
    assert!(!l.observe_vault().unwrap().allow_forced_public_tx);
    assert!(l.enqueue(Kind::Public, payer, 0, None, &message, None).is_err());
    let after_pub = l.head().unwrap();
    assert_eq!((after_pub.total, after_pub.tip), (before_pub.total, before_pub.tip));
    // Enqueue a deposit at index 4 so subsequent inbox indices stay aligned on this default-closed vault.
    l.enqueue(Kind::Deposit, payer, 0, None, b"deposit-4", None).unwrap();
    let order = flow_terms(
        &specs[0],
        &FlowPayee {
            money_owner: [0x10; 32],
            goods_owner: [0x20; 32],
            salt: [0x30; 24],
        },
    );
    l.enqueue(Kind::FlowOrder, alice, 0, None, &order, None)
        .unwrap();
    assert_eq!(l.inbox_record(5).unwrap().kind, Kind::FlowOrder);
    l.warp_slots(head.force).unwrap();
    let mut stalled = unchanged;
    stalled.statement.l1_ref_slot = head.last_ref;
    l.execute_action(&L1Action::SettleExternal {
        pair: None,
        frame: stalled,
        proof: prove(&stalled),
        state_size: size,
    })
    .unwrap();
    let waiting = l.head().unwrap();
    assert_eq!(waiting.last_settle, waiting.slot);
    assert_eq!(waiting.last_inbox_progress_slot, head.last_settle);
    assert!(!waiting.can_self_propose());
    l.warp_slots(1).unwrap();
    assert!(l.head().unwrap().can_self_propose());
    let bad = [&l.program_id[..], &[0, 0, 1]].concat();
    // The trampoline refuses the first target. The second reaches the System
    // program, which rejects its malformed instruction after the vault claim.
    let revert = [&[0; 32][..], &[0, 0, 0xff]].concat();
    let refused = [
        ExitLeaf { call_hash: word_bytes(&v::call_digest(&from, &bad)), ..sol },
        ExitLeaf { call_hash: word_bytes(&v::call_digest(&from, &revert)), ..sol },
    ];
    let forced = l
        .settlement_frame([0x73; 32], &refused, 6, None)
        .unwrap();
    assert_eq!(forced.statement.proved_committee_root, [0; 32]);
    let receipt = l.verify_external(&prove(&forced), size, false).unwrap();
    let other = load_solana_keypair(made.keys_dir.join("producer-2.key")).unwrap();
    let relayer = InMemoryLiteSvmL1::new(l.rpc.clone(), m, Some(other.into()), None).unwrap();
    relayer.execute_action(&L1Action::SettlePending).unwrap();
    assert!(relayer.settle_receipt(receipt, &forced).is_err());
    l.close_receipt(receipt).unwrap();
    let new = l.head().unwrap();
    assert_eq!(
        (
            new.batch,
            new.consumed,
            new.epoch,
            new.committee,
            new.epoch_key_hash
        ),
        (3, 6, 1, rotation.committee, rotation.epoch_key_hash)
    );
    let error = l
        .invoke_exit(forced.batch, &refused, 0, &from, &bad, l.program_id, vec![])
        .unwrap_err();
    assert!(error.contains("Custom(885)") || error.contains("0x375"), "{error}");
    assert_eq!(new.last_inbox_progress_slot, new.last_settle);
    let before = l.balance(&alice).unwrap();
    let error = l.invoke_exit(forced.batch, &refused, 1, &from, &revert, [0; 32], vec![]).unwrap_err();
    assert!(error.contains("InvalidInstructionData") || error.contains("invalid instruction data"), "{error}");
    assert_eq!(l.balance(&alice).unwrap(), before);
    assert_eq!(l.unclaimed(forced.batch, 2).unwrap(), [0, 1]);

    l.deposit(4_000_000, &solana_key(&alice), Some(alice))
        .unwrap();
    l.enqueue(Kind::Deposit, alice, 500, None, &[], Some((mint, source)))
        .unwrap();
    l.warp_slots(new.wind).unwrap();
    assert!(l.claim_exit(forced.batch, &refused, 1, None).is_err());
    assert!(l.reclaim(6, None).is_err());
    l.warp_slots(1).unwrap();
    let expired = l.head().unwrap();
    assert!(expired.can_wind_out() && expired.can_self_propose() && !expired.frozen);
    // Past the deadline the vault may still settle, so its call stays with the trampoline until somebody freezes it.
    assert!(l.claim_exit(forced.batch, &refused, 1, None).is_err());
    let before = l.balance(&alice).unwrap();
    l.reclaim(6, None).unwrap();
    assert!(l.balance(&alice).unwrap() >= before + 4_000_000);
    assert!(l.reclaim(6, None).is_err());
    l.reclaim(7, Some(source)).unwrap();
    assert_eq!((tokens(&l, reserve), tokens(&l, source)), (1600, 3000));
    assert!(l.head().unwrap().frozen);

    let before = l.balance(&alice).unwrap();
    l.claim_exit(forced.batch, &refused, 1, None).unwrap();
    assert_eq!(l.unclaimed(forced.batch, 2).unwrap(), [0]);
    assert!(l.claim_exit(forced.batch, &refused, 1, None).is_err());
    l.claim_exit(forced.batch, &refused, 0, None).unwrap();
    assert_eq!(l.balance(&alice).unwrap(), before + 2 * sol.amount);
    assert!(l.unclaimed(forced.batch, 2).unwrap().is_empty());

    // Escape uses a separate circuit. Inject only its checked output to test
    // the frozen custody instructions independently of that prover.
    for (i, mint, amount, decimals) in [(1u8, [0; 32], 1_000_000, 0), (2, mint, 250, 6)] {
        let escape = v::EscapeStatementV3 {
            instance_id: vault,
            frozen_state_root: new.state,
            escape_item_id: [i; 32],
            mint,
            recipient: alice,
            decimals,
            amount,
        };
        let at = [i + 0x90; 32];
        let receipt =
            escape.to_verified_receipt(&p.escape_circuit, &[0x99; 32], &[0x88; 32], &payer);
        l.rpc.put(&at, &p.decider, receipt.to_vec()).unwrap();
        let balance = || {
            if i == 1 {
                l.balance(&alice).unwrap()
            } else {
                tokens(&l, dest)
            }
        };
        let before = balance();
        l.escape_frozen(at, None).unwrap();
        assert_eq!(balance(), before + amount);
        assert!(l.escape_frozen(at, None).is_err());
        assert_eq!(balance(), before + amount);
    }
    assert_eq!(tokens(&l, reserve), 1350);

    // An explicitly opted-in vault (`allow_forced_public_tx: true`, set at creation) surfaces the
    // bit in both `head()` and `observe_vault()`, still rejects malformed native `Kind::Public`
    // messages, and accepts a valid 1-signer legacy `Kind::Public` call.
    {
        let opt_dir = tempfile::tempdir().unwrap();
        let mut opt_made = cluster(opt_dir.path(), w_epoch.key_hash(), L1_WINDOW_LOG2_DEFAULT, key.name);
        opt_made.manifest.custody.as_mut().unwrap().allow_forced_public_tx = true;
        let opt_l = open(&opt_made);
        let opt_payer = load_solana_keypair(opt_made.keys_dir.join("payer.key"))
            .unwrap()
            .pubkey()
            .to_bytes();
        let opt_alice = opt_made.manifest.finder_pubkey().unwrap();
        assert!(opt_l.head().unwrap().allow_forced_public_tx);
        assert!(opt_l.observe_vault().unwrap().allow_forced_public_tx);
        let mut opt_msg = vec![1, 0, 0, 1];
        opt_msg.extend(opt_payer);
        opt_msg.extend([0; 33]);
        assert!(opt_l.enqueue(Kind::Public, opt_payer, 0, None, b"public", None).is_err());
        assert!(opt_l.enqueue(Kind::Public, opt_alice, 0, None, &opt_msg, None).is_err());
        let mut wrong_signer = opt_msg.clone();
        wrong_signer[4] ^= 1;
        assert!(opt_l.enqueue(Kind::Public, opt_payer, 0, None, &wrong_signer, None).is_err());
        let mut two_signers = opt_msg.clone();
        two_signers[0] = 2;
        assert!(opt_l.enqueue(Kind::Public, opt_payer, 0, None, &two_signers, None).is_err());
        let mut versioned = opt_msg.clone();
        versioned[0] = 0x80;
        assert!(opt_l.enqueue(Kind::Public, opt_payer, 0, None, &versioned, None).is_err());
        let mut too_many_keys = opt_msg.clone();
        too_many_keys[3] = 128;
        assert!(opt_l.enqueue(Kind::Public, opt_payer, 0, None, &too_many_keys, None).is_err());
        assert_eq!(opt_l.head().unwrap().total, 0);
        opt_l.enqueue(Kind::Public, opt_payer, 0, None, &opt_msg, None).unwrap();
        assert_eq!(opt_l.head().unwrap().total, 1);
    }
}
