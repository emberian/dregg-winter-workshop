// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consensus, voting, and roster soundness boundary checks driven through public
//! `NodeCore` wire messages and `Seats::schedule_roster`.

use std::collections::VecDeque;

use dsig_solana_wire::samasika::Tip;
use ed25519_dalek::SigningKey;
use panzk_zkvm::solana_squared::blind_seq::{BlindBatch, Phase, StandSnapshot};
use panzk_zkvm::solana_squared::step::{Keys, wide};
use solana_squared_runtime::book::{DeskState, Env, PublicPart};
use solana_squared_runtime::cli::{GeneratedCluster, KeygenOptions, generate_cluster_configs};
use solana_squared_runtime::config::{NetworkManifest, RoleConfig, decode_hex_exact};
use solana_squared_runtime::core::{Block, BroadcastTarget, Checks, NodeCore, NodeEffect, NodeIn, execute_prover_job};
use solana_squared_runtime::l1::{BridgeHandoffWire, EpochTable, L1VaultSnapshot, Stake, Voter, execution_name, table_of};
use solana_squared_runtime::seats::Holder;
use solana_squared_runtime::wal::{Wal, WalRecord};
use solana_squared_runtime::wire::{
    MempoolAction, PeerId, ProverJob, RpcRequest, WireMsg, decode_blind_cert, encode_availability,
    encode_blind_batch,
};

const BOND: u64 = 1_000_000_000_000;

fn flip_first_hex_byte(s: &str) -> String {
    let mut b = hex::decode(s).expect("valid hex");
    assert!(!b.is_empty());
    b[0] ^= 0x01;
    hex::encode(b)
}

fn synthetic_l1_snapshot(manifest: &NetworkManifest, slot: u64, genesis: u64, slot_len: u64) -> L1VaultSnapshot {
    let handoff = manifest.handoff().unwrap();
    let state = manifest.genesis_ledger().unwrap().commitment().to_vec();
    let (stakers, tables, voters, table_root, staked) = if let Some(prods) = manifest.producers.as_ref() {
        let mut stakers = Vec::new();
        for (i, p) in prods.list.iter().enumerate() {
            let key: [u8; 32] = decode_hex_exact("ed25519", &p.ed25519_pubkey_hex).unwrap();
            let vrf_bytes: [u8; 32] = decode_hex_exact("vrf", &p.vrf_pubkey_hex).unwrap();
            let vrf: [u64; 4] = std::array::from_fn(|k| u64::from_le_bytes(vrf_bytes[8 * k..8 * k + 8].try_into().unwrap()));
            stakers.push(Stake {
                key,
                vrf,
                bonded: p.stake,
                place: i as u32,
            });
        }
        let table = table_of(&stakers);
        let total: u64 = stakers.iter().map(|s| s.bonded).sum();
        let table_root: [u8; 32] = wide(&table.root())[..32].try_into().unwrap();
        let tables = vec![EpochTable { epoch: 0, root: table.root(), total, left: total }];
        let voters = stakers.iter().map(|s| Voter { key: s.key, weights: vec![(0, s.bonded)] }).collect();
        (stakers, tables, voters, table_root, total)
    } else {
        (vec![], vec![], vec![], [0; 32], 0)
    };
    L1VaultSnapshot {
        slot,
        vault_lamports: 50_000_000,
        rent_exempt_minimum: 2_000_000,
        roster: BridgeHandoffWire::from_handoff(&handoff),
        state,
        trail: [0; 32],
        seq: 0,
        settled: vec![],
        deposits_total_count: 0,
        inbox: 0,
        inbox_chain: [0; 32],
        lease_slots: 100,
        log_seq: 0,
        genesis,
        slot_len,
        tip_hex: hex::encode(Tip::GENESIS.to_bytes()),
        density: 0,
        min_bond: BOND,
        staked,
        stakers,
        tables,
        stood: vec![],
        voters,
        certified: None,
        staker: [0; 32],
        table_root,
        bonded: 0,
        unbonding: 0,
        release_slot: 0,
        convicted: false,
        wind_slots: 100,
        window: 0,
        allow_forced_public_tx: false,
        last_settled_slot: genesis,
        last_inbox_progress_slot: genesis,
        last_ref: 0,
        force_slots: 0,
        final_slot: 0,
        final_total: 0,
        vault_epoch: 0,
        frozen: false,
        reclaimed: 0,
        escaped: 0,
        execution: execution_name(manifest).unwrap(),
        dregg_supply: 0,
        finder_dregg: 0,
        pending_deposits: vec![],
    }
}

/// A committee member must refuse a `ProposeBlind` message whose `public_hex` digest does not match
/// `batch.public`, while accepting and prevoting when `public_hex` matches.
#[test]
fn committee_refuses_proposal_with_mismatched_public_part() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 4,
        max_rounds: 4,
        tickets: 0,
        ticket_bits: 0,
        pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
    let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();

    let lane = node.committee().lane(0, 0);
    let pub_committed = PublicPart { slot: 7, ..PublicPart::default() }.to_bytes();
    let pub_different = PublicPart { slot: 8, ..PublicPart::default() }.to_bytes();
    assert_ne!(PublicPart::digest(&pub_committed), PublicPart::digest(&pub_different));

    let (batch, avail) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], PublicPart::digest(&pub_committed)).unwrap();
    let make_msg = |public: &[u8]| WireMsg::ProposeBlind {
        lane_hex: hex::encode(lane.bytes()),
        batch_wire_hex: hex::encode(encode_blind_batch(&batch)),
        availability_wire_hex: hex::encode(encode_availability(&avail)),
        valid_polka_hex: None,
        public_hex: Some(public.to_vec().into()),
    };

    let err = node.handle(NodeIn::Net { from: PeerId::Sequencer, msg: make_msg(&pub_different) }).unwrap_err();
    assert!(err.contains("not the public part that the batch names"), "unexpected error: {err}");

    let out = node.handle(NodeIn::Net { from: PeerId::Sequencer, msg: make_msg(&pub_committed) }).unwrap();
    assert!(
        matches!(&out[..], [NodeEffect::Send { to: PeerId::Sequencer, msg: WireMsg::CastVote { .. } }]),
        "matching public part must emit CastVote: {out:?}"
    );
}

/// The sequencer must reject a committee vote attributed to a different member than the sender peer,
/// and must reject header signature replies with a mismatched sender, a bad header signature, or a
/// bad post-state (`after`) signature while accepting genuine replies.
#[test]
fn sequencer_refuses_spoofed_vote_sender_and_forged_header_signatures() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        provers: 1,
        max_seqs: 4,
        max_rounds: 2,
        tickets: 0,
        ticket_bits: 0,
        pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();

    let seq_cfg = RoleConfig { wal_dir: dir.path().join("wal-seq"), ..RoleConfig::load(&made.sequencer).unwrap() };
    let mut seq = NodeCore::open(&seq_cfg, &made.manifest).unwrap();
    let mut com: Vec<NodeCore> = (0..4)
        .map(|i| {
            let cfg = RoleConfig { wal_dir: dir.path().join(format!("wal-c{i}")), ..RoleConfig::load(&made.committee[i]).unwrap() };
            NodeCore::open(&cfg, &made.manifest).unwrap()
        })
        .collect();
    let prover_cfg = RoleConfig { wal_dir: dir.path().join("wal-p0"), ..RoleConfig::load(&made.provers[0]).unwrap() };
    let mut prover = NodeCore::open(&prover_cfg, &made.manifest).unwrap();

    let l1 = synthetic_l1_snapshot(&made.manifest, 10, 1, 1);
    seq.handle(NodeIn::L1Observed(l1.clone())).unwrap();
    prover.handle(NodeIn::L1Observed(l1.clone())).unwrap();
    for m in &mut com {
        m.handle(NodeIn::L1Observed(l1.clone())).unwrap();
    }

    let action = MempoolAction::CreateAccount {
        vk: Keys::new([0x41; 32]).vk(),
        commitment: [7, 0, 0, 0],
        number: 0,
        signer_pubkey_hex: None,
    };
    let mut q: VecDeque<(PeerId, PeerId, WireMsg)> = VecDeque::new();
    let mut checks: VecDeque<(PeerId, u64, Checks)> = VecDeque::new();
    let mut prover_jobs: VecDeque<ProverJob> = VecDeque::new();
    let enqueue = |from: PeerId, effects: Vec<NodeEffect>, q: &mut VecDeque<(PeerId, PeerId, WireMsg)>, checks: &mut VecDeque<(PeerId, u64, Checks)>, prover_jobs: &mut VecDeque<ProverJob>| {
        for e in effects {
            match e {
                NodeEffect::Send { to, msg } => q.push_back((from, to, msg)),
                NodeEffect::Broadcast { target: BroadcastTarget::AllCommittee, msg } => {
                    for i in 0..4u32 {
                        q.push_back((from, PeerId::Committee(i), msg.clone()));
                    }
                }
                NodeEffect::Broadcast { target: BroadcastTarget::AllProvers, msg } => {
                    q.push_back((from, PeerId::Prover(0), msg));
                }
                NodeEffect::Check { id, jobs } => checks.push_back((from, id, jobs)),
                NodeEffect::RunProverJob(job) => prover_jobs.push_back(job),
                _ => {}
            }
        }
    };

    let eff = seq.handle(NodeIn::ClientRpc { req_id: 1, req: RpcRequest::SubmitAction { action } }).unwrap();
    enqueue(PeerId::Sequencer, eff, &mut q, &mut checks, &mut prover_jobs);
    let mut now_ms = 0u64;
    let mut l1_slot = 10u64;
    for _ in 1..=10u64 {
        now_ms += 1_000;
        l1_slot += 1;
        let eff = seq.handle(NodeIn::Tick { now_ms, l1_slot }).unwrap();
        let had_propose = eff.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::ProposeBlind { .. }, .. }));
        enqueue(PeerId::Sequencer, eff, &mut q, &mut checks, &mut prover_jobs);
        if had_propose {
            break;
        }
    }

    let mut tested_spoofed_vote = false;
    let mut tested_forged_header_sig = false;

    for _ in 0..400 {
        while let Some((who, id, jobs)) = checks.pop_front() {
            jobs.run();
            let eff = match who {
                PeerId::Sequencer => seq.handle(NodeIn::Checked { id }).unwrap(),
                PeerId::Committee(i) => com[i as usize].handle(NodeIn::Checked { id }).unwrap(),
                PeerId::Prover(0) => prover.handle(NodeIn::Checked { id }).unwrap(),
                _ => vec![],
            };
            enqueue(who, eff, &mut q, &mut checks, &mut prover_jobs);
        }
        while let Some(job) = prover_jobs.pop_front() {
            let out = execute_prover_job(&job, made.manifest.bin_profile(), 0, false).unwrap();
            let eff = prover.handle(NodeIn::ProverCompleted(out)).unwrap();
            enqueue(PeerId::Prover(0), eff, &mut q, &mut checks, &mut prover_jobs);
        }
        let Some((from, to, msg)) = q.pop_front() else {
            now_ms += 1_000;
            l1_slot += 1;
            let eff = seq.handle(NodeIn::Tick { now_ms, l1_slot }).unwrap();
            enqueue(PeerId::Sequencer, eff, &mut q, &mut checks, &mut prover_jobs);
            let peff = prover.handle(NodeIn::Tick { now_ms, l1_slot }).unwrap();
            enqueue(PeerId::Prover(0), peff, &mut q, &mut checks, &mut prover_jobs);
            for i in 0..4 {
                let eff = com[i].handle(NodeIn::Tick { now_ms, l1_slot }).unwrap();
                enqueue(PeerId::Committee(i as u32), eff, &mut q, &mut checks, &mut prover_jobs);
            }
            if q.is_empty() && checks.is_empty() && prover_jobs.is_empty() {
                break;
            }
            continue;
        };
        if to == PeerId::Sequencer {
            if !tested_spoofed_vote && matches!(&msg, WireMsg::CastVote { .. }) {
                let PeerId::Committee(idx) = from else { panic!("expected committee sender, got {from:?}") };
                let other = PeerId::Committee((idx + 1) % 4);
                let err_other = seq.handle(NodeIn::Net { from: other, msg: msg.clone() }).unwrap_err();
                assert!(err_other.contains("a vote of another member"), "unexpected vote spoof error: {err_other}");
                let err_lc = seq.handle(NodeIn::Net { from: PeerId::LightClient(0), msg: msg.clone() }).unwrap_err();
                assert!(err_lc.contains("a vote of another member"), "unexpected non-committee vote error: {err_lc}");
                tested_spoofed_vote = true;
            }
            if !tested_forged_header_sig
                && let WireMsg::HeaderSignatureReply { member, seq: bseq, header_bytes_hex, signature_hex, after_signature_hex, settlement_signature_hex } = &msg
            {
                let bad_after = WireMsg::HeaderSignatureReply {
                    member: *member,
                    seq: *bseq,
                    header_bytes_hex: header_bytes_hex.clone(),
                    signature_hex: signature_hex.clone(),
                    after_signature_hex: flip_first_hex_byte(after_signature_hex),
                    settlement_signature_hex: settlement_signature_hex.clone(),
                };
                let e1 = seq.handle(NodeIn::Net { from, msg: bad_after }).unwrap_err();
                assert!(e1.contains("not the member's signatures"), "bad after sig must fail: {e1}");

                let bad_hdr = WireMsg::HeaderSignatureReply {
                    member: *member,
                    seq: *bseq,
                    header_bytes_hex: header_bytes_hex.clone(),
                    signature_hex: flip_first_hex_byte(signature_hex),
                    after_signature_hex: after_signature_hex.clone(),
                    settlement_signature_hex: settlement_signature_hex.clone(),
                };
                let e2 = seq.handle(NodeIn::Net { from, msg: bad_hdr }).unwrap_err();
                assert!(e2.contains("not the member's signatures"), "bad header sig must fail: {e2}");

                let wrong_sender = PeerId::Committee((*member + 1) % 4);
                let e3 = seq.handle(NodeIn::Net { from: wrong_sender, msg: msg.clone() }).unwrap_err();
                assert!(e3.contains("not the member's signatures"), "wrong sender must fail: {e3}");

                tested_forged_header_sig = true;
            }
            let eff = seq.handle(NodeIn::Net { from, msg }).unwrap();
            enqueue(PeerId::Sequencer, eff, &mut q, &mut checks, &mut prover_jobs);
        } else if let PeerId::Committee(i) = to {
            let eff = com[i as usize].handle(NodeIn::Net { from, msg }).unwrap();
            enqueue(to, eff, &mut q, &mut checks, &mut prover_jobs);
        } else if to == PeerId::Prover(0) {
            let eff = prover.handle(NodeIn::Net { from, msg }).unwrap();
            enqueue(to, eff, &mut q, &mut checks, &mut prover_jobs);
        }
        if tested_spoofed_vote && tested_forged_header_sig {
            break;
        }
    }

    assert!(tested_spoofed_vote, "never intercepted CastVote during batch 0");
    assert!(tested_forged_header_sig, "never intercepted HeaderSignatureReply during batch 0");
}

/// `Seats::schedule_roster` must enforce both strict BFT quorum (`quorum > 2 * fault_bound` for
/// `n >= 4`, refusing `n = 4, f = 2, q = 4`) and strict `> 2/3` active stake (`80/120` refused,
/// `80/119` accepted).
#[test]
fn schedule_roster_refuses_unsound_quorum_and_insufficient_active_stake() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        max_seqs: 4,
        max_rounds: 1,
        tickets: 0,
        ticket_bits: 0,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &made.manifest;
    let env = Env::new(m, None, &made.keys_dir).unwrap();
    let mut state = DeskState::genesis(&env, m).unwrap();

    let hs4: Vec<Holder> = (0..4u8)
        .map(|i| {
            let sk = SigningKey::from_bytes(&[0x50 + i; 32]);
            Holder { key: sk.verifying_key().to_bytes(), endpoint: format!("https://seat-{i}.example") }
        })
        .collect();

    // n=4, f=2 gives two_thirds_rule(4, 2) = 4: quorum <= n (4 <= 4) and n + f < 2*q (6 < 8) both
    // pass, so only `quorum <= 2 * fault_bound` (4 <= 4) refuses this unsound roster.
    let err_bft = state.seats.schedule_roster(&env, 0, hs4.clone(), 2, vec![], 0).unwrap_err();
    assert!(err_bft.contains("unsound committee numbers (4, 2, 4)"), "unexpected BFT error: {err_bft}");

    // Single-variable positive control for BFT soundness: on a fresh DeskState at argument 0,
    // changing only fault_bound from 2 to 1 yields sound equal-weight (4, 1, 3) -> accepted.
    let mut fresh_state = DeskState::genesis(&env, m).unwrap();
    let ok_eq = fresh_state.seats.schedule_roster(&env, 0, hs4.clone(), 1, vec![], 0).unwrap();
    assert_eq!((ok_eq.epoch, ok_eq.committee_size, ok_eq.fault_bound, ok_eq.quorum), (2, 4, 1, 3));

    // Exact 2/3 active stake boundary: 80 active + 40 passive = 120 total -> refused.
    let stakes4 = vec![20, 20, 20, 20];
    let err_stake = state.seats.schedule_roster(&env, 0, hs4.clone(), 1, stakes4.clone(), 40).unwrap_err();
    assert!(err_stake.contains("at most two thirds"), "unexpected stake error: {err_stake}");

    // Single-variable positive control for active stake: changing only passive stake from 40 to 39
    // (80 / 119 > 2/3) with sound (4, 1, 3) numbers -> accepted.
    let ok_staked = state.seats.schedule_roster(&env, 0, hs4, 1, stakes4, 39).unwrap();
    assert_eq!((ok_staked.epoch, ok_staked.committee_size, ok_staked.fault_bound, ok_staked.quorum), (2, 4, 1, 3));
}

struct TwoGearBatch0 {
    _dir: tempfile::TempDir,
    made: GeneratedCluster,
    l1: L1VaultSnapshot,
    propose: WireMsg,
    polka_cert_hex: String,
    lock_cert_hex: String,
    block_hex: String,
}

/// Drive a two-gear cluster (0 VRF slot proofs, 0 LiteSVM) through batch 0 to capture
/// `(propose_block_msg, prevote_polka_cert_hex, precommit_lock_cert_hex, block_hex)` for the
/// exact same seq-0 block and round.
fn drive_two_gear_batch0() -> TwoGearBatch0 {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        two_gear: true,
        producers: vec![30, 25, 20, 15, 10],
        seats: 16,
        max_seqs: 8,
        max_rounds: 4,
        tickets: 0,
        ticket_bits: 0,
        pool: false,
        slot_len: 1,
        lease_slots: 100,
        wind_slots: 100,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let l1 = synthetic_l1_snapshot(&made.manifest, 105, 100, 1);

    let mut prods: Vec<NodeCore> = (0..made.producers.len())
        .map(|i| {
            let cfg = RoleConfig { wal_dir: dir.path().join(format!("p{i}")), poll_interval_ms: 50, round_timeout_ms: 1_200, ..RoleConfig::load(&made.producers[i]).unwrap() };
            let mut n = NodeCore::open(&cfg, &made.manifest).unwrap();
            n.handle(NodeIn::L1Observed(l1.clone())).unwrap();
            n
        })
        .collect();
    let mut coms: Vec<NodeCore> = (0..made.committee.len())
        .map(|i| {
            let cfg = RoleConfig { wal_dir: dir.path().join(format!("c{i}")), poll_interval_ms: 50, round_timeout_ms: 1_200, ..RoleConfig::load(&made.committee[i]).unwrap() };
            let mut n = NodeCore::open(&cfg, &made.manifest).unwrap();
            n.handle(NodeIn::L1Observed(l1.clone())).unwrap();
            n
        })
        .collect();

    let action = MempoolAction::CreateAccount {
        vk: Keys::new([0x55; 32]).vk(),
        commitment: [7, 0, 0, 0],
        number: 0,
        signer_pubkey_hex: None,
    };
    let mut q: VecDeque<(PeerId, PeerId, WireMsg)> = VecDeque::new();
    let np = prods.len() as u32;
    let nc = coms.len() as u32;
    let enqueue = |from: PeerId, effects: Vec<NodeEffect>, q: &mut VecDeque<(PeerId, PeerId, WireMsg)>| {
        for e in effects {
            match e {
                NodeEffect::Send { to, msg } => q.push_back((from, to, msg)),
                NodeEffect::Broadcast { target: BroadcastTarget::AllCommittee, msg } => {
                    for i in 0..nc {
                        q.push_back((from, PeerId::Committee(i), msg.clone()));
                    }
                }
                NodeEffect::Broadcast { target: BroadcastTarget::AllProducers, msg } => {
                    for i in 0..np {
                        q.push_back((from, PeerId::Producer(i), msg.clone()));
                    }
                }
                _ => {}
            }
        }
    };

    for i in 0..prods.len() {
        let eff = prods[i].handle(NodeIn::ClientRpc { req_id: 1, req: RpcRequest::SubmitAction { action: action.clone() } }).unwrap();
        enqueue(PeerId::Producer(i as u32), eff, &mut q);
    }

    let mut propose: Option<(WireMsg, u64)> = None;
    let mut polka_cert_hex: Option<String> = None;
    let mut lock_pair: Option<(String, String)> = None;

    for tick in 1..=60u64 {
        let now_ms = tick * 200;
        let l1_slot = 105 + tick;
        for i in 0..prods.len() {
            let eff = prods[i].handle(NodeIn::Tick { now_ms, l1_slot }).unwrap();
            enqueue(PeerId::Producer(i as u32), eff, &mut q);
        }
        for i in 0..coms.len() {
            let eff = coms[i].handle(NodeIn::Tick { now_ms, l1_slot }).unwrap();
            enqueue(PeerId::Committee(i as u32), eff, &mut q);
        }
        while let Some((from, to, msg)) = q.pop_front() {
            if propose.is_none()
                && let WireMsg::ProposeBlock { number: 0, round, .. } = &msg
            {
                propose = Some((msg.clone(), *round));
            }
            if polka_cert_hex.is_none()
                && let WireMsg::PolkaReached { polka_cert_hex: h } = &msg
            {
                polka_cert_hex = Some(h.clone());
            }
            if lock_pair.is_none()
                && let WireMsg::LockedBlock { lock_cert_hex: lc, block_hex: bh, .. } = &msg
            {
                lock_pair = Some((lc.clone(), bh.clone()));
            }
            match to {
                PeerId::Producer(i) if (i as usize) < prods.len() => {
                    if let Ok(eff) = prods[i as usize].handle(NodeIn::Net { from, msg }) {
                        enqueue(to, eff, &mut q);
                    }
                }
                PeerId::Committee(i) if (i as usize) < coms.len() => {
                    if let Ok(eff) = coms[i as usize].handle(NodeIn::Net { from, msg }) {
                        enqueue(to, eff, &mut q);
                    }
                }
                _ => {}
            }
        }
        if propose.is_some() && polka_cert_hex.is_some() && lock_pair.is_some() {
            break;
        }
    }

    let (propose, propose_round) = propose.expect("two-gear cluster must emit ProposeBlock for seq 0");
    let polka_cert_hex = polka_cert_hex.expect("two-gear cluster must emit PolkaReached for seq 0");
    let (lock_cert_hex, block_hex) = lock_pair.expect("two-gear cluster must emit LockedBlock for seq 0");
    // Verify that the captured ProposeBlock, polka certificate, lock certificate, and block all
    // refer to the exact same seq-0 block and round (never mismatched across a view timeout).
    let blk = Block::from_bytes(&hex::decode(&block_hex).unwrap()).unwrap();
    let polka = decode_blind_cert(&hex::decode(&polka_cert_hex).unwrap()).unwrap();
    let lock = decode_blind_cert(&hex::decode(&lock_cert_hex).unwrap()).unwrap();
    if let WireMsg::ProposeBlock { block_hex: prop_bh, .. } = &propose {
        assert_eq!(prop_bh, &block_hex);
    } else {
        panic!("expected ProposeBlock");
    }
    assert_eq!(polka.ballot.phase, Phase::Prevote);
    assert_eq!(lock.ballot.phase, Phase::Precommit);
    assert_eq!((polka.ballot.lane.seq, lock.ballot.lane.seq), (0, 0));
    assert_eq!((polka.ballot.batch, lock.ballot.batch), (blk.batch, blk.batch));
    assert_eq!(propose_round, polka.ballot.lane.round);
    assert_eq!(polka.ballot.lane.round, lock.ballot.lane.round);
    TwoGearBatch0 { _dir: dir, made, l1, propose, polka_cert_hex, lock_cert_hex, block_hex }
}

/// `Chain::lock_by` (invoked through `WireMsg::LockedBlock`) must reject a quorum `Phase::Prevote`
/// certificate disguised as a block lock, leaving `locked() == 0`, while accepting the genuine
/// `Phase::Precommit` lock certificate.
#[test]
fn chain_refuses_prevote_certificate_as_block_lock() {
    let batch0 = drive_two_gear_batch0();
    let fresh_dir = tempfile::tempdir().unwrap();
    let cfg = RoleConfig { wal_dir: fresh_dir.path().join("obs"), ..RoleConfig::load(&batch0.made.producers[0]).unwrap() };
    let mut node = NodeCore::open(&cfg, &batch0.made.manifest).unwrap();
    node.handle(NodeIn::L1Observed(batch0.l1.clone())).unwrap();
    node.handle(NodeIn::Tick { now_ms: 200, l1_slot: 106 }).unwrap();

    // Deliver the block and its body first so `lock_by` sees the block in the chain (not `Apart`).
    node.handle(NodeIn::Net { from: PeerId::Producer(0), msg: batch0.propose.clone() }).unwrap();
    assert_eq!(node.chain().unwrap().locked(), 0);

    // Valid quorum Prevote (polka) certificate sent as a LockedBlock must be refused with "not a lock".
    let forged_lock = WireMsg::LockedBlock {
        lock_cert_hex: batch0.polka_cert_hex.clone(),
        block_hex: batch0.block_hex.clone(),
        body: None,
    };
    let err = node.handle(NodeIn::Net { from: PeerId::Producer(0), msg: forged_lock }).unwrap_err();
    assert!(err.contains("not a lock"), "Prevote cert must be rejected as lock: {err}");
    assert_eq!(node.chain().unwrap().locked(), 0, "Prevote cert must not advance locked height");

    // Genuine quorum Precommit certificate locks the block cleanly.
    let genuine_lock = WireMsg::LockedBlock {
        lock_cert_hex: batch0.lock_cert_hex.clone(),
        block_hex: batch0.block_hex.clone(),
        body: None,
    };
    node.handle(NodeIn::Net { from: PeerId::Producer(0), msg: genuine_lock }).unwrap();
    assert_eq!(node.chain().unwrap().locked(), 1);
}

/// A committee member recovering from its durable WAL must refuse to cast a conflicting Prevote
/// for a rival batch at the same `(seq, round, Prevote)` even when its in-memory stand is fresh
/// (`StandSnapshot::default()`), and must refuse any proposal below its durable `CommitteeFloor`
/// (`seq < floor`), while a clean WAL accepts the exact same proposal and casts a Prevote.
/// (Guarded in depth by both `Committee::propose` and `SignsOnce` in `Committee::cast`.)
#[test]
fn committee_refuses_conflicting_ballot_and_below_floor_on_wal_recovery() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        max_seqs: 4,
        max_rounds: 2,
        tickets: 0,
        ticket_bits: 0,
        pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();

    let make_propose = |node: &NodeCore| {
        let public = PublicPart { slot: 1, ..PublicPart::default() }.to_bytes();
        let lane = node.committee().lane(0, 0);
        let (batch, avail) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], PublicPart::digest(&public)).unwrap();
        WireMsg::ProposeBlind {
            lane_hex: hex::encode(lane.bytes()),
            batch_wire_hex: hex::encode(encode_blind_batch(&batch)),
            availability_wire_hex: hex::encode(encode_availability(&avail)),
            valid_polka_hex: None,
            public_hex: Some(public.to_vec().into()),
        }
    };

    // 1. Conflicting WAL ballot at (seq=0, round=0, Prevote) for a rival batch root with a stale
    //    StandSnapshot::default(): member must refuse and never cast a second Prevote.
    let wal_conflict = dir.path().join("wal-conflict");
    {
        let (mut wal, _) = Wal::open(&wal_conflict).unwrap();
        wal.append(&WalRecord::CommitteeBallot {
            seq: 0,
            round: 0,
            phase: Phase::Prevote,
            batch_root: [0xEE; 50],
            stand: StandSnapshot::default(),
            vote_wire: vec![],
        })
        .unwrap();
    }
    let cfg_conflict = RoleConfig { wal_dir: wal_conflict, ..RoleConfig::load(&made.committee[0]).unwrap() };
    let mut c_conflict = NodeCore::open(&cfg_conflict, &made.manifest).unwrap();
    let msg = make_propose(&c_conflict);
    let err = c_conflict.handle(NodeIn::Net { from: PeerId::Sequencer, msg: msg.clone() }).unwrap_err();
    assert!(
        err.contains("another batch has this round's prevote") || err.contains("SignsOnce refused ballot"),
        "conflicting WAL ballot must be refused without double-signing: {err}"
    );

    // 2. Durable CommitteeFloor above seq=0: member must refuse proposals for seq < floor.
    let wal_floor = dir.path().join("wal-floor");
    {
        let (mut wal, _) = Wal::open(&wal_floor).unwrap();
        wal.append(&WalRecord::CommitteeFloor { seq: 1, pairs: 0 }).unwrap();
    }
    let cfg_floor = RoleConfig { wal_dir: wal_floor, ..RoleConfig::load(&made.committee[0]).unwrap() };
    let mut c_floor = NodeCore::open(&cfg_floor, &made.manifest).unwrap();
    let floor_err = c_floor.handle(NodeIn::Net { from: PeerId::Sequencer, msg: msg.clone() }).unwrap_err();
    assert!(
        floor_err.contains("L1 has settled number 0") || floor_err.contains("SignsOnce refused ballot"),
        "proposal below durable CommitteeFloor must be refused: {floor_err}"
    );

    // 3. Positive control: clean WAL accepts the exact same proposal and emits a Prevote.
    let cfg_clean = RoleConfig { wal_dir: dir.path().join("wal-clean"), ..RoleConfig::load(&made.committee[0]).unwrap() };
    let mut c_clean = NodeCore::open(&cfg_clean, &made.manifest).unwrap();
    let out = c_clean.handle(NodeIn::Net { from: PeerId::Sequencer, msg }).unwrap();
    assert!(
        matches!(&out[..], [NodeEffect::Send { to: PeerId::Sequencer, msg: WireMsg::CastVote { .. } }]),
        "clean committee member must cast a Prevote for the valid proposal: {out:?}"
    );
}
