// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lock and open real batches. Drive the key workers, delivery order,
//! clock and state checkpoints here, without a prover or an L1 clock.
use super::*;
use crate::cli::{KeygenOptions, generate_cluster_configs};
use crate::core::{NodeCore, NodeIn, Role};
use crate::slots::{Asks, Payer, SlotSender};
use panzk_zkvm::solana_squared::{blind_seq::Payload, economics::Prices};

fn work(node: &mut NodeCore, effects: Effects) -> Effects {
    let mut other = vec![];
    for effect in effects {
        match effect {
            NodeEffect::MakeKeys(job) => {
                let done = job.run().unwrap();
                other.extend(node.step(NodeIn::KeysMade(done)).unwrap());
            }
            e => other.push(e),
        }
    }
    other
}

fn tick(node: &mut NodeCore) -> Effects {
    let c = &mut node.common;
    c.now_ms += 10 * c.retry_ms();
    let Role::Committee(s) = &mut node.of else { panic!() };
    let effects = s.keep_windows(c).unwrap();
    work(node, effects)
}

fn deliver(node: &mut NodeCore, from: PeerId, msg: WireMsg) -> Effects {
    let msg = serde_json::from_slice(&serde_json::to_vec(&msg).unwrap()).unwrap();
    let effects = node.step(NodeIn::Net { from, msg }).unwrap();
    work(node, effects)
}

/// Two votes escape in round zero. Only the three layers of round one
/// can open this order, before anyone asks for a normal lock reply.
fn lock_by_layers(nodes: &mut [NodeCore], c: &Common, b: &BlindBatch) -> BlindCert {
    let mut layers = crate::core::rounds::Layers::default();
    let keys = c.round_keys.as_ref().unwrap();
    let slots = c.slot_keys(b.pair).unwrap();
    for round in [0, 1] {
        let ballot = Ballot { lane: c.com.round(b.lane.seq, round), phase: Phase::Prevote, batch: b.root() };
        let votes: Vec<_> = nodes.iter().flat_map(|n| {
            let Role::Committee(s) = &n.of else { panic!() };
            s.members[&b.lane.epoch].sign(&[ballot])
        }).collect();
        let polka = hex::encode(encode_blind_cert(&BlindCert::gather(&c.com, ballot, &votes).unwrap()).unwrap());
        let mut votes = vec![];
        for n in nodes.iter_mut().take(if round == 0 { 2 } else { 3 }) {
            let Role::Committee(s) = &mut n.of else { panic!() };
            if slots.id != 0 { s.slots.install(slots, s.index, None).unwrap(); }
            s.proposal = Some(b.clone());
            let sent = s.polka(&mut n.common, &mut n.wal, PeerId::Sequencer, &polka).unwrap();
            let NodeEffect::Send { msg: WireMsg::CastVote { vote_wire_hex }, .. } = sent.last().unwrap() else { panic!() };
            let raw = hex::decode(vote_wire_hex).unwrap();
            let (v, layer) = crate::wire::vote_and_layer(&raw).unwrap();
            assert_eq!(s.said.round_releases[&(b.lane.seq, round)].1, layer.unwrap());
            layers.take(keys, &v.ballot, s.index, layer.unwrap());
            votes.push(v);
        }
        if round == 1 {
            let lock = BlindCert::gather(&c.com, votes[0].ballot, &votes).unwrap();
            let (_, given) = layers.releases(keys, &c.com, Some(slots), b, &lock);
            assert_eq!(given.len(), 3);
            assert!(slots.part(b, &given).unwrap().is_some());
            return lock;
        }
    }
    unreachable!()
}

/// Registration offers, file pulls, selection and wallet certificates.
/// Seat 1 stays down throughout, leaving a hole in the middle.
fn prepare(nodes: &mut [NodeCore], producer: &mut NodeCore, pair: u32) {
    let id = window(pair) + 1;
    for node in nodes.iter_mut() { tick(node); }
    for j in 0..nodes.len() {
        let from = nodes[j].peer_id;
        let msg = tick(&mut nodes[j]).into_iter().find_map(|e| match e {
            NodeEffect::Send { msg: m @ WireMsg::SlotRegistration { .. }, .. } => Some(m),
            _ => None,
        }).unwrap();
        let mut bad = msg.clone();
        if let WireMsg::SlotRegistration { offer } = &mut bad { offer.id += 1; }
        assert!(deliver(producer, from, bad).is_empty());
        let ask = deliver(producer, from, msg).pop().unwrap();
        let NodeEffect::Send { msg, .. } = ask else { panic!() };
        let file = deliver(&mut nodes[j], producer.peer_id, msg).pop().unwrap();
        let NodeEffect::Send { msg, .. } = file else { panic!() };
        deliver(producer, from, msg.clone());
        for other in nodes.iter_mut().filter(|n| n.peer_id != from) {
            deliver(other, from, msg.clone());
        }
    }
    let c = &producer.common;
    let first = c.slots.as_ref().unwrap();
    assert!(c.windows.proposal(first, pair, id).is_none());
    let plan = c.windows.proposal(first, pair + WIDTH / 4, id).unwrap();
    assert!(plan.files[1].is_empty());
    let mut short = plan.clone();
    short.files[2].clear();
    assert!(c.check_window(&short, pair + WIDTH / 4).is_err());
    let public = PublicPart { slot_window: Some(plan), ..Default::default() };
    let public = PublicPart::from_bytes(&public.inputs()).unwrap();
    for n in nodes.iter_mut().chain(std::iter::once(&mut *producer)) {
        let c = &mut n.common;
        let plan = public.slot_window.as_ref().unwrap();
        assert!(c.check_window(plan, pair).is_err());
        c.check_window(plan, pair + WIDTH / 4).unwrap();
        c.seats.1.take_window(public.slot_window.as_ref());
        let mut state = c.genesis.as_ref().clone();
        state.seats = c.seats.1.clone();
        assert_eq!(DeskState::from_bytes(&c.env, &state.to_bytes()).unwrap().seats.slot_windows, c.seats.1.slot_windows);
        assert!(c.keep_windows().unwrap().is_empty());
    }
    for node in nodes {
        assert!(producer.common.windows.active[&id].proof.is_none());
        for effect in tick(node) {
            if let NodeEffect::Send { msg: m @ WireMsg::SlotWindowSignature { .. }, .. } = effect {
                deliver(producer, node.peer_id, m);
            }
        }
    }
    assert!(producer.common.windows.active[&id].proof.is_some());
}

#[test]
fn continuous_orders_across_three_slot_window_boundaries() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([53; 32]), max_seqs: 800, max_rounds: 2, execution: crate::config::L1ExecutionKind::CommitteeFastPath, lease_slots: 100, slot_orders: true, tickets: 0, ticket_bits: 1, relays: Some(0), pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let open = |file: &Path| NodeCore::open(&RoleConfig::load(file).unwrap(), &made.manifest).unwrap();
    let mut nodes = [0, 2, 3].map(|i| open(&made.committee[i]));
    let mut producer = open(&made.sequencer);
    let sender = SlotSender::new(&made.manifest).unwrap();
    let payer = SigningKey::from_bytes(&[42; 32]);
    let asks = Asks { bits: 10, tip: 0, prices: Prices { byte: 1, bit: 1, margin: 1 } };
    let mut prev = [0; 50];
    let mut old = None;
    for pair in 0..=3 * WIDTH {
        if windows::offset(pair) == 0 {
            eprintln!("checking global pair {pair} in window {}", window(pair));
        }
        if windows::offset(pair) == REPLENISH_AT {
            prepare(&mut nodes, &mut producer, pair);
        }
        let Role::Sequencer(seq) = &producer.of else { panic!() };
        let c = &producer.common;
        let columns = seq.slot_columns(c).unwrap();
        assert_eq!(columns["pair"], pair);
        assert_eq!(seq.status(c)["slot_orders"]["window"], window(pair));
        let message = Payload { message: pair.to_le_bytes().to_vec(), signatures: vec![] };
        let account = Payer { key: &payer, account: [1; 4], commitment: [2; 4], nonce: pair.into(), slot: u64::from(pair) + 1 };
        let seal = |columns: &serde_json::Value| sender.seal(columns, &payer.verifying_key().to_bytes(), &message.to_bytes());
        let sealed = seal(&columns).unwrap();
        let lane = sealed.0;
        let o = sender.order(&c.env.inst, &account, &asks, sealed).unwrap();
        let (b, a) = BlindBatch::new(lane, prev, pair, vec![o], vec![], [4; 50]).unwrap();
        b.check(&c.com, &prev, pair, &[], &a).unwrap();
        let ballot = Ballot { lane: c.com.round(lane.seq, 0), phase: Phase::Precommit, batch: b.root() };
        let votes: Vec<_> = nodes.iter().flat_map(|n| {
            let Role::Committee(s) = &n.of else { panic!() };
            s.members[&lane.epoch].sign(&[ballot])
        }).collect();
        let lock = if windows::offset(pair) == 0 {
            lock_by_layers(&mut nodes, c, &b)
        } else {
            BlindCert::gather(&c.com, ballot, &votes).unwrap()
        };
        let keys = c.slot_keys(pair).unwrap();
        let mut given = Vec::new();
        for n in &mut nodes {
            let Role::Committee(s) = &mut n.of else { panic!() };
            assert!(s.release_locked(&mut n.common, &mut n.wal, &b, &lock).unwrap());
            let raw = s.said.committee_releases[&lane.seq].slot_key.as_ref().unwrap();
            let release = slots::decode_slot_keys(raw).unwrap().remove(0);
            assert!(keys.release_ok(&b, &release));
            assert!(s.slots.release(&b).is_none());
            given.push(release.1);
            if windows::offset(pair) == WIDTH - 1 {
                assert_eq!(s.said.committee_floor.1, pair + 1);
                assert!(s.first_secret.exists());
                assert!(!s.first_secret.with_added_extension("slots").exists());
                assert!(!n.common.dir.join("slot-secrets").join(window(pair).to_string()).exists());
            }
        }
        if pair != 0 && windows::offset(pair) == 0 {
            // Even relabelling a real opening from another window fails.
            assert!(!keys.release_ok(&b, &(pair, old.take().unwrap())));
            let mut bad = columns.clone();
            bad["pair"] = json!(pair + WIDTH);
            assert!(seal(&bad).is_err());
            let mut bad = columns.clone();
            bad["sealers"]["roots"][0] = json!(hex::encode([0; 32]));
            assert!(seal(&bad).is_err());
            let mut absent = given[0].clone();
            absent.member = 1;
            assert!(!keys.release_ok(&b, &(pair, absent)));
            assert!(keys.part(&b, &given[..2]).unwrap().is_none());
        }
        let part = keys.part(&b, &given).unwrap().unwrap();
        let read = keys.read(&b, &slots::decode_part(&slots::encode_part(&part)).unwrap()).unwrap();
        assert_eq!(read[0].holds.as_ref(), Some(&message));
        assert!(!read[0].void);
        if windows::offset(pair) == WIDTH - 1 { old = Some(given.remove(0)); }
        if pair == WIDTH + 11 {
            let state = nodes[0].common.seats.clone();
            let cfg = &made.committee[0];
            let mut all = nodes.into_iter();
            drop(all.next());
            let mut n = open(cfg);
            n.common.seats = state;
            let jobs = n.common.keep_windows().unwrap();
            work(&mut n, jobs);
            assert!(n.common.keep_windows().unwrap().is_empty());
            let Role::Committee(s) = &mut n.of else { panic!() };
            assert_eq!(s.slots.next, pair + 1);
            s.slots.install(n.common.slot_keys(pair).unwrap(), s.index, None).unwrap();
            assert!(s.slots.release(&b).is_none());
            nodes = [n, all.next().unwrap(), all.next().unwrap()];
        }
        prev = b.root();
        let Role::Sequencer(seq) = &mut producer.of else { panic!() };
        seq.follow_test_lock(b, lock);
    }
}

#[test]
fn slot_window_recovery_and_retention_boundaries() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([57; 32]), max_seqs: 32, max_rounds: 2, execution: crate::config::L1ExecutionKind::CommitteeFastPath, lease_slots: 100, slot_orders: true, tickets: 0, ticket_bits: 1, relays: Some(0), pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let open = |file: &Path| NodeCore::open(&RoleConfig::load(file).unwrap(), &made.manifest).unwrap();
    let mut nodes = [0, 1, 2, 3].map(|i| open(&made.committee[i]));
    let mut producer = open(&made.sequencer);
    let sender = SlotSender::new(&made.manifest).unwrap();
    let payer = SigningKey::from_bytes(&[43; 32]);
    let asks = Asks { bits: 10, tip: 0, prices: Prices { byte: 1, bit: 1, margin: 1 } };

    // 1. Crash between durable CommitteeRelease at pair WIDTH - 1 and CommitteeFloor:
    //    startup derives next = WIDTH, erases the window-0 slot seed while keeping the voting seed,
    //    and replays the exact logged release without regenerating keys.
    let pair = WIDTH - 1;
    let lane = producer.common.com.lane(0, 0);
    let columns = producer.common.slot_keys(pair).unwrap().columns(&lane, &[0; 50], pair).unwrap();
    let msg = Payload { message: pair.to_le_bytes().to_vec(), signatures: vec![] };
    let account = Payer { key: &payer, account: [1; 4], commitment: [2; 4], nonce: 0, slot: 1 };
    let sealed = sender.seal(&columns, &payer.verifying_key().to_bytes(), &msg.to_bytes()).unwrap();
    let o = sender.order(&producer.common.env.inst, &account, &asks, sealed).unwrap();
    let (b, a) = BlindBatch::new(lane, [0; 50], pair, vec![o], vec![], [4; 50]).unwrap();
    b.check(&producer.common.com, &[0; 50], pair, &[], &a).unwrap();
    let ballot = Ballot { lane: producer.common.com.round(lane.seq, 0), phase: Phase::Precommit, batch: b.root() };
    let votes: Vec<_> = nodes.iter().flat_map(|n| {
        let Role::Committee(s) = &n.of else { panic!() };
        s.members[&lane.epoch].sign(&[ballot])
    }).collect();
    let lock = BlindCert::gather(&producer.common.com, ballot, &votes).unwrap();
    let mut rest = nodes.into_iter();
    let mut n0 = rest.next().unwrap();
    let logged_key = {
        let Role::Committee(s) = &mut n0.of else { panic!() };
        s.slots.retire(pair).unwrap();
        let member = s.members.get_mut(&lane.epoch).unwrap();
        let r = member.release(&n0.common.com, &lock, &b, &[]).unwrap();
        let stand = member.stand(lane.seq).unwrap();
        let slot_key = s.slots.release(&b).as_ref().map(slots::encode_slot_keys);
        assert!(slot_key.is_some());
        let rec = WalRecord::CommitteeRelease {
            seq: lane.seq, round: lane.round, batch_root: b.root(), stand,
            release_wire: r.as_ref().map(encode_ticket_release).transpose().unwrap(),
            slot_key: slot_key.clone(),
        };
        n0.wal.append(&rec).unwrap();
        slot_key
    };
    drop(n0);
    let mut n0 = open(&made.committee[0]);
    {
        let Role::Committee(s) = &mut n0.of else { panic!() };
        assert_eq!(s.slots.next, WIDTH);
        assert!(s.first_secret.exists());
        assert!(!s.first_secret.with_added_extension("slots").exists());
        assert!(s.slots.release(&b).is_none());
        assert!(s.release_locked(&mut n0.common, &mut n0.wal, &b, &lock).unwrap());
        assert_eq!(s.said.committee_releases[&lane.seq].slot_key, logged_key);
    }

    // 2. Durable unselected window-1 registration survives retirement of seed 1 and restart:
    //    keep_windows reloads slot-windows/1-0.reg without calling seed(1, true).
    tick(&mut n0);
    assert!(n0.common.dir.join("slot-windows/1-0.reg").exists());
    assert!(n0.common.windows.offers.contains_key(&(1, 0)));
    {
        let Role::Committee(s) = &mut n0.of else { panic!() };
        s.slot_floor(&mut n0.wal, 2 * WIDTH).unwrap();
        assert!(!n0.common.dir.join("slot-secrets/1").exists());
    }
    drop(n0);
    let mut n0 = open(&made.committee[0]);
    tick(&mut n0);
    assert!(n0.common.windows.offers.contains_key(&(1, 0)));
    let announced = tick(&mut n0).into_iter().any(|e| matches!(
        e,
        NodeEffect::Send { msg: WireMsg::SlotRegistration { offer }, .. } if offer.id == 1 && offer.seat == 0
    ));
    assert!(announced);
    let mut nodes = [n0, rest.next().unwrap(), rest.next().unwrap(), rest.next().unwrap()];

    // 3. Consensus timing enforcement: full set at REPLENISH_AT, partial set only at 3*WIDTH/4,
    //    and out-of-turn window IDs rejected.
    for n in &mut nodes {
        let Role::Committee(s) = &mut n.of else { panic!() };
        s.slots.retire(REPLENISH_AT).unwrap();
        tick(n);
    }
    for j in 0..nodes.len() {
        let from = nodes[j].peer_id;
        let msg = tick(&mut nodes[j]).into_iter().find_map(|e| match e {
            NodeEffect::Send { msg: m @ WireMsg::SlotRegistration { .. }, .. } => Some(m),
            _ => None,
        }).unwrap();
        let ask = deliver(&mut producer, from, msg).pop().unwrap();
        let NodeEffect::Send { msg, .. } = ask else { panic!() };
        let file = deliver(&mut nodes[j], producer.peer_id, msg).pop().unwrap();
        let NodeEffect::Send { msg, .. } = file else { panic!() };
        deliver(&mut producer, from, msg);
    }
    let first = producer.common.slots.as_ref().unwrap();
    let full = producer.common.windows.proposal(first, REPLENISH_AT, 1).unwrap();
    assert!(producer.common.check_window(&full, REPLENISH_AT - 1).is_err());
    producer.common.check_window(&full, REPLENISH_AT).unwrap();
    let mut partial = full.clone();
    partial.files[1].clear();
    assert!(producer.common.check_window(&partial, REPLENISH_AT).is_err());
    assert!(producer.common.check_window(&partial, 3 * WIDTH / 4 - 1).is_err());
    producer.common.check_window(&partial, 3 * WIDTH / 4).unwrap();
    let mut wrong_id = full.clone();
    wrong_id.id = 2;
    assert!(producer.common.check_window(&wrong_id, 2 * WIDTH).is_err());

    // 4. Historical opening past the retained 3-window horizon fails explicitly rather than hanging.
    let n1 = &mut nodes[1];
    for id in 1..=4 {
        let mut plan = full.clone();
        plan.id = id;
        n1.common.seats.1.take_window(Some(&plan));
    }
    assert_eq!(n1.common.seats.1.slot_windows.iter().map(|p| p.id).collect::<Vec<_>>(), vec![2, 3, 4]);
    let old_lane = n1.common.com.lane(1, 0);
    let (old_b, _) = BlindBatch::new(old_lane, [0; 50], WIDTH, vec![], vec![], [5; 50]).unwrap();
    let old_ballot = Ballot { lane: n1.common.com.round(old_lane.seq, 0), phase: Phase::Precommit, batch: old_b.root() };
    let old_votes: Vec<_> = nodes.iter().flat_map(|n| {
        let Role::Committee(s) = &n.of else { panic!() };
        s.members[&old_lane.epoch].sign(&[old_ballot])
    }).collect();
    let old_lock = BlindCert::gather(&producer.common.com, old_ballot, &old_votes).unwrap();
    let n1 = &mut nodes[1];
    let Role::Committee(s1) = &mut n1.of else { panic!() };
    let err = s1.follows.on_opened(
        &mut n1.common,
        &hex::encode(crate::wire::encode_blind_batch(&old_b)),
        &hex::encode(encode_blind_cert(&old_lock).unwrap()),
        None,
    ).unwrap_err();
    assert!(err.contains("predates the retained slot windows"), "{err}");
}
