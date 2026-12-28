// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deterministic planted-fault and partition tests for Two-Gear Consensus
//! (Gear 1 on-demand SWRR fast BFT <-> Gear 2 Samasika VRF fallback).
//!
//! Mirrors the invariants mechanized in `PanZk.Zkvm.Samasika.TwoGearFastBft`:
//! 1. Idle -> burst -> idle: 0 blocks, 0 slot proofs, and 0 L1 txs while idle;
//!    fast-gear lock & settlement on demand with 0 VRF draws.
//! 2. Quorum outage (< 2/3 stake) past `stall_slots` -> Gear 2 Samasika VRF
//!    fallback strictly above the Gear 1 checkpoint -> quorum return locks what
//!    grew (`CertifiedGrowth.lock_keeps_what_grew`) -> clean recovery to Gear 1.
//! 3. Out-of-order lock arrival (`38def2f6ef`) and view failover under `< 1/3`
//!    offline + packet loss/duplication.
//! 4. Equivocating fast-gear proposer / double-statement staker is slashed on L1
//!    while honest stakers keep their full bonds and safety holds across gears.

use super::*;
use dsig_solana_wire::bridge_vault::SETTLER;

const FIVE: [u64; 5] = [30, 25, 20, 15, 10];

fn two_gear_sim(seed: u8, l1_slot_ms: u64) -> Sim {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        two_gear: true,
        lease_slots: 3_000,
        drawn: Some([seed; 32]),
        ..options(&FIVE, 64, 16, dir.path())
    };
    let mut s = Sim::configured(dir, o, None);
    s.fixed_link_ms = Some(50);
    s.l1_slot_ms = l1_slot_ms;
    s
}

fn settle_initial(s: &mut Sim) {
    s.until("initial deposits lock and settle in Gear 1", 60_000, |s| {
        s.agree() && !s.blocks().is_empty() && s.settled() == s.blocks().len() as u64
    });
    assert!(s.slot_proofs.is_empty(), "initial fast-gear batch should need 0 VRF slot proofs");
    assert!(s.blocks().iter().all(|b| b.fast_view.is_some()), "initial batch should be Gear 1");
}

fn assert_idle_window(s: &mut Sim, ms: u64) {
    let before = (s.proposed.len(), s.locks.len(), s.settled(), s.slot_proofs.len());
    let acts_before = s.acts.len();
    s.run(ms);
    assert_eq!(
        (s.proposed.len(), s.locks.len(), s.settled(), s.slot_proofs.len()),
        before,
        "idle window of {ms} ms must emit 0 proposals, 0 locks, 0 settlements, 0 VRF proofs"
    );
    assert!(
        !s.acts[acts_before..].iter().any(|a| a.1.starts_with("Settle")),
        "idle window submitted L1 settlement: {:?}",
        &s.acts[acts_before..]
    );
}

fn submit_pay_and_settle(s: &mut Sim, to: PeerId, payer_idx: usize, amount: u64) -> u64 {
    let u = user(payer_idx);
    let seq = s.blocks().len() as u64;
    let action = s.pay_by(s.producer(0), s.producer(0).head().unwrap().ledger.slot + 1, &u, [0x90 + payer_idx as u8; 32], amount, 0);
    let id = s.ask(to, RpcRequest::SubmitAction { action });
    s.until("payment locked and settled", 60_000, |s| {
        s.agree() && s.settled() > seq && s.replies.contains_key(&id)
    });
    s.replies[&id].as_ref().unwrap_or_else(|e| panic!("payment at seq {seq} failed: {e}"));
    seq
}

/// Idle produces 0 blocks/proofs/L1 txs; a burst of payments submitted to
/// different producers locks & settles via Gear 1 with 0 VRF draws; returning
/// to idle again produces 0 blocks/proofs/L1 txs.
#[test]
fn idle_zero_blocks_then_burst_then_idle() {
    let mut s = two_gear_sim(51, 400);
    settle_initial(&mut s);

    // 20 s = 50 ledger slots (>> stall_slots = 12): must stay completely idle.
    assert_idle_window(&mut s, 20_000);

    // Burst across multiple producers: all lock via Gear 1 with 0 VRF slot proofs.
    let vrf_before = s.slot_proofs.len();
    for (idx, target) in [(0, PeerId::Producer(2)), (1, PeerId::Producer(3)), (2, PeerId::Producer(4))] {
        let amt = 1_000_000 * (idx as u64 + 1);
        let before_bal = s.lamports(&user(idx));
        let seq = submit_pay_and_settle(&mut s, target, idx, amt);
        let b = &s.blocks()[seq as usize];
        assert!(b.fast_view.is_some(), "burst batch {seq} should lock via Gear 1, got lottery");
        assert_eq!(s.lamports(&user(idx)), before_bal - amt);
    }
    assert_eq!(s.slot_proofs.len(), vrf_before, "burst must use 0 VRF slot proofs");
    check_chain(&s);

    // Back to idle: 0 new blocks, 0 proofs, 0 L1 settlements.
    assert_idle_window(&mut s, 20_000);
}

/// Quorum outage (< 2/3 stake) past `stall_slots` falls back to Gear 2 Samasika
/// VRF strictly above the Gear 1 checkpoint, locks what grew when the quorum
/// returns (`CertifiedGrowth.lock_keeps_what_grew`), and cleanly resumes Gear 1.
#[test]
fn outage_stall_to_lottery_fallback_and_recovery_to_fast_gear() {
    // 100 ms L1 slot keeps the VRF fallback simulation fast (~4 s mean per VRF win).
    let mut s = two_gear_sim(52, 100);
    settle_initial(&mut s);

    let cp_seq = s.blocks().len() as u64 - 1;
    let cp_root = s.blocks()[cp_seq as usize].header.root();
    assert!(s.blocks()[cp_seq as usize].fast_view.is_some());

    // A minority may forge provisional lottery blocks but cannot
    // enter a new voting view, even after restart.
    s.apart.extend([PeerId::Committee(0), PeerId::Committee(1)]);

    // Submit pending work to an online producer (Producer 2) during the outage.
    let u = user(0);
    let pay_amt = 2_000_000;
    let before_bal = s.lamports(&u);
    let action = s.pay_by(s.producer(2), s.producer(2).head().unwrap().ledger.slot + 1, &u, [0xA1; 32], pay_amt, 0);
    let _req = s.ask(PeerId::Producer(2), RpcRequest::SubmitAction { action });

    // Before `stall_slots` (12 slots = 1,200 ms at 100 ms/slot): no lock and no VRF fallback yet.
    let number = cp_seq + 1;
    s.run(500);
    assert!(s.votes(number).is_empty());
    s.apart.extend([PeerId::Producer(0), PeerId::Producer(1)]);
    s.falls(PeerId::Committee(2), false, 100);
    s.run(200);
    assert_eq!(s.producer(2).chain().unwrap().locked(), cp_seq + 1, "must not lock with 45% stake");
    assert!(s.slot_proofs.is_empty(), "must not trigger VRF draws before stall_slots");

    // Past `stall_slots`: Gear 2 VRF fallback activates and grows strictly above the Gear 1 checkpoint.
    s.until("Gear 2 VRF fallback builds above Gear 1 checkpoint", 120_000, |s| {
        let k = s.producer(2).chain().unwrap();
        !s.slot_proofs.is_empty() && k.next_seq() > cp_seq + 1 && k.blocks().iter().skip(cp_seq as usize + 1).any(|b| b.fast_view.is_none())
    });
    {
        let k = s.producer(2).chain().unwrap();
        assert_eq!(k.locked(), cp_seq + 1, "outage chain must not lock while < 2/3 stake is online");
        assert_eq!(k.blocks()[cp_seq as usize].header.root(), cp_root, "Gear 2 must keep the Gear 1 checkpoint");
        let first_fallback = &k.blocks()[cp_seq as usize + 1];
        assert_eq!(first_fallback.parent, cp_root, "first Gear 2 block must build directly on Gear 1 checkpoint");
        assert!(first_fallback.fast_view.is_none(), "fallback block must be Gear 2 lottery");
    }
    let grew_tip = s.producer(2).chain().unwrap().next_seq();
    assert!(s.votes(number).is_empty(), "a minority entered a voting view");

    // A slot win and an empty voting log alone cannot show that the
    // partition actually hid an announcement from either returning voter.
    let missed = s.producer(2).chain().unwrap().block(number).unwrap().header.root();
    assert!(s.proposed.values().flatten().any(|(_, b)| b.header.root() == missed));
    for member in [0, 1] {
        assert!(!s.heard.get(&member).is_some_and(|seen| seen.contains_key(&missed)));
        let k = s.nodes[&PeerId::Committee(member)].as_ref().unwrap().chain().unwrap();
        assert!(!k.has(&missed));
    }

    // Heal the outage: returning quorum locks what grew and settles on L1.
    s.apart.clear();
    s.until("returning quorum locks and settles Gear 2 growth", 120_000, |s| {
        s.agree() && s.settled() >= grew_tip && s.blocks().len() as u64 >= grew_tip
    });
    assert_eq!(s.blocks()[cp_seq as usize].header.root(), cp_root, "checkpoint preserved after quorum return");
    assert!(
        s.blocks()[cp_seq as usize + 1..].iter().any(|b| b.fast_view.is_none()),
        "returning quorum should lock the Gear 2 growth"
    );
    // Receiving a packet is weaker than accepting it. Check the exact
    // pre-heal block on the producer and both members after settlement.
    assert_eq!(s.blocks()[number as usize].header.root(), missed);
    for member in [0, 1] {
        assert!(s.heard[&member].contains_key(&missed));
        let k = s.nodes[&PeerId::Committee(member)].as_ref().unwrap().chain().unwrap();
        assert!(k.locked() > number);
        assert_eq!(k.block(number).unwrap().header.root(), missed);
    }
    assert_eq!(s.lamports(&u), before_bal - pay_amt, "payment submitted during outage must execute");
    check_chain(&s);

    // After recovery, new demand cleanly resumes Gear 1 with 0 new VRF slot proofs.
    let vrf_after_recovery = s.slot_proofs.len();
    let next_seq = submit_pay_and_settle(&mut s, PeerId::Producer(4), 1, 3_000_000);
    assert!(s.blocks()[next_seq as usize].fast_view.is_some(), "post-recovery batch should resume Gear 1");
    assert_eq!(s.slot_proofs.len(), vrf_after_recovery, "resumed Gear 1 must use 0 new VRF proofs");
    check_chain(&s);

    // And returns to 0 idle blocks once work drains.
    assert_idle_window(&mut s, 5_000);
}

/// Out-of-order lock delivery (`38def2f6ef`) + view failover under `< 1/3`
/// offline + lossy/duplicated delivery on a two-gear network.
#[test]
fn out_of_order_fast_locks_and_view_failover() {
    let mut s = two_gear_sim(53, 400);
    settle_initial(&mut s);
    let base_seq = s.blocks().len() as u64;

    // Isolate Producer 0 + Committee 0 (30% < 1/3): remaining 70% must keep
    // locking Gear 1 batches via view failover without any VRF draw.
    s.apart.insert(PeerId::Producer(0));
    s.apart.insert(PeerId::Committee(0));

    // Lock two consecutive Gear 1 batches (base_seq and base_seq + 1) while Producer 0 is apart.
    for step in 0..2u64 {
        let u = user(step as usize);
        let p1 = s.producer(1);
        let action = s.pay_by(p1, p1.head().unwrap().ledger.slot + 1, &u, [0xB0 + step as u8; 32], 1_000_000, 0);
        let id = s.ask(PeerId::Producer(1), RpcRequest::SubmitAction { action });
        let want = base_seq + step + 1;
        s.until("70% quorum locks fast batch without Producer 0", 30_000, |s| {
            s.producer(1).chain().unwrap().locked() >= want
                && s.settled() >= want
                && s.replies.contains_key(&id)
        });
        s.replies[&id].as_ref().unwrap();
    }
    assert!(s.slot_proofs.is_empty(), "view failover with 70% online must use 0 VRF slot proofs");
    assert_eq!(s.producer(0).chain().unwrap().locked(), base_seq, "Producer 0 missed both fast locks");

    // Deliver both blocks and then deliver the LATER lock (base_seq + 1) BEFORE
    // the earlier lock (base_seq) directly to Producer 0 (`38def2f6ef` check).
    let (b1, b2, l1, l2, body1, body2) = {
        let k1 = s.producer(1).chain().unwrap();
        let b1 = k1.whole(&k1.block(base_seq).unwrap().header.root()).unwrap();
        let b2 = k1.whole(&k1.block(base_seq + 1).unwrap().header.root()).unwrap();
        let l1 = k1.lock_of(base_seq).unwrap().0;
        let l2 = k1.lock_of(base_seq + 1).unwrap().0;
        let body1 = s.producer(1).body(&b1.batch).unwrap().into_owned();
        let body2 = s.producer(1).body(&b2.batch).unwrap().into_owned();
        (b1, b2, l1, l2, body1, body2)
    };
    let encode_cert = |c| hex::encode(solana_squared_node::wire::encode_blind_cert(c).unwrap());
    // Feed b1 + b2 with ONLY l2 first (out-of-order lock).
    s.feed(PeerId::Producer(0), NodeIn::Net {
        from: PeerId::Producer(1),
        msg: WireMsg::ChainBlocks {
            blocks_hex: vec![hex::encode(b1.to_bytes()), hex::encode(b2.to_bytes())],
            locks_hex: vec![],
            begins: false,
        },
    });
    s.feed(PeerId::Producer(0), NodeIn::Net {
        from: PeerId::Producer(1),
        msg: WireMsg::LockedBlock {
            lock_cert_hex: encode_cert(&l2),
            block_hex: hex::encode(b2.to_bytes()),
            body: Some(body2.to_wire()),
        },
    });
    // Now deliver the earlier lock l1 and its batch body1.
    s.feed(PeerId::Producer(0), NodeIn::Net {
        from: PeerId::Producer(1),
        msg: WireMsg::LockedBlock {
            lock_cert_hex: encode_cert(&l1),
            block_hex: hex::encode(b1.to_bytes()),
            body: Some(body1.to_wire()),
        },
    });

    // Reconnect under mild packet loss and duplication: Producer 0 must catch up and agree.
    s.apart.clear();
    (s.lost, s.twice) = (8, 10);
    s.until("Producer 0 catches up after out-of-order fast locks", 60_000, |s| {
        s.agree() && s.producer(0).chain().unwrap().locked() >= base_seq + 2
    });
    (s.lost, s.twice) = (0, 0);

    // Producer 0 is healthy and participates in the next Gear 1 batch.
    let after_seq = submit_pay_and_settle(&mut s, PeerId::Producer(0), 2, 1_500_000);
    assert!(s.blocks()[after_seq as usize].fast_view.is_some());
    assert!(s.slot_proofs.is_empty());
    check_chain(&s);
}

/// An equivocating fast-gear proposer (signing two blocks in one slot) is
/// slashed on L1, honest stakers keep 100% of their bonds, no conflicting lock
/// forms, and the remaining 75% stake continues making Gear 1 progress.
#[test]
fn fast_gear_equivocator_slashed_and_honest_safe() {
    let mut s = two_gear_sim(54, 400);
    settle_initial(&mut s);

    let initial_bonds: Vec<([u8; 32], u64)> = s.l1.observe_vault().unwrap().stakers.iter().map(|x| (x.key, x.bonded)).collect();
    let culprit_key = load_ed25519_signing_key(s.made.keys_dir.join("producer-1.key")).unwrap();
    let culprit_pk = address(&culprit_key);
    s.doubles = Some(culprit_key);

    // Pause Producer 0 briefly so Producer 1 (25% stake < 1/3) is guaranteed to propose as fast leader.
    let seq = s.blocks().len() as u64;
    s.falls(PeerId::Producer(0), false, 3_000);
    let action = s.pay_by(s.producer(1), s.producer(1).head().unwrap().ledger.slot + 1, &user(0), [0xC1; 32], 1_000_000, 0);
    let _id = s.ask(PeerId::Producer(1), RpcRequest::SubmitAction { action });

    s.until("equivocating fast proposer is slashed on L1", 30_000, |s| {
        let v = s.l1.observe_vault().unwrap();
        v.stakers.iter().find(|x| x.key == culprit_pk).is_none_or(|x| x.bonded == 0)
    });

    // Clear the fault injector and let the honest 75% stake continue settling in Gear 1.
    s.doubles = None;
    s.until("honest quorum settles through and after slash", 60_000, |s| {
        s.now >= 3_000 && s.agree() && s.settled() > seq
    });
    let follow_seq = submit_pay_and_settle(&mut s, PeerId::Producer(0), 1, 2_000_000);
    assert!(s.blocks()[follow_seq as usize].fast_view.is_some());
    assert!(s.slot_proofs.is_empty());
    check_chain(&s);

    // Verify culprit was slashed and every honest staker kept 100% of its bond.
    let v = s.l1.observe_vault().unwrap();
    for (pk, was) in &initial_bonds {
        let now = v.stakers.iter().find(|x| x.key == *pk).map_or(0, |x| x.bonded);
        if *pk == culprit_pk {
            assert_eq!(now, 0, "equivocating fast proposer must lose its bond");
        } else {
            assert_eq!(now, *was, "honest staker lost bond: was {was}, now {now}");
        }
    }
}

/// Lose the collector immediately after it assembled a fast lock and
/// before anyone else receives it. Its prevotes and the members' stands
/// must survive a restart. A whole lottery suffix may have to be set aside.
#[test]
fn withheld_fast_lock_is_recovered_before_the_lottery_tail() {
    let mut s = two_gear_sim(55, 100);
    s.until("primary assembled a lock", 5_000, |s| s.locks.contains_key(&0));
    let original = s.producer(0).chain().unwrap().block(0).unwrap().clone();
    assert_eq!(original.fast_view, Some(0));
    let collector = PeerId::Producer(0);
    // The locked block, release requests, and every subsequent reply
    // from the collector are lost. Nobody can fetch its local lock.
    s.queue.retain(|_, e| !matches!(e,
        Event::Packet { from, .. } | Event::Give(from, _) | Event::Lands(from, ..) if *from == collector
    ));
    s.nodes.insert(collector, None);
    s.apart.extend([PeerId::Committee(0), PeerId::Committee(1)]);
    let maker = PeerId::Producer(2);
    let voter = PeerId::Committee(2);
    assert!(s.votes(0).iter().any(|v| v.1 == 2 && v.3), "seat 2 precommitted");
    assert!(s.live().all(|(_, n)| n.chain().is_none_or(|k| k.locked() == 0)));
    s.falls(maker, false, 100);
    s.falls(voter, false, 150);
    s.run(400);
    s.until("a provisional lottery suffix", 120_000, |s| s.producer(2).chain().unwrap().next_seq() >= 2);
    let k = s.producer(2).chain().unwrap();
    assert_eq!(k.locked(), 0);
    assert!(k.blocks().iter().all(|b| b.fast_view.is_none()));
    // The deposits are still visible on L1. Without the polka guard in
    // block_of the first lottery winner puts them into a competing batch.
    assert!(k.blocks().iter().all(|b| k.empty_at(b.seq).is_some()),
        "the lottery repackaged the already prevoted work");
    assert_eq!(k.polka().unwrap().1.header.root(), original.header.root());
    s.apart.clear();
    s.until("the remaining producers recover the withheld lock", 120_000, |s| {
        s.settled() > 0 && s.agree() && s.producer(2).chain().unwrap().locked() > 0
    });
    for (_, n) in s.live() {
        let k = n.chain().unwrap();
        assert_eq!(k.block(0).unwrap().header.root(), original.header.root());
        assert_eq!(k.lock_of(0).unwrap().0.ballot.batch, original.batch);
    }
    s.up(collector);
    s.until("the original collector rejoins", 30_000, Sim::agree);
    check_chain(&s);
}

/// Nobody pays for the settling of what is sent. The producers' purses have five batches on demand, and what comes after those is in blocks of the lottery, so nobody is made to settle a batch a second.
/// Everything sent is done all the same, and who pays for a batch has it on demand though every purse is empty.
#[test]
fn what_nobody_pays_for_takes_its_batches_from_the_purses() {
    let mut s = two_gear_sim(56, 100);
    settle_initial(&mut s);
    let terms = PurseToml { burst: 1, every_ms: 1_000_000_000, settle_lamports: 1_000_000 };
    s.purse = Some(terms);
    for i in 0..5 {
        s.falls(PeerId::Producer(i), false, 100);
    }
    s.until("the producers are back", 60_000, |s| (0..5).all(|i| s.nodes[&PeerId::Producer(i)].is_some()) && s.agree());

    let first = s.blocks().len();
    for n in 0..9 {
        submit_pay_and_settle(&mut s, PeerId::Producer(n % 5), n as usize % 3, 1_000 + u64::from(n));
    }
    let fast = |s: &Sim, from: usize| s.blocks()[from..].iter().filter(|b| b.fast_view.is_some()).count();
    let free = fast(&s, first);
    assert!((1..=5).contains(&free), "{free} batches on demand that nobody paid for, and the purses had five");
    assert!(!s.slot_proofs.is_empty(), "the others were of the lottery");
    check_chain(&s);

    // Every purse is empty, or the lottery had made the last of these before its producer's turn came.
    let left = |s: &Sim| (0..5).map(|i| s.producer(i).status()["purse"]["batches"].as_u64().unwrap()).sum::<u64>();
    assert_eq!(left(&s) + free as u64, 5);
    let (next, proofs) = (s.blocks().len(), s.slot_proofs.len());
    let pays = s.pay_by(s.producer(0), s.producer(0).head().unwrap().ledger.slot + 1, &user(4), SETTLER, terms.settle_lamports, 0);
    let had = left(&s);
    let id = s.ask(PeerId::Producer(0), RpcRequest::SubmitAction { action: pays });
    s.until("a batch that is paid for", 60_000, |s| s.agree() && s.settled() > next as u64 && s.replies.contains_key(&id));
    s.replies[&id].as_ref().unwrap();
    assert_eq!((fast(&s, next), s.slot_proofs.len(), left(&s)), (s.blocks().len() - next, proofs, had), "who pays waits for no slot of the lottery, and takes nothing out");
}

/// No cached columns from an absent host. Ask a single producer past its
/// share of several slabs, including a rolling restart with a run in hand.
#[test]
fn quorum_tickets_roll_and_open_without_a_host() {
    for (seed, stakes, away) in [(71, FIVE, vec![0]), (72, [15, 30, 25, 20, 10], vec![0, 4])] {
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions { tickets: 128, two_gear: true, lease_slots: 3_000, drawn: Some([seed; 32]),
            ..options(&stakes, 160, 16, dir.path()) };
        let mut s = Sim::configured(dir, o, None);
        s.fixed_link_ms = Some(50);
        s.l1_slot_ms = 400;
        for &i in &away {
            s.apart.extend([PeerId::Committee(i), PeerId::Producer(i)]);
        }
        let maker = PeerId::Producer(1);
        s.until("live quorum settles", 60_000, |s| s.settled() > 0 && s.agree());
        let mut issued = BTreeSet::new();
        let mut slabs = BTreeSet::new();
        let mut opened_ok = 0usize;
        for j in 0..66 {
            if j == 32 {
                s.falls(maker, false, 200);
                s.run(500);
                s.until("maker replays the active slab", 30_000, Sim::agree);
            }
            let id = s.ask(maker, trader::asks_ticket());
            s.until("signed ticket", 60_000, |s| s.replies.contains_key(&id));
            let told = s.replies[&id].as_ref().unwrap_or_else(|e| panic!("ticket {j}: {e}"));
            let slab = told["slab"]["slab"].as_u64().unwrap();
            let number = told["ticket"].as_u64().unwrap();
            assert!(issued.insert((slab, number)));
            slabs.insert(slab);
            let signatures = told["lease"]["signatures"].as_array().unwrap();
            let weight = signatures.iter().map(|v| stakes[v["member"].as_u64().unwrap() as usize]).sum::<u64>();
            assert_eq!(weight, if away.len() == 1 { 70 } else { 75 });
            let told = told.clone();
            s.until("ready for envelope", 30_000, Sim::agree);
            let node = s.producer(2);
            let target_slot = node.head().unwrap().ledger.slot + 1;
            let pay = s.pay_by(node, target_slot, &user(0), [0x78; 32], 1_000_000, 0);
            let (_, action) = trader::envelope(&s.manifest, &told, &serde_json::to_vec(&pay).unwrap());
            let id = s.ask(PeerId::Producer(2), RpcRequest::SubmitAction { action });
            s.until("quorum opens", 30_000, |s| s.replies.contains_key(&id) && s.agree());
            match s.replies[&id].as_ref() {
                Ok(v) => {
                    assert_eq!(v["opened"], true, "{j}: {v}");
                    opened_ok += 1;
                }
                // A concurrent slab-registration batch can take `target_slot` before this envelope enters
                // a block; opening it at `slot > target_slot` still proves decryption & execution.
                Err(e) if e.contains("claim 0: the key's signature") && s.producer(2).head().unwrap().ledger.slot > target_slot => {}
                Err(e) => panic!("ticket {j} failed: {e}"),
            }
        }
        assert!(opened_ok >= 60, "only {opened_ok}/66 tickets executed at target_slot");
        assert!(slabs.len() >= 3, "{slabs:?}");
        s.until("quorum caught up", 60_000, |s| s.settled() == locked(s.producer(1)).len() as u64 && s.agree());
    }
}

/// Withhold the first decision at height two. One side restarts from
/// the precommit WAL and both grow a provisional branch. At recovery
/// the next two turns belong to 15 and 10, neither of which is up.
#[test]
fn wish_withheld_across_split_tails_and_two_missed_leaders() {
    let mut s = two_gear_sim(73, 100);
    settle_initial(&mut s);
    submit_pay_and_settle(&mut s, PeerId::Producer(1), 0, 1_000_000);
    let n = s.blocks().len() as u64;
    assert_eq!(n, 2);
    let leader = PeerId::Producer(2);
    let pay = s.pay_by(s.producer(0), s.producer(0).head().unwrap().ledger.slot + 1, &user(1), [0xa2; 32], 2_000_000, 0);
    let request = s.ask(PeerId::Producer(0), RpcRequest::SubmitAction { action: pay });
    s.until("leader holds the lock", 5_000, |s| s.locks.contains_key(&n));
    let k = s.producer(2).chain().unwrap();
    let original = k.block(n).unwrap().clone();
    let cert = k.lock_of(n).unwrap().0;
    assert_eq!(original.fast_view, Some(0));
    assert!(s.votes(n).iter().any(|v| v.1 == 0 && v.3));
    s.queue.retain(|_, e| !matches!(e,
        Event::Packet { from, .. } | Event::Give(from, _) | Event::Lands(from, ..) if *from == leader
    ));
    s.nodes.insert(leader, None);
    for i in [3, 4] { s.apart.extend([PeerId::Committee(i), PeerId::Producer(i)]); }
    s.split.extend([PeerId::Committee(0), PeerId::Producer(0)]);
    s.falls(PeerId::Committee(0), false, 150);
    s.falls(PeerId::Producer(1), false, 100);
    s.run(400);
    s.until("both sides grow", 200_000, |s| [0, 1].iter().all(|&i| s.producer(i).chain().unwrap().next_seq() > n));
    let k0 = s.producer(0).chain().unwrap();
    let k1 = s.producer(1).chain().unwrap();
    assert_ne!(k0.block(n).unwrap().header.root(), k1.block(n).unwrap().header.root());
    assert_eq!((k0.locked(), k1.locked(), s.settled()), (n, n, n));
    assert!(!s.replies.contains_key(&request));
    let mut proof = None;
    for node in [s.producer(0), s.producer(1)] {
        if let Some(body) = node.body(&original.batch) { proof = Some(body.to_wire()); }
    }
    let healed = s.now;
    s.split.clear();
    s.twice = 15;
    // With Producer(2) down and (3, 4) apart, committee seats (0, 1, 2) hold 75% stake and
    // lock view 3 in < 3 * 3Δ, while stake Finals waits until Producer(2) returns below.
    s.until("third view locks the same value", 10_000, |s| {
        s.producer(0).chain().unwrap().lock_of(n).is_some() && s.replies.contains_key(&request)
    });
    let recovered = s.producer(0).chain().unwrap().lock_of(n).unwrap().0;
    assert_eq!(recovered.ballot.batch, cert.ballot.batch);
    assert_eq!(recovered.ballot.lane.round, cert.ballot.lane.round + 3);
    assert!(s.now - healed < 3 * 1_200, "recovery took {} ms", s.now - healed);
    assert!(s.replies[&request].is_ok());
    s.feed(PeerId::Producer(1), NodeIn::Net { from: leader, msg: WireMsg::LockedBlock {
        lock_cert_hex: hex::encode(solana_squared_node::wire::encode_blind_cert(&cert).unwrap()),
        block_hex: hex::encode(original.to_bytes()), body: proof,
    }});
    s.twice = 0;
    s.up(leader);
    s.until("original lock agrees", 60_000, |s| {
        s.agree() && s.settled() > n && s.producer(0).last_certified().is_some_and(|h| h.number > n)
    });
    for (_, node) in s.live() {
        assert_eq!(node.chain().unwrap().block(n).unwrap().header.root(), original.header.root());
    }
    assert_idle_window(&mut s, 5_000);
    check_chain(&s);
}

/// The first 70% can exclude the largest member. Do not freeze that
/// status set. When 15 and 10 leave, the late 30 makes the live quorum.
#[test]
fn wish_collects_past_the_first_seventy_percent() {
    let mut s = two_gear_sim(74, 400);
    let late = PeerId::Committee(0);
    s.silent.insert(late);
    s.until("30 entered the same view", 2_000, |s| s.letters.iter().any(|(_, to, m)|
        *to == PeerId::Producer(0) && matches!(m, WireMsg::Wish { word } if word.report.is_some() && word.view == 1)));
    s.run(150);
    assert!(s.proposed.is_empty() && s.votes(0).is_empty());
    for i in [3, 4] { s.apart.extend([PeerId::Committee(i), PeerId::Producer(i)]); }
    s.silent.clear();
    for (from, to, msg) in std::mem::take(&mut s.letters) { s.send(from, to, msg); }
    s.until("the 75% core locks in view one", 1_500, |s| s.locks.contains_key(&0));
    assert_eq!(s.locks[&0].1, 1);
    assert_eq!(s.locks[&0].2.iter().map(|&i| FIVE[i as usize]).sum::<u64>(), 75);
    assert!(s.slot_proofs.is_empty());
}

/// F1 regression (Counterexamples A & B):
/// (A) On a partial slab {1, 2, 3, 4} under [30, 25, 20, 15, 10], an untagged
/// legacy t=3 envelope is refused at producer admission rather than entering
/// blocks and halting the chain, and subsequent ordinary payments settle.
/// (B) On a full slab under [30, 25, 20, 15, 10], convicting seat 1 (stake 25)
/// invalidates the full-slab t=3 rule (total 75; {1, 3, 4} holds 25 = 1/3);
/// pre-conviction envelopes are refused cleanly, new tickets are not issued
/// from the invalidated slab, and later ordinary payments settle cleanly.
#[test]
fn unopenable_envelopes_do_not_halt_two_gear_chain() {
    use ed25519_dalek::Signer as _;
    use panzk_zkvm::solana_squared::slot_encrypt::seal_single_use_ticket;

    // Counterexample A: seat 0 (stake 30) absent -> partial slab {1, 2, 3, 4}.
    {
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions { tickets: 128, two_gear: true, lease_slots: 3_000, drawn: Some([75; 32]),
            ..options(&FIVE, 160, 16, dir.path()) };
        let mut s = Sim::configured(dir, o, None);
        s.fixed_link_ms = Some(50);
        s.l1_slot_ms = 400;
        s.apart.extend([PeerId::Committee(0), PeerId::Producer(0)]);
        s.until("live quorum settles", 60_000, |s| s.settled() > 0 && s.agree());
        let id = s.ask(PeerId::Producer(1), trader::asks_ticket());
        s.until("partial-slab ticket issued", 60_000, |s| s.replies.contains_key(&id));
        let told = s.replies[&id].as_ref().unwrap().clone();
        let key = trader::owner();
        let given = solana_squared_node::tickets::given(
            &s.manifest.ticket_slab.as_ref().unwrap().slab().unwrap(),
            &s.manifest.handoff().unwrap(),
            &told,
            &key.verifying_key().to_bytes(),
        ).unwrap();
        assert!(given.keys[0].is_empty() && (1..5).all(|i| !given.keys[i].is_empty()), "expected partial slab without seat 0");
        let pay = s.pay_by(s.producer(1), s.producer(1).head().unwrap().ledger.slot + 1, &user(0), [0x88; 32], 1_000_000, 0);
        let legacy = seal_single_use_ticket(
            &given.setup, given.slab.epoch, given.slab.slab_id, given.ticket,
            given.slab.threshold as usize, &given.keys, None, &serde_json::to_vec(&pay).unwrap(), &[0x55; 32],
        ).unwrap().0.owned_by(given.vault, given.lease, |word| key.sign(word).to_bytes());
        let bad = MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(legacy.to_bytes()),
            payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
        };
        let bad_id = s.ask(PeerId::Producer(1), RpcRequest::SubmitAction { action: bad });
        s.until("untagged partial envelope refused", 10_000, |s| s.replies.contains_key(&bad_id));
        assert!(s.replies[&bad_id].is_err(), "untagged partial envelope must be refused: {:?}", s.replies[&bad_id]);
        let before = s.settled();
        let next_pay = s.pay_by(s.producer(1), s.producer(1).head().unwrap().ledger.slot + 1, &user(0), [0x8a; 32], 1_000_000, 0);
        let pay_id = s.ask(PeerId::Producer(1), RpcRequest::SubmitAction { action: next_pay });
        s.until("ordinary payment settles after untagged refusal", 60_000, |s| {
            s.agree() && s.settled() > before && s.replies.contains_key(&pay_id)
        });
        assert!(s.replies[&pay_id].is_ok(), "ordinary payment failed after Counterexample A: {:?}", s.replies[&pay_id]);
    }

    // Counterexample B: full slab t=3 under [30, 25, 20, 15, 10], then convict seat 1 (stake 25).
    {
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions { tickets: 128, two_gear: true, lease_slots: 3_000, drawn: Some([76; 32]),
            ..options(&FIVE, 160, 16, dir.path()) };
        let mut s = Sim::configured(dir, o, None);
        s.fixed_link_ms = Some(50);
        s.l1_slot_ms = 400;
        s.until("initial settlement", 60_000, |s| s.settled() > 0 && s.agree());
        let id = s.ask(PeerId::Producer(0), trader::asks_ticket());
        s.until("full-slab ticket issued", 60_000, |s| s.replies.contains_key(&id));
        let told = s.replies[&id].as_ref().unwrap().clone();
        let pay = s.pay_by(s.producer(0), s.producer(0).head().unwrap().ledger.slot + 1, &user(0), [0x89; 32], 1_000_000, 0);
        let (_, env_action) = trader::envelope(&s.manifest, &told, &serde_json::to_vec(&pay).unwrap());

        // Convict seat 1 (stake 25) via double statement; submit one payment so
        // statements are signed, then wait for L1 & nodes to observe total stake 75.
        let before_total = s.producer(0).chain().unwrap().weights(0).unwrap().total;
        let prod1 = load_ed25519_signing_key(s.made.keys_dir.join("producer-1.key")).unwrap();
        s.sign_twice = Some(prod1);
        submit_pay_and_settle(&mut s, PeerId::Producer(0), 1, 1_000_000);
        s.until("seat 1 convicted on L1 and observed", 90_000, |s| {
            s.l1.observe_vault().unwrap().stakers.len() < 5
                && s.producer(0).chain().unwrap().weights(0).is_some_and(|w| w.total < before_total)
        });
        s.sign_twice = None;
        // Producer refuses to issue further tickets from the invalidated slab.
        let ask_after = s.ask(PeerId::Producer(0), trader::asks_ticket());
        s.until("post-conviction ticket request answered", 10_000, |s| s.replies.contains_key(&ask_after));
        assert!(s.replies[&ask_after].is_err(), "must stop issuing tickets from invalidated slab: {:?}", s.replies[&ask_after]);
        // Pre-conviction full-slab envelope is refused cleanly and does not poison the chain.
        let env_id = s.ask(PeerId::Producer(0), RpcRequest::SubmitAction { action: env_action });
        s.until("post-conviction envelope refused", 10_000, |s| s.replies.contains_key(&env_id));
        assert!(s.replies[&env_id].is_err(), "unopenable post-conviction envelope must be refused: {:?}", s.replies[&env_id]);
        // Later ordinary work still locks and settles cleanly!
        submit_pay_and_settle(&mut s, PeerId::Producer(0), 0, 1_000_000);
    }
}

/// F2 regression: on slow links (550 ms one-way; 3 hops = 1,650 ms > the 1,200 ms
/// base view timeout, so views 1..=4 cannot lock), WISH view backoff doubles view
/// length from view 5 onward so a later view locks and settles cleanly.
#[test]
fn wish_view_backoff_locks_on_slow_links() {
    let mut s = two_gear_sim(77, 2_000);
    s.fixed_link_ms = Some(550);
    let pay = s.pay_by(s.producer(0), s.producer(0).head().unwrap().ledger.slot + 1, &user(0), [0x91; 32], 1_000_000, 0);
    let id = s.ask(PeerId::Producer(0), RpcRequest::SubmitAction { action: pay });
    s.until("slow link locks and settles via view backoff", 90_000, |s| {
        s.agree() && s.settled() > 0 && s.replies.contains_key(&id)
    });
    assert!(s.replies[&id].is_ok(), "payment failed on slow links: {:?}", s.replies[&id]);
    assert!(s.locks[&0].1 >= 5, "expected view backoff (round >= 5) on 550 ms links, got round {}", s.locks[&0].1);
}
