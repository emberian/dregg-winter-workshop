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

    // Take away 55% of voting stake. Let the primary deliver its
    // proposal to the rest before cutting both producers off as well.
    s.apart.extend([PeerId::Committee(0), PeerId::Committee(1)]);

    // Submit pending work to an online producer (Producer 2) during the outage.
    let u = user(0);
    let pay_amt = 2_000_000;
    let before_bal = s.lamports(&u);
    let action = s.pay_by(s.producer(2), s.producer(2).head().unwrap().ledger.slot + 1, &u, [0xA1; 32], pay_amt, 0);
    let _req = s.ask(PeerId::Producer(2), RpcRequest::SubmitAction { action });

    // Before `stall_slots` (12 slots = 1,200 ms at 100 ms/slot): no lock and no VRF fallback yet.
    let number = cp_seq + 1;
    s.until("member 2 prevotes the scheduled batch", 600, |s| {
        s.votes(number).iter().any(|v| v.1 == 2 && !v.3)
    });
    let first_round = s.votes(number).iter().find(|v| v.1 == 2 && !v.3).unwrap().2;
    assert!(s.proposed[&first_round].values().any(|b| b.fast_view.is_some()));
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
    // The same member has recovered its stand from the WAL. This time
    // its prevote is for a lottery block, in a strictly later round.
    s.until("restarted member prevotes in the lottery suffix", 30_000, |s| {
        s.votes(number).iter().any(|v| v.1 == 2 && !v.3 && v.2 > first_round &&
            s.proposed.get(&v.2).is_some_and(|blocks| blocks.values().any(|b| b.fast_view.is_none())))
    });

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

/// `batches` one after another in a network whose settlements take `ms`, with something that happens to producers on the way: who began to settle each of them, and when all are settled.
fn who_settles(ms: u64, batches: usize, every_ms: u64, mut on_the_way: impl FnMut(&mut Sim)) -> (Sim, Vec<Vec<(PeerId, u64)>>, u64) {
    let mut s = two_gear_sim(57, 100);
    settle_initial(&mut s);
    s.settles_in = ms;
    let (first, began) = (s.blocks().len(), s.now);
    for _ in 0..batches {
        let n = s.blocks().len();
        s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
        s.until("one more batch", 120_000, |s| s.blocks().len() > n);
        let end = s.now + every_ms;
        while s.now < end {
            on_the_way(&mut s);
            s.run(TICK);
        }
    }
    let end = s.now + 2_000_000;
    while (s.settled() as usize) < first + batches {
        assert!(s.now < end, "batch {} of {} is not settled", s.settled(), first + batches);
        on_the_way(&mut s);
        s.run(TICK);
    }
    let all: Vec<_> = (first..first + batches).map(|n| s.begun.get(&(n as u64)).cloned().unwrap_or_default()).collect();
    let took = s.now - began;
    println!("settlements of {ms} ms, a batch in {every_ms} ms: {} begun for {batches} batches, all settled after {took} ms; {:?}", all.iter().map(Vec::len).sum::<usize>(), all.iter().map(Vec::len).collect::<Vec<_>>());
    (s, all, took)
}

/// One producer settles a batch, and the next only when that one had its time: also where the batches come faster than they are settled, so that all of them are older than any pause when their turn comes.
#[test]
fn one_producer_settles_a_batch() {
    for (ms, every_ms) in [(3_000, 5_000), (12_000, 5_000), (25_000, 5_000)] {
        let (_, all, _) = who_settles(ms, 10, every_ms, |_| {});
        // Where they take longer than the others give the first of them, those learn it from that one.
        assert!(all.iter().skip(1).all(|b| b.len() == 1), "{all:?}");
    }
}

/// A producer that is gone for good leaves batches of its own to the others, who settle them one after another, and one that goes down amid a settlement does not hold them for long.
#[test]
fn whoever_settles_may_go_away() {
    let gone = std::cell::Cell::new(None);
    let (_, all, _) = who_settles(15_000, 10, 5_000, |s| {
        // Whoever began the third settlement goes down half way, for good.
        if let Some((p, at)) = s.begun.values().nth(2).and_then(|b| b.first().copied()).filter(|_| gone.get().is_none())
            && s.now >= at + 7_000
        {
            s.falls(p, false, 1 << 40);
            gone.set(Some(p));
        }
    });
    let gone = gone.get().expect("somebody went down");
    assert!(all.iter().all(|b| !b.is_empty()), "{all:?}");
    println!("{gone:?} went down; the longest wait for another {} ms", all.iter().filter(|b| b.len() > 1).map(|b| b[1].1 - b[0].1).max().unwrap_or(0));
    assert!(all.iter().map(Vec::len).sum::<usize>() <= all.len() + 4, "{all:?}");
}

/// A producer whose purse is empty goes on making batches and settles none. Where batches wait in a queue, the others give it its time twice and not each time.
#[test]
fn nobody_waits_each_time_for_one_that_cannot_settle() {
    let broke = PeerId::Producer(3);
    let (s, all, _) = who_settles(12_000, 20, 5_000, |s| drop(s.broke.insert(broke)));
    let first = s.blocks().len() - all.len();
    let its: Vec<_> = (0..all.len()).filter(|i| PeerId::Producer(who(&s, &s.blocks()[first + i].producer) as u32) == broke).collect();
    // From when it began to when the first of the others did.
    let waits: Vec<u64> = its.iter().map(|i| all[*i].iter().find(|b| b.0 != broke).unwrap().1.saturating_sub(all[*i][0].1)).collect();
    println!("its batches {its:?}, and the others began after {waits:?} ms");
    assert!(its.len() > 2 && waits.iter().skip(2).all(|w| *w < 1_000), "{waits:?}");
}
