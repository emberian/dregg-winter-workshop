// SPDX-License-Identifier: AGPL-3.0-or-later
//! Standalone integration tests for `(t, N)` zero-depth-leak clamped price-only dark clearing
//! (`panzk_zkvm::solana_squared::flow_zero_leak`).

use std::collections::BTreeSet;

use panzk_zkvm::solana_squared::flow_curve::{
    FlowBatchAccumulator, FlowBatchAggregate, FlowEpochKey, FlowError, FlowKeyDeal, FlowOrderSpec,
    FlowSide, encrypt_flow_limit_order, reconstruct_excess_demand,
};
use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, FlowLadder, FlowPayee, KeeperFillCap, clearing_fee, clearing_tick};
use panzk_zkvm::solana_squared::flow_zero_leak::{
    CoordStep, MAX_BATCH_ORDERS, MAX_PHASE1_AND_GATES, MAX_PHASE2_AND_GATES, MAX_QUORUM_SEATS,
    ZeroLeakCandidate, ZeroLeakClearingCert, ZeroLeakCoordinator, ZeroLeakSeatSession,
    ZeroLeakSeatStock, deal_zero_leak_prep, deal_zero_leak_stock, retarget_deal_for_transcript,
    run_zero_leak_clearing, run_zero_leak_clearing_with_stock, run_zero_leak_clearing_with_tape,
    sample_raw_tape, sign_round_reply_with_secret, simulate_zero_leak_transcript, verify_search_bits,
    zero_leak_context,
};

const PAYEE: FlowPayee = FlowPayee {
    money_owner: [0x71; 32],
    goods_owner: [0x72; 32],
    salt: [0x73; 24],
};

fn make_batch(
    key: &FlowEpochKey,
    venue: [u8; 32],
    ladder: &FlowLadder,
    seq: u64,
    specs: &[FlowOrderSpec],
) -> FlowBatchAggregate {
    let mut acc = FlowBatchAccumulator::new();
    for (i, &spec) in specs.iter().enumerate() {
        let collateral = ladder.collateral(spec.side, spec.limit_tick).unwrap();
        let cap = KeeperFillCap {
            venue_id: venue,
            spec,
            collateral_per_lot: collateral,
            amount: spec.lot_qty * collateral,
            owner: [i as u8; 32],
            salt: [(i as u8) ^ 0x5a; 24],
            to: PAYEE,
        };
        let note = cap.escrow(&[0x11; 32], &[0x22; 32]);
        let mut seed = [0u8; 32];
        seed[..8].copy_from_slice(&seq.to_le_bytes());
        seed[8] = i as u8;
        let (ct, _) = encrypt_flow_limit_order(key, venue, spec, collateral, note, PAYEE, &seed).unwrap();
        acc.push(&ct).unwrap();
    }
    acc.finish(specs.len() as u32).unwrap()
}

#[test]
fn zero_leak_clearing_matches_full_256_tick_clearing_across_rosters_and_modes() {
    use FlowSide::{Buy, Sell};
    let fresh = || FlowKeyDeal::deal_seeded([0x41; 32], 4, 3, 0, 0).unwrap();
    let (base_deal, zl_deal) = (fresh(), fresh());
    let predealt = || FlowKeyDeal::deal_seeded([0x42; 32], 12, 9, 200, 2).unwrap();
    let (slab_base, slab_zl) = (predealt(), predealt());
    let venue = [0x88; 32];
    let ladder = FlowLadder { base: 2, step: 1, size: 4 };
    let order = |side, limit_tick, lot_qty| FlowOrderSpec { side, limit_tick, lot_qty };

    let cases: Vec<(u64, bool, Vec<u16>, Vec<FlowOrderSpec>)> = vec![
        (0, false, vec![0, 1, 2], vec![order(Buy, 127, 2), order(Sell, 0, 3)]),
        (1, true, vec![0, 1, 3], vec![order(Buy, 127, 2), order(Sell, 1, 3)]),
        (2, false, vec![0, 2, 3], vec![order(Buy, 80, 50), order(Buy, 60, 30), order(Sell, 50, 40), order(Sell, 60, 20)]),
        (3, true, vec![1, 2, 3], vec![order(Sell, 1, 1), order(Sell, 1, 1)]),
        (4, false, vec![0, 1, 2], vec![order(Sell, 1, 1), order(Sell, 1, 1)]),
        (5, false, vec![0, 1, 2], vec![order(Buy, 1, 2), order(Sell, 0, 2)]),
        (6, true, vec![0, 1, 2], vec![order(Buy, 127, 1 << 30); 48]),
        (7, false, vec![0, 1, 2], vec![order(Buy, 63, 3), order(Sell, 63, 6)]),
        (8, true, vec![0, 1, 2], vec![order(Buy, 127, 2), order(Buy, 64, 5), order(Sell, 64, 2)]),
        (200, false, (0..9).collect(), vec![order(Buy, 91, 7), order(Sell, 13, 4)]),
        (201, true, (3..12).collect(), vec![order(Buy, 91, 7), order(Sell, 13, 4)]),
    ];

    for (seq, reserve, roster, specs) in cases {
        let (b_deal, z_deal) = if seq >= 200 { (&slab_base, &slab_zl) } else { (&base_deal, &zl_deal) };
        let agg = make_batch(&b_deal.epoch_key, venue, &ladder, seq, &specs);

        let shares: Vec<_> = roster.iter().map(|&i| b_deal.seat_secrets[usize::from(i)].partial_decrypt(&agg, seq).unwrap()).collect();
        let curve = reconstruct_excess_demand(&b_deal.epoch_key, &agg, seq, &shares).unwrap();
        let ref_tick = clearing_tick(&curve);
        let ref_clears = if reserve { FlowClear::clearings(&ladder, &curve) } else { FlowClear::candidates(&ladder, &curve) };
        let ref_cands: Vec<ZeroLeakCandidate> = ref_clears
            .into_iter()
            .map(|c| ZeroLeakCandidate { clear: c, bought_grains: c.bought(&curve), sold_grains: c.sold(&curve) })
            .collect();

        let mut prep_seed = [0x99; 32];
        prep_seed[..8].copy_from_slice(&seq.to_le_bytes());
        let (cert, _transcript, _tape) =
            run_zero_leak_clearing(z_deal, &roster, &agg, seq, &ladder, reserve, &prep_seed).unwrap();

        let wire = cert.to_bytes();
        let decoded = ZeroLeakClearingCert::from_bytes(&wire).unwrap();
        assert_eq!(decoded, cert);
        decoded.verify(&z_deal.epoch_key, &agg, seq, &ladder, reserve).unwrap();

        assert_eq!(cert.outcome.tick, ref_tick, "seq={seq}");
        assert_eq!(cert.outcome.matched_lots, curve.clearable_volume_at(usize::from(ref_tick)), "seq={seq}");
        assert_eq!(cert.outcome.candidates, ref_cands, "seq={seq}");
        assert_eq!(cert.outcome.fee_lots, reserve.then_some(curve.buy_demand_by_tick[0]), "seq={seq}");
        if let Some(lots) = cert.outcome.fee_lots {
            assert_eq!(
                clearing_fee(lots, false),
                clearing_fee(curve.buy_demand_by_tick[0], true),
                "seq={seq}"
            );
        }
        assert!(verify_search_bits(ref_tick, &cert.search_bits));
    }

    // Conflicting full-share release after zero-leak clearing MUST be refused by every seat!
    let agg = make_batch(&zl_deal.epoch_key, venue, &ladder, 2, &[order(Buy, 80, 50), order(Sell, 50, 40)]);
    assert_eq!(zl_deal.seat_secrets[0].partial_decrypt(&agg, 2), Err(FlowError::ConflictingRelease));
}

#[test]
fn formal_whale_wall_bijection_proves_zero_distinguisher_advantage() {
    use FlowSide::{Buy, Sell};
    let deal_a = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
    let deal_b = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
    let deal_sim_a = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
    let deal_sim_b = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
    let venue = [0xAB; 32];
    let ladder = FlowLadder { base: 10, step: 2, size: 8 };
    let roster = [0u16, 1, 2];
    let seq = 77u64;
    let order = |side, limit_tick, lot_qty| FlowOrderSpec { side, limit_tick, lot_qty };

    let batch_whales = vec![
        order(Buy, 10, 100_000),
        order(Sell, 115, 250_000),
        order(Buy, 80, 50),
        order(Buy, 60, 30),
        order(Sell, 50, 40),
        order(Sell, 60, 20),
    ];
    let batch_decoys = vec![
        order(Buy, 25, 1),
        order(Sell, 95, 2),
        order(Buy, 120, 50),
        order(Buy, 60, 30),
        order(Sell, 5, 40),
        order(Sell, 60, 20),
    ];

    let agg_a = make_batch(&deal_a.epoch_key, venue, &ladder, seq, &batch_whales);
    let agg_b = make_batch(&deal_b.epoch_key, venue, &ladder, seq, &batch_decoys);

    let (cert_a, transcript_a, tape_a) =
        run_zero_leak_clearing(&deal_a, &roster, &agg_a, seq, &ladder, false, &[0xCC; 32]).unwrap();
    assert_eq!(cert_a.outcome.tick, 60);
    assert_eq!(cert_a.outcome.matched_lots, 60);
    assert_eq!(cert_a.outcome.fee_lots, None);
    println!(
        "phase1_beaver_openings={}, phase2_beaver_openings={}",
        transcript_a.phase1_beaver_openings.len(),
        transcript_a.phase2_beaver_openings.len()
    );

    let tape_b = retarget_deal_for_transcript(
        &FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap(),
        &roster,
        &agg_b,
        seq,
        &ladder,
        false,
        &transcript_a,
        tape_a.delta_mac,
        tape_a.alpha_q1,
    )
    .unwrap();
    let (cert_b, transcript_b) =
        run_zero_leak_clearing_with_tape(&deal_b, &roster, &agg_b, seq, &ladder, false, &[0xDD; 32], &tape_b).unwrap();
    assert_eq!(transcript_b, transcript_a);
    assert_eq!(cert_b.outcome, cert_a.outcome);
    assert_eq!(cert_b.search_bits, cert_a.search_bits);

    // Blind simulator retargeted onto BOTH books reproduces bit-for-bit identical transcripts!
    let sim_t = simulate_zero_leak_transcript(&[0xEE; 32], &cert_a.outcome);
    let sim_tape_a = retarget_deal_for_transcript(
        &FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap(),
        &roster,
        &agg_a,
        seq,
        &ladder,
        false,
        &sim_t,
        tape_a.delta_mac,
        tape_a.alpha_q1,
    )
    .unwrap();
    let sim_tape_b = retarget_deal_for_transcript(
        &FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap(),
        &roster,
        &agg_b,
        seq,
        &ladder,
        false,
        &sim_t,
        tape_a.delta_mac,
        tape_a.alpha_q1,
    )
    .unwrap();
    let (_, real_from_sim_a) =
        run_zero_leak_clearing_with_tape(&deal_sim_a, &roster, &agg_a, seq, &ladder, false, &[0x12; 32], &sim_tape_a).unwrap();
    let (_, real_from_sim_b) =
        run_zero_leak_clearing_with_tape(&deal_sim_b, &roster, &agg_b, seq, &ladder, false, &[0x34; 32], &sim_tape_b).unwrap();
    assert_eq!(real_from_sim_a, sim_t);
    assert_eq!(real_from_sim_b, sim_t);
}

#[test]
fn dealer_stock_privacy_single_use_failover_redaction_and_lean_bounds() {
    use FlowSide::{Buy, Sell};
    let deal = FlowKeyDeal::deal_seeded([0x61; 32], 4, 3, 0, 0).unwrap();
    let rosters = ZeroLeakSeatStock::all_rosters(4, 3);
    assert_eq!(rosters, vec![vec![0, 1, 2], vec![0, 1, 3], vec![0, 2, 3], vec![1, 2, 3]]);

    let stocks_a = deal_zero_leak_stock(&[0xA1; 32], 4, &rosters, 2, false, MAX_PHASE1_AND_GATES, MAX_PHASE2_AND_GATES).unwrap();
    let stocks_b = deal_zero_leak_stock(&[0xB2; 32], 4, &rosters, 2, false, MAX_PHASE1_AND_GATES, MAX_PHASE2_AND_GATES).unwrap();

    let mut loaded_a: Vec<ZeroLeakSeatStock> = stocks_a
        .iter()
        .map(|s| ZeroLeakSeatStock::from_bytes(&s.to_bytes()).expect("valid stock bytes"))
        .collect();
    let mut loaded_b: Vec<ZeroLeakSeatStock> = stocks_b
        .iter()
        .map(|s| ZeroLeakSeatStock::from_bytes(&s.to_bytes()).expect("valid stock bytes"))
        .collect();

    // Redacted Debug check: secret material must NEVER appear in `{:?}` output!
    let dbg_stock = format!("{:?}", loaded_a[0]);
    assert!(!dbg_stock.contains("delta_mac") && !dbg_stock.contains("seat_seed"), "{dbg_stock}");
    let raw_tape = sample_raw_tape(&[0xD1; 32], &[0xD2; 32], false, 4, 4);
    let dbg_tape = format!("{:?}", raw_tape);
    assert!(!dbg_tape.contains(&raw_tape.delta_mac.to_string()) && !dbg_tape.contains("delta_mac"), "{dbg_tape}");

    // Two independent dealer seeds yield completely different shares (zero public-seed derivation).
    let prep_a0 = loaded_a[0].take_slot(&[0, 1, 2], 1).unwrap();
    let prep_b0 = loaded_b[0].take_slot(&[0, 1, 2], 1).unwrap();
    assert_ne!(prep_a0.delta_mac, prep_b0.delta_mac);
    assert_ne!(prep_a0.alpha_q1, prep_b0.alpha_q1);
    assert_ne!(prep_a0.gap_masks[0].value_q1, prep_b0.gap_masks[0].value_q1);
    assert!(!format!("{:?}", prep_a0).contains(&prep_a0.delta_mac.to_string()));

    // Single-use enforcement & `.used` journal replay after reload.
    assert_eq!(loaded_a[0].take_slot(&[0, 1, 2], 1).unwrap_err(), FlowError::ConflictingRelease);
    let mut reloaded = ZeroLeakSeatStock::from_bytes(&stocks_a[0].to_bytes()).unwrap();
    let mut used = BTreeSet::new();
    used.insert(ZeroLeakSeatStock::slot_tag(&[0, 1, 2], 1));
    reloaded.apply_used_tags(&used);
    assert!(!reloaded.has_slot(&[0, 1, 2], 1));
    assert_eq!(reloaded.take_slot(&[0, 1, 2], 1).unwrap_err(), FlowError::ConflictingRelease);

    // Live failover on the SAME `FlowKeyDeal`: seats 1 & 2 first start on `[0, 1, 2]` (which stalls
    // when seat 0 drops offline), then immediately fail over to `[1, 2, 3]` on the SAME `(seq, batch_root)`!
    let venue = [0xC3; 32];
    let ladder = FlowLadder { base: 2, step: 1, size: 4 };
    let agg = make_batch(
        &deal.epoch_key,
        venue,
        &ladder,
        10,
        &[
            FlowOrderSpec { side: Buy, limit_tick: 80, lot_qty: 20 },
            FlowOrderSpec { side: Sell, limit_tick: 40, lot_qty: 15 },
        ],
    );
    let root_a = [0x11u8; 50];
    let root_b = [0x22u8; 50];
    assert_ne!(
        zero_leak_context(&deal.epoch_key, &agg, 10, &root_a, &ladder, false, &[0, 1, 2], 0),
        zero_leak_context(&deal.epoch_key, &agg, 10, &root_b, &ladder, false, &[0, 1, 2], 0),
    );
    assert_ne!(
        zero_leak_context(&deal.epoch_key, &agg, 10, &root_a, &ladder, false, &[0, 1, 2], 0),
        zero_leak_context(&deal.epoch_key, &agg, 10, &root_a, &ladder, false, &[0, 1, 2], 1),
    );

    // Attempt 1 on [0, 1, 2] stalls after seats 1 and 2 initialize round 0 (seat 0 silent).
    for &id in &[1u16, 2u16] {
        let prep = loaded_a[usize::from(id)].take_slot(&[0, 1, 2], 0).unwrap();
        let mut seat = ZeroLeakSeatSession::new(
            &deal.seat_secrets[usize::from(id)],
            &deal.epoch_key,
            &agg,
            10,
            root_a,
            ladder,
            false,
            &[0, 1, 2],
            0,
            prep,
        )
        .unwrap();
        let _r0 = seat.step(&[]).unwrap();
    }
    // Attempt 2 on [1, 2, 3] succeeds cleanly on the SAME `deal` (`FlowSeatSecret`s 1 and 2 reused)!
    let (cert_failover, _) = run_zero_leak_clearing_with_stock(
        &deal, &mut loaded_a, &[1, 2, 3], 0, &agg, 10, root_a, &ladder, false,
    )
    .unwrap();
    assert_eq!(cert_failover.outcome.matched_lots, 15);
    // Conflicting batch_root on the same seq MUST still be rejected!
    let prep_conflict = loaded_a[1].take_slot(&[1, 2, 3], 1).unwrap();
    assert_eq!(
        ZeroLeakSeatSession::new(&deal.seat_secrets[1], &deal.epoch_key, &agg, 10, root_b, ladder, false, &[1, 2, 3], 1, prep_conflict).err(),
        Some(FlowError::ConflictingRelease)
    );
    // Conflicting legacy full-share release on the same seq MUST still be rejected!
    assert_eq!(deal.seat_secrets[1].partial_decrypt(&agg, 10), Err(FlowError::ConflictingRelease));

    // Lean arithmetic bounds enforcement: `49` orders and `1025` seats rejected before MPC.
    let mut oversized_agg = agg.clone();
    oversized_agg.order_count = MAX_BATCH_ORDERS + 1;
    assert_eq!(
        ZeroLeakCoordinator::new(deal.epoch_key.clone(), &oversized_agg, 11, root_a, ladder, false, vec![0, 1, 2], 0).err(),
        Some(FlowError::InvalidParameters)
    );
    assert_eq!(cert_failover.verify(&deal.epoch_key, &oversized_agg, 10, &ladder, false), Err(FlowError::InvalidParameters));
    let huge_roster: Vec<u16> = (0..=(MAX_QUORUM_SEATS as u16)).collect();
    assert_eq!(deal_zero_leak_prep(&[0x55; 32], &[0x66; 32], &huge_roster, false, 1, 1).err(), Some(FlowError::InvalidParameters));
    assert_eq!(
        deal_zero_leak_stock(&[0x55; 32], (MAX_QUORUM_SEATS as u16) + 1, &[vec![0, 1]], 1, false, 1, 1).err(),
        Some(FlowError::InvalidParameters)
    );
}

#[test]
fn active_spdz_mac_aborts_on_single_bit_tampering() {
    use FlowSide::{Buy, Sell};

    let deal = FlowKeyDeal::deal_seeded([0x66; 32], 4, 3, 0, 0).unwrap();
    let venue = [0x99; 32];
    let ladder = FlowLadder { base: 2, step: 1, size: 4 };
    let roster = [0u16, 1, 2];
    let seq = 5u64;
    let batch_root = [0x33u8; 50];
    let agg = make_batch(
        &deal.epoch_key,
        venue,
        &ladder,
        seq,
        &[
            FlowOrderSpec { side: Buy, limit_tick: 80, lot_qty: 10 },
            FlowOrderSpec { side: Sell, limit_tick: 40, lot_qty: 10 },
        ],
    );
    let context = zero_leak_context(&deal.epoch_key, &agg, seq, &batch_root, &ladder, false, &roster, 0);
    let (preps, _) = deal_zero_leak_prep(&[0x77; 32], &context, &roster, false, MAX_PHASE1_AND_GATES, MAX_PHASE2_AND_GATES).unwrap();
    let mut seats: Vec<ZeroLeakSeatSession> = roster
        .iter()
        .zip(preps)
        .map(|(&id, p)| ZeroLeakSeatSession::new(&deal.seat_secrets[usize::from(id)], &deal.epoch_key, &agg, seq, batch_root, ladder, false, &roster, 0, p).unwrap())
        .collect();
    let mut coord = ZeroLeakCoordinator::new(deal.epoch_key.clone(), &agg, seq, batch_root, ladder, false, roster.to_vec(), 0).unwrap();

    let mut incoming = Vec::new();
    let mut aborted = false;
    for round in 0..100u16 {
        let mut next = None;
        for (idx, seat) in seats.iter_mut().enumerate() {
            match seat.step(&incoming) {
                Ok(mut reply) => {
                    if round == 2 && idx == 2 {
                        reply.payload[0] ^= 1;
                        reply.signature = sign_round_reply_with_secret(&deal.seat_secrets[2], &context, reply.round, &reply.payload);
                    }
                    match coord.push_reply(reply) {
                        Ok(Some(step)) => next = Some(step),
                        Ok(None) => {}
                        Err(FlowError::InconsistentShareCodeword) => {
                            aborted = true;
                            break;
                        }
                        Err(e) => panic!("unexpected error: {e:?}"),
                    }
                }
                Err(FlowError::InconsistentShareCodeword) => {
                    aborted = true;
                    break;
                }
                Err(e) => panic!("unexpected seat error: {e:?}"),
            }
        }
        if aborted {
            break;
        }
        match next.unwrap() {
            CoordStep::Broadcast { next_incoming, .. } => incoming = next_incoming,
            CoordStep::Finished { .. } => panic!("tampered execution must never certify"),
        }
    }
    assert!(aborted, "SPDZ GF(2^128) MAC check MUST detect the 1-bit tamper and abort before signing");
}
