// SPDX-License-Identifier: AGPL-3.0-or-later
//! The launch as a ledger library, over several batches: one escrow through both sides of the curve, a resting
//! ceiling's price cap, what a retired prefix pays back after a fill and after graduation, and which of the
//! locked orders a batch refuses.

#![forbid(unsafe_code)]

use std::sync::mpsc::{self, Receiver, Sender};

use panzk_ledger::solana_squared::compact_dark_order::{CompactMarket, Hash, KeeperMintCap, OrderTerms, OrderWitness};
use panzk_ledger::solana_squared::confidential_bonding_launch::{ConfidentialCurveParams, ConfidentialLaunchVenue, CurveBorder, LaunchAuctionWindow, LaunchOrder, launch_fee_note};
use panzk_ledger::solana_squared::flow_curve::{FLOW_TICKS, FlowSide};
use panzk_ledger::solana_squared::flow_keeper::{CLEARING_FEE, GRAINS};
use panzk_ledger::solana_squared::stealth_ceiling_session::{Error as StealthError, Horizon, PriceLadder, SharedOffer, StealthBatchClear, StealthCeilingTerms, StealthCeilingTracker, TrioChannel, TrioSeat, share_ceiling};

const LAMPORT_PER_SOL: u64 = 1_000_000_000;
const USD_PER_SOL: u64 = 200;

fn uid_hash(tag: u8, seq: u64) -> Hash {
    let mut h = [0u8; 32];
    h[0] = tag;
    h[1..9].copy_from_slice(&seq.to_le_bytes());
    for (i, slot) in h[9..].iter_mut().enumerate() {
        *slot = tag.wrapping_add((seq as u8).wrapping_mul((i as u8) + 3));
    }
    h
}

fn uid_salt(tag: u8, seq: u64) -> [u8; 24] {
    let mut s = [0u8; 24];
    s[0] = tag;
    s[1..9].copy_from_slice(&seq.to_le_bytes());
    for (i, slot) in s[9..].iter_mut().enumerate() {
        *slot = tag ^ (seq as u8).wrapping_add((i as u8) * 7 + 1);
    }
    s
}

fn to_price_ladder(ticks: &[CurveBorder; FLOW_TICKS]) -> PriceLadder {
    PriceLadder {
        prices: std::array::from_fn(|i| ticks[i].price),
        size: 1,
    }
}

fn build_launch_order(
    market: &CompactMarket,
    ticks: &[CurveBorder; FLOW_TICKS],
    side: FlowSide,
    limit_tick: u8,
    lots: u64,
    passive_cow_only: bool,
    seq: u64,
) -> LaunchOrder {
    let witness = OrderWitness {
        side,
        limit_tick,
        flags: 0,
        lots,
        blinding: uid_hash(0xA1, seq),
    };
    build_launch_order_from_witness(market, ticks, witness, passive_cow_only, seq)
}

fn build_launch_order_from_witness(
    market: &CompactMarket,
    ticks: &[CurveBorder; FLOW_TICKS],
    witness: OrderWitness,
    passive_cow_only: bool,
    seq: u64,
) -> LaunchOrder {
    let unit_price = match witness.side {
        FlowSide::Buy => ticks[usize::from(witness.limit_tick)].price,
        FlowSide::Sell => 1,
    };
    let collateral_per_lot = unit_price * GRAINS;
    let escrow_amount = witness.lots * collateral_per_lot;
    let mut cap = KeeperMintCap {
        collateral_per_lot,
        escrow_amount,
        fee_cm: [0u8; 32],
        money_owner: uid_hash(0xB1, seq),
        goods_owner: uid_hash(0xB2, seq),
        salt_out: uid_salt(0xC1, seq),
        escrow_owner: uid_hash(0xD1, seq),
        salt_in: uid_salt(0xE1, seq),
    };
    let mut terms = OrderTerms {
        witness,
        cap: cap.clone(),
    };
    if terms.witness.side == FlowSide::Buy && !passive_cow_only {
        let fee_note = launch_fee_note(market, &terms).expect("launch fee note");
        cap.fee_cm = fee_note.commitment();
        terms.cap.fee_cm = cap.fee_cm;
    }
    let escrow_cm = terms.escrow_note(market).commitment();
    LaunchOrder {
        terms,
        escrow_cm,
        passive_cow_only,
    }
}


struct MpscTrioLink {
    out: Sender<Vec<u64>>,
    incoming: Receiver<Vec<u64>>,
}

impl TrioChannel for MpscTrioLink {
    fn exchange(&mut self, to_previous: u64) -> Result<u64, StealthError> {
        Ok(self.exchange_layer(vec![to_previous])?[0])
    }

    fn exchange_layer(&mut self, words: Vec<u64>) -> Result<Vec<u64>, StealthError> {
        self.out.send(words).map_err(|_| StealthError::Share)?;
        self.incoming.recv().map_err(|_| StealthError::Share)
    }
}

type Seats = [(StealthCeilingTracker, TrioSeat<MpscTrioLink>); 3];

fn start_trio(market: &CompactMarket, locked: &PriceLadder, terms: &StealthCeilingTerms) -> Seats {
    replacement_trio(market, locked, terms, 0)
}

fn replacement_trio(
    market: &CompactMarket,
    locked: &PriceLadder,
    terms: &StealthCeilingTerms,
    generation: u64,
) -> Seats {
    let trackers = share_ceiling(market, locked, terms).unwrap();
    let (tx, rx): (Vec<_>, Vec<_>) = (0..3).map(|_| mpsc::channel()).unzip();
    let mut inputs = trackers.into_iter().zip(rx);
    let cm = terms.escrow_cm(market, locked);
    let edges = [
        uid_hash(0x71, 1 + 3 * generation),
        uid_hash(0x72, 2 + 3 * generation),
        uid_hash(0x73, 3 + 3 * generation),
    ];
    std::array::from_fn(|i| {
        let (tracker, incoming) = inputs.next().unwrap();
        let prev = (i + 2) % 3;
        let link = MpscTrioLink {
            out: tx[prev].clone(),
            incoming,
        };
        (tracker, TrioSeat::new(i, &cm, edges[prev], edges[i], link).unwrap())
    })
}

fn offers(seats: &mut Seats) -> [SharedOffer; 3] {
    std::thread::scope(|scope| {
        let jobs: Vec<_> = seats
            .iter_mut()
            .map(|(track, seat)| scope.spawn(move || track.offer(seat).unwrap()))
            .collect();
        let mut it = jobs.into_iter();
        std::array::from_fn(|_| it.next().unwrap().join().unwrap())
    })
}

fn advance_trio(seats: Seats, row: StealthBatchClear) -> Seats {
    std::thread::scope(|scope| {
        let jobs =
            seats.map(|(track, mut seat)| scope.spawn(move || (track.advance(&mut seat, row).unwrap(), seat)));
        jobs.map(|j| j.join().unwrap())
    })
}

#[test]
fn confidential_launchpad_one_escrow_ledger_both_sides() {
    for side in [FlowSide::Sell, FlowSide::Buy] {
        let params = ConfidentialCurveParams {
            virtual_sol: 128_000_000,
            virtual_tokens: 1_000_000,
            total_supply: 1_000_000,
            max_creator_bps: 1000,
            min_cliff_epochs: 3,
            graduation_sol_target: u64::MAX,
            min_stealth_crowd: 2,
        };
        let mut venue = ConfidentialLaunchVenue::init_fair_launch([7; 50], params, 10, None).unwrap();
        let market = venue.market();
        let boot = build_launch_order(
            &market,
            &venue.build_128_tick_border().unwrap(),
            FlowSide::Buy,
            127,
            500,
            false,
            1,
        );
        venue.apply_dark_cow_clearing(0, 0, 10, &[boot]).unwrap();
        let initial = venue.reserves();
        let ticks = venue.build_128_tick_border().unwrap();
        let ladder = to_price_ladder(&ticks);
        let t = StealthCeilingTerms {
            order: build_launch_order(&market, &ticks, side, 64, 4, true, 2).terms,
            start_batch: 1,
            horizon_batches: 8,
            max_lots_per_batch: 4,
            passive_cow_only: true,
        };
        let cm = t.escrow_cm(&market, &ladder);
        let mut seats = start_trio(&market, &ladder, &t);
        let allocation = LaunchAuctionWindow::lock(venue.batch_id(), &[(cm, true)]).unwrap();
        venue.lock_ceiling(&allocation, 1, cm, t.clone()).unwrap();
        assert!(venue.retire_ceiling(1, Some(&allocation)).is_err());
        let mut notes = std::collections::BTreeSet::new();
        let opposing = if side == FlowSide::Sell {
            FlowSide::Buy
        } else {
            FlowSide::Sell
        };
        let mut tape = Vec::new();
        for b in 1..=8 {
            if b == 6 {
                // Replace a withheld trio after a fill using a fresh sharing
                // of the original intent. No new lock or payout is authorized.
                seats = tape
                    .iter()
                    .copied()
                    .fold(replacement_trio(&market, &ladder, &t, 1), advance_trio);
            }
            let v = offers(&mut seats);
            let mut orders = vec![];
            if b == 5 {
                for id in [3, 4] {
                    orders.push(build_launch_order(&market, &ticks, opposing, 64, 1, false, id));
                }
            }
            let mut members = vec![(cm, true)];
            members.extend(orders.iter().map(|o| (o.escrow_cm, false)));
            let locked = LaunchAuctionWindow::lock(venue.batch_id(), &members).unwrap();
            if b == 5 {
                let mut forged = v.clone();
                forged[0].lots[0] ^= 1;
                forged[2].lots[1] ^= 1;
                assert!(venue.clear_with_ceiling(&locked, b, b, 10, &orders, &forged).is_err());
                assert!(venue.clear_with_ceiling(&locked, b, b, 10, &[], &v).is_err());
            }
            let result = venue.clear_with_ceiling(&locked, b, b, 10, &orders, &v).unwrap();
            assert_eq!(venue.reserves(), initial);
            assert_eq!(result.entries.len(), orders.len());
            for (o, entry) in orders.iter().zip(&result.entries) {
                assert_eq!(entry.escrow_cm, o.escrow_cm);
                assert_eq!(entry.filled_grains, GRAINS);
                assert!(notes.insert(entry.out_money_cm) && notes.insert(entry.out_goods_cm));
            }
            let row = StealthBatchClear {
                batch: b,
                clear: result.clear,
                k_passive_buy: result.k_passive_buy,
                k_passive_sell: result.k_passive_sell,
                crowd_ok: result.crowd_ok,
            };
            tape.push(row);
            seats = advance_trio(seats, row);
        }
        assert_eq!(notes.len(), 4);
        let n = 2 * GRAINS;
        let claim = Horizon {
            remaining_grains: n,
            money: n * ladder.prices[64],
            goods: n,
        }
        .notes(&market, &t);
        // A missing final share likewise permits deterministic replay by a
        // replacement trio. Only the fixed book can authorize its result.
        drop(seats);
        let recovered = tape
            .into_iter()
            .fold(replacement_trio(&market, &ladder, &t, 2), advance_trio);
        let shares = recovered.map(|(s, _)| s.finish().unwrap());
        assert!(venue.close_ceiling(8, shares.clone(), claim).is_err());
        assert!(venue.close_ceiling(9, shares.clone(), [claim[1], claim[0]]).is_err());
        assert_eq!(
            venue.ceiling_holds(),
            (u128::from(n * ladder.prices[64]), u128::from(n))
        );
        let pair = if side == FlowSide::Buy {
            venue.retire_ceiling(9, None).unwrap();
            let p = venue.redeem_retired(cm, 9).unwrap();
            assert!(venue.redeem_retired(cm, 9).is_err());
            p
        } else {
            venue.close_ceiling(9, shares.clone(), claim).unwrap()
        };
        assert_eq!(venue.ceiling_holds(), (0, 0));
        assert!(notes.insert(pair[0]) && notes.insert(pair[1]));
        assert_eq!(notes.len(), 6);
        assert!(venue.close_ceiling(9, shares, claim).is_err());
        let mut timed = t.clone();
        timed.start_batch = 9;
        timed.order.cap.salt_out[0] ^= 1;
        let id = timed.escrow_cm(&market, &ladder);
        let allocation = LaunchAuctionWindow::lock(venue.batch_id(), &[(id, true)]).unwrap();
        venue.lock_ceiling(&allocation, 9, id, timed.clone()).unwrap();
        // Without a single reply, the slot times out. The venue continues,
        // while a full refund waits for the originally committed height.
        let buy = build_launch_order(&market, &ticks, FlowSide::Buy, 64, 1, false, 12);
        let sell = build_launch_order(&market, &ticks, FlowSide::Sell, 64, 1, false, 13);
        let stale_lock = LaunchAuctionWindow::lock(
            venue.batch_id(),
            &[
                (id, true),
                (buy.escrow_cm, false),
                (sell.escrow_cm, false),
                ([99; 32], false),
            ],
        )
        .unwrap();
        venue.retire_ceiling(10, Some(&stale_lock)).unwrap();
        assert!(venue.apply_dark_cow_clearing(9, 10, 10, &[]).is_err());
        assert!(venue.settle_locked(&allocation, 9, 10, 10, &[]).is_err());
        assert!(
            venue
                .settle_locked(&stale_lock, 9, 10, 10, &[buy.clone(), sell.clone()])
                .is_err()
        );
        let resumed = venue
            .resolve_locked(&stale_lock, 9, 10, 10, &[buy, sell], &[[99; 32]])
            .unwrap();
        assert_eq!(resumed.unopened, vec![[99; 32]]);
        assert_eq!(resumed.entries.len(), 2);
        // A missed slot has put the venue sequence one behind the slot.
        let mut live = t.clone();
        live.start_batch = 10;
        live.order.cap.salt_out[0] ^= 2;
        let live_cm = live.escrow_cm(&market, &ladder);
        let next = LaunchAuctionWindow::lock(venue.batch_id(), &[(live_cm, true)]).unwrap();
        assert!(venue.lock_ceiling(&next, 10, live_cm, live.clone()).is_err());
        venue.lock_ceiling(&next, 11, live_cm, live.clone()).unwrap();
        assert!(venue.retire_ceiling(11, Some(&next)).is_err());
        // Clear two slots late and try to expire the next still-live batch.
        let mut new_seats = start_trio(&market, &ladder, &live);
        venue
            .clear_with_ceiling(&next, 10, 13, 10, &[], &offers(&mut new_seats))
            .unwrap();
        let interrupted =
            LaunchAuctionWindow::lock(venue.batch_id(), &[(live_cm, true), ([88; 32], false)]).unwrap();
        assert!(venue.retire_ceiling(14, Some(&interrupted)).is_err());
        venue.retire_ceiling(15, Some(&interrupted)).unwrap();
        assert!(venue.expire_resumed(&interrupted, 15).is_err());
        assert_eq!(venue.expire_resumed(&interrupted, 16).unwrap(), vec![[88; 32]]);
        assert!(venue.expire_resumed(&interrupted, 17).is_err());
        venue.apply_dark_cow_clearing(12, 17, 10, &[]).unwrap();

        assert!(venue.redeem_retired(id, 16).is_err());
        let (money, goods) = if side == FlowSide::Buy {
            (timed.order.cap.escrow_amount, 0)
        } else {
            (0, timed.order.cap.escrow_amount)
        };
        let refund = Horizon {
            money,
            goods,
            remaining_grains: 4 * GRAINS,
        };
        assert_eq!(venue.redeem_retired(id, 17).unwrap(), refund.notes(&market, &timed));
        assert!(venue.redeem_retired(id, 17).is_err());
        assert!(venue.redeem_retired(live_cm, 18).is_err());
        assert_eq!(venue.redeem_retired(live_cm, 19).unwrap(), refund.notes(&market, &live));
    }
}

#[test]
fn confidential_launchpad_ceiling_price_cap_is_atomic_and_refundable() {
    let params = ConfidentialCurveParams {
        virtual_sol: 2_000_000_000_000,
        virtual_tokens: 200_000,
        total_supply: 1_000_000,
        max_creator_bps: 1000,
        min_cliff_epochs: 3,
        graduation_sol_target: u64::MAX,
        min_stealth_crowd: 2,
    };
    let mut venue = ConfidentialLaunchVenue::init_fair_launch([7; 50], params, 10, None).unwrap();
    let m = venue.market();
    let boot = build_launch_order(
        &m,
        &venue.build_128_tick_border().unwrap(),
        FlowSide::Buy,
        127,
        500,
        false,
        10,
    );
    venue.apply_dark_cow_clearing(0, 0, 10, &[boot]).unwrap();
    let ticks = venue.build_128_tick_border().unwrap();
    let ladder = to_price_ladder(&ticks);
    let t = StealthCeilingTerms {
        order: build_launch_order(&m, &ticks, FlowSide::Sell, 64, 1, true, 11).terms,
        start_batch: 1,
        horizon_batches: 8,
        max_lots_per_batch: 1,
        passive_cow_only: true,
    };
    let cm = t.escrow_cm(&m, &ladder);
    let slot = LaunchAuctionWindow::lock(venue.batch_id(), &[(cm, true)]).unwrap();
    let mut seats = start_trio(&m, &ladder, &t);
    venue.lock_ceiling(&slot, 1, cm, t.clone()).unwrap();
    let wave = build_launch_order(&m, &ticks, FlowSide::Buy, 127, 3347, false, 12);
    let lock = LaunchAuctionWindow::lock(venue.batch_id(), &[(cm, true), (wave.escrow_cm, false)]).unwrap();
    let s = venue
        .clear_with_ceiling(&lock, 1, 1, 10, &[wave], &offers(&mut seats))
        .unwrap();
    assert_eq!(s.k_passive_sell, 0);
    seats = advance_trio(
        seats,
        StealthBatchClear {
            batch: 1,
            clear: s.clear,
            k_passive_buy: 0,
            k_passive_sell: 0,
            crowd_ok: s.crowd_ok,
        },
    );
    let before = venue.reserves();
    let lock = LaunchAuctionWindow::lock(venue.batch_id(), &[(cm, true)]).unwrap();
    assert!(
        venue.build_128_tick_border().unwrap()[64].price
            > panzk_ledger::solana_squared::stealth_ceiling_session::MAX_PRICE
    );
    assert!(
        venue
            .clear_with_ceiling(&lock, 2, 2, 10, &[], &offers(&mut seats))
            .is_err()
    );
    assert_eq!(venue.reserves(), before);
    venue.retire_ceiling(3, Some(&lock)).unwrap();
    venue.settle_locked(&lock, 2, 3, 10, &[]).unwrap();
    let refund = Horizon {
        money: 0,
        goods: GRAINS,
        remaining_grains: GRAINS,
    };
    assert_eq!(venue.redeem_retired(cm, 9).unwrap(), refund.notes(&m, &t));
}

#[test]
fn confidential_launchpad_prefix_refund_after_fill_and_graduation() {
    for graduate in [false, true] {
        let params = ConfidentialCurveParams {
            virtual_sol: 128_000_000,
            virtual_tokens: 1_000_000,
            total_supply: 1_000_000,
            max_creator_bps: 1000,
            min_cliff_epochs: 3,
            graduation_sol_target: 10_000_000,
            min_stealth_crowd: 2,
        };
        let mut venue = ConfidentialLaunchVenue::init_fair_launch([7; 50], params, 10, None).unwrap();
        let m = venue.market();
        let boot = build_launch_order(
            &m,
            &venue.build_128_tick_border().unwrap(),
            FlowSide::Buy,
            127,
            500,
            false,
            10,
        );
        venue.apply_dark_cow_clearing(0, 0, 10, &[boot]).unwrap();
        let ticks = venue.build_128_tick_border().unwrap();
        let l = to_price_ladder(&ticks);
        let t = StealthCeilingTerms {
            order: build_launch_order(&m, &ticks, FlowSide::Sell, 64, 4, true, 11).terms,
            start_batch: 1,
            horizon_batches: 8,
            max_lots_per_batch: 4,
            passive_cow_only: true,
        };
        let cm = t.escrow_cm(&m, &l);
        let slot = LaunchAuctionWindow::lock(venue.batch_id(), &[(cm, true)]).unwrap();
        venue.lock_ceiling(&slot, 1, cm, t.clone()).unwrap();
        let mut seats = start_trio(&m, &l, &t);
        let a = build_launch_order(&m, &ticks, FlowSide::Buy, 64, 1, false, 12);
        let b = build_launch_order(&m, &ticks, FlowSide::Buy, 64, 1, false, 13);
        let lock = LaunchAuctionWindow::lock(
            venue.batch_id(),
            &[(cm, true), (a.escrow_cm, false), (b.escrow_cm, false)],
        )
        .unwrap();
        let row = venue
            .clear_with_ceiling(&lock, 1, 1, 10, &[a, b], &offers(&mut seats))
            .unwrap();
        assert_eq!(row.k_passive_sell, 128);
        let amount = 2 * GRAINS;
        let payout = Horizon {
            remaining_grains: amount,
            goods: amount,
            money: amount * row.clear.price,
        };
        seats = advance_trio(
            seats,
            StealthBatchClear {
                batch: 1,
                clear: row.clear,
                k_passive_buy: 0,
                k_passive_sell: 128,
                crowd_ok: true,
            },
        );
        if graduate {
            let surge = build_launch_order(&m, &ticks, FlowSide::Buy, 127, 500, false, 14);
            let lock =
                LaunchAuctionWindow::lock(venue.batch_id(), &[(cm, true), (surge.escrow_cm, false)]).unwrap();
            let row = venue
                .clear_with_ceiling(&lock, 2, 2, 10, &[surge], &offers(&mut seats))
                .unwrap();
            assert_eq!(row.k_passive_sell, 0);
            assert!(venue.pool().is_some());
            venue.retire_ceiling(3, None).unwrap();
        } else {
            let lock = LaunchAuctionWindow::lock(venue.batch_id(), &[(cm, true)]).unwrap();
            venue.retire_ceiling(3, Some(&lock)).unwrap();
            venue.settle_locked(&lock, 2, 3, 10, &[]).unwrap();
        }
        assert_eq!(
            venue.ceiling_holds(),
            (u128::from(payout.money), u128::from(payout.goods))
        );
        assert!(venue.redeem_retired(cm, 8).is_err());
        assert_eq!(venue.redeem_retired(cm, 9).unwrap(), payout.notes(&m, &t));
        assert_eq!(venue.ceiling_holds(), (0, 0));
        assert!(venue.redeem_retired(cm, 9).is_err());
    }
}

#[test]
fn confidential_launchpad_refuses_only_misfunded_locked_orders() {
    let params = ConfidentialCurveParams {
        virtual_sol: 128_000_000,
        virtual_tokens: 1_000_000,
        total_supply: 1_000_000,
        max_creator_bps: 1000,
        min_cliff_epochs: 3,
        graduation_sol_target: u64::MAX,
        min_stealth_crowd: 2,
    };
    let mut v = ConfidentialLaunchVenue::init_fair_launch([7; 50], params, 10, None).unwrap();
    let m = v.market();
    let ticks = v.build_128_tick_border().unwrap();
    let buy = |id| build_launch_order(&m, &ticks, FlowSide::Buy, 127, 10, false, id);
    let good = buy(1);
    let mut bad = buy(2);
    bad.terms.cap.escrow_amount -= 1;
    bad.escrow_cm = bad.terms.escrow_note(&m).commitment();
    let mut fee = buy(3);
    fee.terms.cap.fee_cm = [0; 32];
    fee.escrow_cm = fee.terms.escrow_note(&m).commitment();
    let lock = LaunchAuctionWindow::lock(
        v.batch_id(),
        &[(good.escrow_cm, false), (bad.escrow_cm, false), (fee.escrow_cm, false)],
    )
    .unwrap();
    let accepted = good.escrow_cm;
    let mut rejected = vec![bad.escrow_cm, fee.escrow_cm];
    rejected.sort();
    let res = v.settle_locked(&lock, 0, 0, 10, &[good, bad, fee]).unwrap();
    assert_eq!(res.entries.len(), 1);
    assert_eq!(res.entries[0].escrow_cm, accepted);
    assert_eq!(res.refused, rejected);
    assert_eq!(res.clearing_fees_collected, 10 * CLEARING_FEE);
}

#[test]
fn confidential_launchpad_conflicts_are_per_member_and_order_independent() {
    let params = ConfidentialCurveParams {
        virtual_sol: 128_000_000,
        virtual_tokens: 1_000_000,
        total_supply: 1_000_000,
        max_creator_bps: 1000,
        min_cliff_epochs: 3,
        graduation_sol_target: u64::MAX,
        min_stealth_crowd: 2,
    };
    let new_venue = || ConfidentialLaunchVenue::init_fair_launch([7; 50], params, 10, None).unwrap();
    let mut v = new_venue();
    let m = v.market();
    let ticks = v.build_128_tick_border().unwrap();
    let buy = |id| build_launch_order(&m, &ticks, FlowSide::Buy, 127, 10, false, id);
    let good = buy(11);
    let fee_a = buy(12);
    let mut fee_b = buy(13);
    fee_b.terms.cap.salt_in = fee_a.terms.cap.salt_in;
    fee_b.terms.cap.escrow_owner = fee_a.terms.cap.escrow_owner;
    fee_b.terms.cap.fee_cm = fee_a.terms.cap.fee_cm;
    fee_b.escrow_cm = fee_b.terms.escrow_note(&m).commitment();
    let out_a = buy(14);
    let mut out_b = buy(15);
    out_b.terms.cap.salt_out = out_a.terms.cap.salt_out;
    out_b.terms.cap.money_owner = out_a.terms.cap.money_owner;
    out_b.terms.cap.goods_owner = out_a.terms.cap.goods_owner;
    out_b.escrow_cm = out_b.terms.escrow_note(&m).commitment();
    let mut expected = vec![
        fee_a.escrow_cm.max(fee_b.escrow_cm),
        out_a.escrow_cm.max(out_b.escrow_cm),
    ];
    expected.sort();
    let unaffected = good.escrow_cm;
    let mut orders = [good, fee_a, fee_b, out_a, out_b];
    let lock = LaunchAuctionWindow::lock(v.batch_id(), &orders.each_ref().map(|o| (o.escrow_cm, false))).unwrap();
    let a = v.settle_locked(&lock, 0, 0, 10, &orders).unwrap();
    orders.reverse();
    let b = new_venue().settle_locked(&lock, 0, 0, 10, &orders).unwrap();
    assert_eq!(a.refused, expected);
    assert_eq!(b.refused, expected);
    assert_eq!(a.entries.len(), 3);
    assert!(a.entries.iter().any(|e| e.escrow_cm == unaffected));
    assert_eq!(a.clear, b.clear);
    assert_eq!(a.clearing_fees_collected, 30 * CLEARING_FEE);
}
