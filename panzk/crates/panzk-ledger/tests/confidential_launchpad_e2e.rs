// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unified 4-Act End-to-End Lifecycle Integration Test & Benchmark for the
//! Confidential High-Speed Bonding-Curve Launchpad & Stealth Exit Venue:
//!
//! - **Act I (Keyless `DRGRIGHT/v1` Fair Launch & Anti-Snipe Batch-0 Uniform Auction):**
//!   1B total supply + 2% cliff-locked creator `DRGPOOL5` note (`0` external mint key, `0` public
//!   holder table); 12 genesis buyers enter batch 0 across 3 distinct arrival permutations and
//!   clear at one identical uniform price `p_0*` (`0` slot-0 sniping gain), plus negative controls
//!   against pre-cliff creator unlock and round-trip tick-discretization arbitrage (`K` ratchet).
//! - **Act II (Native session measurement via `VoleSessionPocket` & `$500k` Balanced Dark CoW):**
//!   Traders shield `5 SOL` (`5_000_000_000` lamports) into `VoleSessionPocket`s and prove real
//!   `MicroVoleithProver` (`MVH1`) circuits under both `Fast128` and post-quantum `Qrom128`,
//!   decrypted post-lock by a 4-seat `LatticeTibe` (`PR4096N4`) threshold committee (measuring
//!   exact prove/verify/seal latencies and proof byte sizes, plus BFT round-change window
//!   inclusion and 0-fill limit-refusal non-wedging `nonce + 1` continuation), followed by
//!   `> $500k`-equivalent (`> 2,500 SOL` at `$200/SOL`) balanced dark CoW turnover clearing with
//!   `ΔP = 0` and zero reserve drain.
//! - **Act III (`$200k` Multi-Batch Secret-Shared `StealthCeiling` Unwind across `H = 8`):**
//!   Early whale locks `320,000` lots (`> 1,000 SOL` / `> $200k` at spot) into one resting 8-batch
//!   `StealthCeiling`; 2 quiet batches show `ΔP = 0` (plus a single-escrow probe
//!   blocked by `min_stealth_crowd >= 2` + `CLEARING_FEE`), 5 retail FOMO buy waves absorb the
//!   ceiling silently with `ΔP >= 0` across every batch (zero red candles and genuine rescaled-tick
//!   price improvement!), and horizon batch `+8` settles conserved 2-note proceeds verified by
//!   both the 3-seat zero-dealer RSS `TrioSeat` committee and the 100%-dishonest-committee
//!   `verify_horizon` accountability checker.
//! - **Act IV (Atomic Keyless `AutopoieticVenue` Graduation):**
//!   Final buy wave crosses `graduation_sol_target` and atomically graduates all SOL and token
//!   reserves in-place into a permanent backed `AutopoieticVenue` shielded LP pool, verified by
//!   live post-graduation shielded ladder swaps and post-cliff creator note release.

#![forbid(unsafe_code)]

use std::sync::mpsc::{self, Receiver, Sender};
use std::time::Instant;

use dsig_slab::micro_voleith::MicroVoleithProfile::{Fast128, Qrom128};
use panzk_ledger::solana_squared::autopoietic_venue::lp_sub_asset;
use panzk_ledger::solana_squared::compact_dark_order::{
    BatchBorder, CompactMarket, CompactOrderPayload, CompactProfile, Hash, KeeperMintCap, OrderStatus, OrderTerms,
    OrderWitness, SubmittedCompactOrder, deal_shamir_q1, deal_zero_sum_smudge, keygen_threshold_kem,
    partial_decrypt_envelope, seal_compact_dark_order,
};
use panzk_ledger::solana_squared::confidential_bonding_launch::{
    ConfidentialCurveParams, ConfidentialLaunchVenue, CreatorAllocation, CurveBorder, LaunchAuctionWindow,
    LaunchOrder, SPOT_TICK, launch_fee_note,
};
use panzk_ledger::solana_squared::flow_curve::{FLOW_TICKS, FlowSide};
use panzk_ledger::solana_squared::flow_keeper::{CLEARING_FEE, GRAINS};
use panzk_ledger::solana_squared::lattice_tibe::{
    IdentityKey, KeyBounds, MasterPubKey, Mpk, PoolSampler, PreShare, RelShare, RingCtx, ShamirCtx, TibeBatchId,
    TibeProfile, TibeSetup, certify_omega, combine_zeta, dealer_deal_pool, public_epoch_seeds, receive_pool_share,
    run_epoch_dkg,
};
use panzk_ledger::solana_squared::scoring_dealer::derive_drg_right_sub_asset;
use panzk_ledger::solana_squared::stealth_ceiling_session::{
    Error as StealthError, Horizon, HorizonPins, PriceLadder, SessionContext, SharedOffer, StealthBatchClear,
    StealthCeilingTerms, StealthCeilingTracker, TrioChannel, TrioSeat, VoleSessionPocket, run_stealth_ceiling,
    share_ceiling, tape_commitment, verify_horizon,
};
use panzk_ledger::solana_squared::{Key, NATIVE, net};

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

struct TibeCommitteeFixture {
    ring: RingCtx,
    mpk_raw: MasterPubKey,
    mpk_exp: Mpk,
    bounds: KeyBounds,
    setup: TibeSetup,
    shamir: ShamirCtx,
    sampler: PoolSampler,
    seat_shares: Vec<panzk_ledger::solana_squared::lattice_tibe::MasterSeatShare>,
}

impl TibeCommitteeFixture {
    fn dkg(venue: &Hash, epoch: u64) -> Self {
        let params = TibeProfile::PR4096N4.params();
        let setup = TibeSetup::try_new(params, 4, 1).expect("valid 4-seat TIBE setup");
        let ring = RingCtx::new(params);
        let shamir = ShamirCtx::new(params.q, 4);
        let sampler = PoolSampler::new(&params);
        let (rho_a, rho_t) = public_epoch_seeds(venue, epoch, &[0x66; 32]);
        let dealer_seeds: Vec<_> = (0..4).map(|i| (i, [0x10 + i as u8; 32])).collect();
        let out = run_epoch_dkg(&setup, &ring, &shamir, &sampler, rho_a, rho_t, &dealer_seeds)
            .expect("erasure-free 4-seat DKG");
        let mpk_exp = Mpk::new(&ring, out.mpk.clone());
        let bounds = setup.key_bounds();
        Self {
            ring,
            mpk_raw: out.mpk,
            mpk_exp,
            bounds,
            setup,
            shamir,
            sampler,
            seat_shares: out.seat_shares,
        }
    }

    fn extract_batch_key(&self, pool: u64, batch: &TibeBatchId) -> IdentityKey {
        let id_bytes = batch.to_identity_bytes();
        let pairwise: Vec<[[u8; 32]; 4]> = (0..4)
            .map(|d| std::array::from_fn(|s| [0x80 ^ ((d as u8) << 4) ^ (s as u8); 32]))
            .collect();
        let pkgs: Vec<_> = (0..4)
            .map(|d| {
                dealer_deal_pool(
                    &self.setup,
                    &self.ring,
                    &self.shamir,
                    &self.sampler,
                    pool,
                    d,
                    &[0x30 + (pool as u8) + (d as u8); 32],
                    &pairwise[d],
                )
            })
            .collect();
        let pool_shares: Vec<_> = (0..4)
            .map(|s| {
                let refs: Vec<_> = (0..4).map(|d| (&pkgs[d], pairwise[d][s])).collect();
                receive_pool_share(&self.setup, &self.ring, pool, s, &refs).expect("authenticated pool share")
            })
            .collect();
        let pre_shares: Vec<_> = (0..4)
            .map(|s| PreShare::compute(&self.ring, &self.mpk_exp, &id_bytes, s, pool, &pool_shares[s]))
            .collect();
        let omega = certify_omega(&self.setup, &self.shamir, pool, &id_bytes, &pre_shares, &[0xA5; 32])
            .expect("interleaved RS syndrome certification");
        let rel_shares: Vec<_> = (0..4)
            .map(|s| {
                RelShare::compute(
                    &self.ring,
                    &self.mpk_exp,
                    pool,
                    omega.w_digest,
                    &omega.w,
                    &self.seat_shares[s],
                    &pool_shares[s],
                )
            })
            .collect();
        combine_zeta(
            &self.setup,
            &self.ring,
            &self.shamir,
            &self.mpk_exp,
            pool,
            &id_bytes,
            &omega.w,
            &rel_shares,
            &[0xB7; 32],
        )
        .expect("threshold IdentityKey extraction")
        .key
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
fn confidential_launchpad_four_act_lifecycle_and_voleith_benchmarks() {
    let venue_home: Key = [0x42; 50];
    let launch_epoch: u64 = 100;
    let total_supply: u64 = 1_000_000_000; // 1B meme coin supply
    let creator_alloc_amount: u64 = 20_000_000; // Exact 2.00% cliff-locked creator allocation
    let params = ConfidentialCurveParams {
        virtual_sol: 10_000 * LAMPORT_PER_SOL,
        virtual_tokens: 220_000_000,
        total_supply,
        max_creator_bps: 200,
        min_cliff_epochs: 12,
        graduation_sol_target: 3_600 * LAMPORT_PER_SOL,
        min_stealth_crowd: 2,
    };

    // =========================================================================
    // ACT I — Keyless `DRGRIGHT/v1` Fair Launch & 12-Buyer Batch-0 Anti-Snipe
    // =========================================================================

    // Negative controls on launch invariants: >2% creator cap, pre-cliff unlock, crowd < 2.
    assert!(
        ConfidentialLaunchVenue::init_fair_launch(
            venue_home,
            params,
            launch_epoch,
            Some(CreatorAllocation {
                amount: creator_alloc_amount + 1,
                unlock_epoch: launch_epoch + 12,
                owner_root: [0xC1; 32],
                salt: [0xC2; 24],
            }),
        )
        .is_err(),
        "creator allocation above 2% cap must be refused"
    );
    assert!(
        ConfidentialLaunchVenue::init_fair_launch(
            venue_home,
            params,
            launch_epoch,
            Some(CreatorAllocation {
                amount: creator_alloc_amount,
                unlock_epoch: launch_epoch + 11,
                owner_root: [0xC1; 32],
                salt: [0xC2; 24],
            }),
        )
        .is_err(),
        "creator unlock before launch_epoch + min_cliff_epochs must be refused"
    );
    assert!(
        ConfidentialLaunchVenue::init_fair_launch(
            venue_home,
            ConfidentialCurveParams {
                min_stealth_crowd: 1,
                ..params
            },
            launch_epoch,
            None,
        )
        .is_err(),
        "min_stealth_crowd < 2 must be refused"
    );

    let mut venue = ConfidentialLaunchVenue::init_fair_launch(
        venue_home,
        params,
        launch_epoch,
        Some(CreatorAllocation {
            amount: creator_alloc_amount,
            unlock_epoch: launch_epoch + 12,
            owner_root: [0xC1; 32],
            salt: [0xC2; 24],
        }),
    )
    .expect("valid keyless fair launch");

    assert_eq!(
        venue.launch_asset(),
        derive_drg_right_sub_asset(&venue_home, 0),
        "launch asset must be keyless DRGRIGHT/v1 sub-asset 0 of venue_home"
    );
    assert_eq!(venue.reserves().sol_reserve, 0);
    assert_eq!(venue.reserves().token_reserve, total_supply - creator_alloc_amount);
    assert!(venue.creator_commitment().is_some());
    assert!(
        venue.release_creator(launch_epoch).is_err() && venue.release_creator(launch_epoch + 11).is_err(),
        "cliff-locked creator note cannot unlock before epoch 112"
    );

    let market = venue.market();
    let genesis_ticks = venue.build_128_tick_border().expect("genesis 128-tick border");
    let genesis_spot_price = genesis_ticks[SPOT_TICK].price;
    assert_eq!(genesis_spot_price, 8_334); // ceil(10,000 SOL / 1.2B) = 8,334 lamports/token

    // 12 genesis buyers (early whale #0 + 11 retail participants = 850,000 lots = 217.6M tokens).
    let genesis_specs: [(u64, u8); 12] = [
        (450_000, 108),
        (120_000, 104),
        (80_000, 100),
        (50_000, 112),
        (35_000, 98),
        (28_000, 105),
        (22_000, 96),
        (18_000, 101),
        (15_000, 110),
        (13_000, 99),
        (10_000, 103),
        (9_000, 97),
    ];
    let genesis_orders: Vec<LaunchOrder> = genesis_specs
        .iter()
        .enumerate()
        .map(|(idx, &(lots, lim))| {
            build_launch_order(
                &market,
                &genesis_ticks,
                FlowSide::Buy,
                lim,
                lots,
                false,
                100 + idx as u64,
            )
        })
        .collect();

    // Seal all 12 genesis buyers inside `< 2 KB` CompactProfile::K4 PQ threshold KEM envelopes +
    // verifiable (3, 4) GF(Q1) Shamir shares, lock the window, and open post-lock!
    let genesis_batch_id = venue.batch_id();
    let (kem_pk, kem_seats) = keygen_threshold_kem(CompactProfile::K4, launch_epoch, 3, 4, &uid_hash(0x11, 1))
        .expect("3-of-4 threshold KEM keygen");
    let sealed_genesis: Vec<(SubmittedCompactOrder, Vec<_>)> = genesis_orders
        .iter()
        .enumerate()
        .map(|(idx, lo)| {
            let seq = 100 + idx as u64;
            let (shamir_shares, share_root) =
                deal_shamir_q1(&lo.terms.witness, 3, 4, &genesis_batch_id, &uid_hash(0x12, seq))
                    .expect("verifiable GF(Q1) Shamir shares");
            let payload = CompactOrderPayload {
                witness: lo.terms.witness.clone(),
                share_root,
                keeper_cap: Some(lo.terms.cap.clone()),
            };
            let intent_cm = lo.terms.intent_commitment(&market);
            let env =
                seal_compact_dark_order(&kem_pk, &genesis_batch_id, &intent_cm, &payload, &uid_hash(0x13, seq))
                    .expect("< 2 KB threshold dark order envelope");
            assert!(
                env.to_bytes().len() < 2048,
                "CompactDarkOrder envelope must stay < 2 KB"
            );
            let smudges = deal_zero_sum_smudge(
                &kem_pk.digest(),
                3,
                4,
                &genesis_batch_id,
                &intent_cm,
                idx as u32,
                &env,
                &uid_hash(0x14, seq),
            )
            .unwrap();
            let partials: Vec<_> = kem_seats
                .iter()
                .zip(&smudges)
                .take(3)
                .map(|(s, sm)| partial_decrypt_envelope(s, &env, Some(sm)).unwrap())
                .collect();
            let fee_deposit = launch_fee_note(&market, &lo.terms).unwrap().amount;
            (
                SubmittedCompactOrder {
                    intent_cm,
                    escrow_cm: lo.escrow_cm,
                    fee_deposit,
                    envelope: env,
                    fallback_terms: lo.terms.clone(),
                    shamir_shares,
                },
                partials,
            )
        })
        .collect();

    // Prove slot-0 arrival-order permutation invariance across 3 distinct orderings.
    let perm_reverse: Vec<usize> = (0..12).rev().collect();
    let perm_interleaved: Vec<usize> = vec![7, 0, 11, 3, 9, 1, 5, 10, 2, 8, 4, 6];

    let run_genesis_perm = |perm: &[usize]| {
        let mut v_clone = ConfidentialLaunchVenue::init_fair_launch(
            venue_home,
            params,
            launch_epoch,
            Some(CreatorAllocation {
                amount: creator_alloc_amount,
                unlock_epoch: launch_epoch + 12,
                owner_root: [0xC1; 32],
                salt: [0xC2; 24],
            }),
        )
        .unwrap();
        let lock_pairs: Vec<(Hash, bool)> = perm.iter().map(|&i| (sealed_genesis[i].0.escrow_cm, false)).collect();
        let win = LaunchAuctionWindow::lock(v_clone.batch_id(), &lock_pairs).unwrap();
        let opened: Vec<LaunchOrder> = perm
            .iter()
            .map(|&i| {
                let (ref sub, ref partials) = sealed_genesis[i];
                win.open_sealed(&market, &kem_pk, sub, partials)
                    .expect("post-lock threshold KEM + GF(Q1) Shamir opening")
            })
            .collect();
        let settlement = v_clone
            .settle_locked(&win, 0, 0, launch_epoch, &opened)
            .expect("genesis batch 0 clearing");
        (settlement, v_clone.reserves())
    };

    let (s_rev, r_rev) = run_genesis_perm(&perm_reverse);
    let (s_shuf, r_shuf) = run_genesis_perm(&perm_interleaved);

    let lock_fwd: Vec<(Hash, bool)> = sealed_genesis.iter().map(|(sub, _)| (sub.escrow_cm, false)).collect();
    let win_fwd = LaunchAuctionWindow::lock(venue.batch_id(), &lock_fwd).unwrap();
    let opened_fwd: Vec<LaunchOrder> = sealed_genesis
        .iter()
        .map(|(sub, partials)| {
            win_fwd
                .open_sealed(&market, &kem_pk, sub, partials)
                .expect("canonical post-lock threshold KEM + GF(Q1) Shamir opening")
        })
        .collect();
    let act1 = venue
        .settle_locked(&win_fwd, 0, 0, launch_epoch, &opened_fwd)
        .expect("canonical genesis batch 0 clearing");

    assert_eq!(
        act1.clear, s_rev.clear,
        "reverse arrival order must clear at identical p_0*"
    );
    assert_eq!(
        act1.clear, s_shuf.clear,
        "shuffled arrival order must clear at identical p_0*"
    );
    assert_eq!(act1.border, s_rev.border);
    assert_eq!(act1.border, s_shuf.border);
    assert_eq!(venue.reserves(), r_rev);
    assert_eq!(venue.reserves(), r_shuf);
    assert_eq!(
        venue.market(),
        market,
        "CompactMarket must stay stationary across batches"
    );

    let p0_star = act1.clear.price;
    assert_eq!(act1.entries.len(), 12);
    for (entry, &(lots, _)) in act1.entries.iter().zip(genesis_specs.iter()) {
        assert_eq!(entry.status, OrderStatus::Active);
        assert_eq!(
            entry.filled_grains,
            lots * GRAINS,
            "all 12 buyers fill 100% at uniform p_0*"
        );
        assert_eq!(entry.out_goods_amount, lots * GRAINS);
        let paid = entry.terms.cap.escrow_amount - entry.out_money_amount;
        assert_eq!(paid, lots * GRAINS * p0_star, "0 slot-0 snipe price dispersion");
    }
    assert_eq!(act1.clearing_fees_collected, 850_000 * CLEARING_FEE);
    assert!(venue.pool().is_none(), "curve stays active after Act I");

    // Trap #1 live check: round-trip buy-then-sell across discretized ticks strictly increases K
    // and can never extract 1 lamport from sol_reserve.
    {
        let mut rt_venue = ConfidentialLaunchVenue::init_fair_launch(
            venue_home,
            params,
            launch_epoch,
            Some(CreatorAllocation {
                amount: creator_alloc_amount,
                unlock_epoch: launch_epoch + 12,
                owner_root: [0xC1; 32],
                salt: [0xC2; 24],
            }),
        )
        .unwrap();
        rt_venue
            .apply_dark_cow_clearing(0, 0, launch_epoch, &genesis_orders)
            .unwrap();
        let before_rt = rt_venue.reserves();
        let k_before = before_rt.product(params).unwrap();
        let ticks_b1 = rt_venue.build_128_tick_border().unwrap();
        let buy_rt = build_launch_order(&market, &ticks_b1, FlowSide::Buy, 75, 25_000, false, 9_001);
        rt_venue
            .apply_dark_cow_clearing(1, 1, launch_epoch + 1, &[buy_rt])
            .unwrap();
        let ticks_b2 = rt_venue.build_128_tick_border().unwrap();
        let sell_rt = build_launch_order(&market, &ticks_b2, FlowSide::Sell, 50, 25_000, false, 9_002);
        rt_venue
            .apply_dark_cow_clearing(2, 2, launch_epoch + 1, &[sell_rt])
            .unwrap();
        let after_rt = rt_venue.reserves();
        assert_eq!(after_rt.token_reserve, before_rt.token_reserve);
        assert!(
            after_rt.sol_reserve > before_rt.sol_reserve && after_rt.product(params).unwrap() > k_before,
            "tick-discretization round-trip must strictly ratchet K and leave more SOL in curve"
        );
    }

    // =========================================================================
    // ACT II — 4-Hz `VoleSessionPocket` (`MVH1` `Fast128` & `Qrom128`) + `$500k` CoW
    // =========================================================================

    let act2_ticks = venue.build_128_tick_border().expect("Act II 128-tick border");
    let act2_ladder = to_price_ladder(&act2_ticks);
    let pre_act2_reserves = venue.reserves();
    let pre_act2_spot = act2_ticks[SPOT_TICK].price;

    let tibe = TibeCommitteeFixture::dkg(&market.venue, launch_epoch + 1);
    let batch1_tibe_id = TibeBatchId {
        instance: market.venue,
        epoch: launch_epoch + 1,
        seq: 1,
        batch_id: venue.batch_id(),
    };
    let batch1_key = tibe.extract_batch_key(1, &batch1_tibe_id);
    let session_ctx = SessionContext {
        signed_until_batch: 3, // BFT round-change resilience across batches 1..=3
        market,
        ladder: act2_ladder.clone(),
        batch: batch1_tibe_id,
        mpk_digest: tibe.mpk_raw.digest(),
    };

    // Trader A shields 5 SOL into a VoleSessionPocket and fires 4-Hz mobile buy taps (`Fast128`),
    // while Trader B shields 5 SOL + tokens and fires post-quantum `Qrom128` sell taps.
    let pocket_buy_0 = VoleSessionPocket::new(uid_hash(0x51, 1), 5 * LAMPORT_PER_SOL, 0, 0, uid_hash(0x52, 1))
        .expect("5 SOL mobile buy pocket");
    let mut onchain_buy_cm = pocket_buy_0.commitment();

    let mobile_buy_witness = OrderWitness {
        side: FlowSide::Buy,
        limit_tick: SPOT_TICK as u8,
        flags: 0,
        lots: 1_200,
        blinding: uid_hash(0x53, 1),
    };
    let t0_fast_prove = Instant::now();
    let (pocket_buy_1, tap_fast) = pocket_buy_0
        .prove(Fast128, &session_ctx, &tibe.mpk_raw, &mobile_buy_witness)
        .expect("Fast128 MVH1 mobile tap");
    let fast128_prove_ms = t0_fast_prove.elapsed().as_secs_f64() * 1e3;
    let fast128_bytes = tap_fast.proof.len();
    assert_eq!(&tap_fast.proof[..4], b"MVH1");

    let t0_fast_verify = Instant::now();
    tap_fast
        .verify_at(Fast128, &session_ctx, &onchain_buy_cm, 1)
        .expect("Fast128 pre-lock verify at batch 1");
    let fast128_verify_ms = t0_fast_verify.elapsed().as_secs_f64() * 1e3;

    // Trap #4 check (a): BFT round-change at batch 1 -> exact same SessionTap verifies at batch 2
    // & 3, and rejects past signed_until_batch (batch 4) with zero re-proving!
    tap_fast
        .verify_at(Fast128, &session_ctx, &onchain_buy_cm, 2)
        .expect("BFT round-change inclusion at batch 2");
    assert_eq!(
        tap_fast.verify_at(Fast128, &session_ctx, &onchain_buy_cm, 4),
        Err(StealthError::Stale),
        "expired SessionTap past signed_until_batch must be rejected"
    );

    // Post-lock threshold TIBE decryption & atomic commitment advance via `admit`.
    let admitted_mobile_buy = tap_fast
        .admit(
            Fast128,
            &session_ctx,
            &mut onchain_buy_cm,
            1,
            &to_price_ladder(&venue.build_128_tick_border().unwrap()),
            &tibe.ring,
            &tibe.mpk_exp,
            &tibe.bounds,
            &batch1_key,
        )
        .expect("threshold TIBE decrypt + MVH1 admit");
    assert_eq!(admitted_mobile_buy.witness, mobile_buy_witness);
    let mut diverted = admitted_mobile_buy.clone();
    diverted.cap.goods_owner[0] ^= 1;
    assert_eq!(
        tap_fast.check_funding(&session_ctx, &diverted),
        Err(StealthError::Escrow)
    );
    assert_eq!(onchain_buy_cm, pocket_buy_1.commitment());

    // Trap #4 check (b): Second 4-Hz tap (`nonce = 1`) submits an out-of-money low limit (`tick 40`)
    // that gets 0-fill limit-refused in batch clearing, followed immediately by `nonce = 2` tap —
    // proving a 0-fill limit refusal NEVER wedges `nonce + 1`!
    let missed_limit_witness = OrderWitness {
        side: FlowSide::Buy,
        limit_tick: 40, // Below spot 64 -> 0-fill principal refund in batch 1!
        flags: 0,
        lots: 100,
        blinding: uid_hash(0x53, 2),
    };
    let (pocket_buy_2, tap_missed) = pocket_buy_1
        .prove(Fast128, &session_ctx, &tibe.mpk_raw, &missed_limit_witness)
        .expect("nonce=1 tap");
    let admitted_missed_buy = tap_missed
        .admit(
            Fast128,
            &session_ctx,
            &mut onchain_buy_cm,
            1,
            &to_price_ladder(&venue.build_128_tick_border().unwrap()),
            &tibe.ring,
            &tibe.mpk_exp,
            &tibe.bounds,
            &batch1_key,
        )
        .expect("admit nonce=1 missed-limit tap");
    assert_eq!(onchain_buy_cm, pocket_buy_2.commitment());

    // Prove pipelined `nonce = 2` tap immediately on `pocket_buy_2` (`onchain_buy_cm`) without wedging!
    let follow_witness = OrderWitness {
        side: FlowSide::Buy,
        limit_tick: 66,
        flags: 0,
        lots: 200,
        blinding: uid_hash(0x53, 3),
    };
    let (_pocket_buy_3, tap_follow) = pocket_buy_2
        .prove(Fast128, &session_ctx, &tibe.mpk_raw, &follow_witness)
        .expect("pipelined nonce=2 tap after 0-fill limit order");
    let admitted_follow_buy = tap_follow
        .admit(
            Fast128,
            &session_ctx,
            &mut onchain_buy_cm,
            1,
            &to_price_ladder(&venue.build_128_tick_border().unwrap()),
            &tibe.ring,
            &tibe.mpk_exp,
            &tibe.bounds,
            &batch1_key,
        )
        .expect("nonce=2 admits cleanly with zero wedging");

    // Trap #4 check (c): Zero-knowledge `MVH1` post-expiry `cancel_expired` advances `nonce -> nonce + 1`
    // without spending 1 lamport when an unincluded order expires past `signed_until_batch`.
    let (_pocket_buy_4, cancel_zk) = _pocket_buy_3
        .cancel_expired(Fast128, &session_ctx, 4)
        .expect("MVH1 ZK post-expiry cancellation");
    assert_eq!(
        cancel_zk.apply(Fast128, &session_ctx, &mut onchain_buy_cm, 3),
        Err(StealthError::Stale),
        "cancel_expired cannot fire before signed_until_batch expires"
    );
    cancel_zk
        .apply(Fast128, &session_ctx, &mut onchain_buy_cm, 4)
        .expect("cancel_expired advances session_cm cleanly past signed_until_batch");
    assert_eq!(onchain_buy_cm, _pocket_buy_4.commitment());

    // Trader B proves a full post-quantum `Qrom128` (`[CDHZ25]` >= 128-bit QROM) mobile sell tap.
    let pocket_sell_0 =
        VoleSessionPocket::new(uid_hash(0x61, 1), 5 * LAMPORT_PER_SOL, 10_000_000, 0, uid_hash(0x62, 1))
            .expect("5 SOL + tokens mobile sell pocket");
    let mut onchain_sell_cm = pocket_sell_0.commitment();
    let mobile_sell_witness = OrderWitness {
        side: FlowSide::Sell,
        limit_tick: SPOT_TICK as u8,
        flags: 0,
        lots: 1_400,
        blinding: uid_hash(0x63, 1),
    };
    let t0_qrom_prove = Instant::now();
    let (_pocket_sell_1, tap_qrom) = pocket_sell_0
        .prove(Qrom128, &session_ctx, &tibe.mpk_raw, &mobile_sell_witness)
        .expect("Qrom128 MVH1 mobile tap");
    let qrom128_prove_ms = t0_qrom_prove.elapsed().as_secs_f64() * 1e3;
    let qrom128_bytes = tap_qrom.proof.len();

    let t0_qrom_verify = Instant::now();
    let admitted_mobile_sell = tap_qrom
        .admit(
            Qrom128,
            &session_ctx,
            &mut onchain_sell_cm,
            1,
            &to_price_ladder(&venue.build_128_tick_border().unwrap()),
            &tibe.ring,
            &tibe.mpk_exp,
            &tibe.bounds,
            &batch1_key,
        )
        .expect("Qrom128 threshold TIBE decrypt + MVH1 admit");
    let qrom128_admit_ms = t0_qrom_verify.elapsed().as_secs_f64() * 1e3;

    // The old seal identity is valid for a retry, but a real change in
    // reserves changes the ladder. Refuse both directions without a debit.
    for (side, profile, tap, pocket) in [
        (FlowSide::Buy, Fast128, &tap_fast, &pocket_buy_0),
        (FlowSide::Sell, Qrom128, &tap_qrom, &pocket_sell_0),
    ] {
        let mut moved = ConfidentialLaunchVenue::init_fair_launch(
            venue_home,
            params,
            launch_epoch,
            Some(CreatorAllocation {
                amount: creator_alloc_amount,
                unlock_epoch: launch_epoch + 12,
                owner_root: [0xC1; 32],
                salt: [0xC2; 24],
            }),
        )
        .unwrap();
        moved
            .apply_dark_cow_clearing(0, 0, launch_epoch, &genesis_orders)
            .unwrap();
        let t = if side == FlowSide::Buy { 127 } else { 0 };
        let wave = build_launch_order(&market, &act2_ticks, side, t, 20_000, false, 10_001);
        moved.apply_dark_cow_clearing(1, 1, launch_epoch + 1, &[wave]).unwrap();
        let live = to_price_ladder(&moved.build_128_tick_border().unwrap());
        if side == FlowSide::Buy {
            assert!(live.prices[64] > act2_ladder.prices[64]);
        } else {
            assert!(live.prices[64] < act2_ladder.prices[64]);
        }
        let mut root = pocket.commitment();
        assert_eq!(
            tap.admit(
                profile,
                &session_ctx,
                &mut root,
                2,
                &live,
                &tibe.ring,
                &tibe.mpk_exp,
                &tibe.bounds,
                &batch1_key
            ),
            Err(StealthError::Stale)
        );
        assert_eq!(root, pocket.commitment());
    }

    // Assemble `$500k+`-equivalent (`810,000` buy lots == `810,000` sell lots = `207,360,000` tokens,
    // `> 2,580 SOL` = `> $516,000` at `$200/SOL`) balanced Dark CoW batch including all admitted
    // mobile `VoleSessionPocket` orders + the 0-fill missed-limit order!
    // Active matching buys: 1,200 (tap 1) + 200 (tap 3) + 408,600 + 400,000 = 810,000 lots.
    // Active matching sells: 1,400 (Qrom128 tap) + 408,600 + 400,000 = 810,000 lots.
    let session_entry = |tap: &panzk_ledger::solana_squared::stealth_ceiling_session::SessionTap,
                         terms: OrderTerms| {
        tap.check_funding(&session_ctx, &terms).unwrap();
        LaunchOrder {
            escrow_cm: tap.escrow_cm,
            terms,
            passive_cow_only: false,
        }
    };
    let act2_orders = vec![
        session_entry(&tap_fast, admitted_mobile_buy),
        session_entry(&tap_missed, admitted_missed_buy),
        session_entry(&tap_follow, admitted_follow_buy),
        build_launch_order(&market, &act2_ticks, FlowSide::Buy, 68, 408_600, false, 204),
        build_launch_order(&market, &act2_ticks, FlowSide::Buy, 66, 400_000, false, 205),
        session_entry(&tap_qrom, admitted_mobile_sell),
        build_launch_order(&market, &act2_ticks, FlowSide::Sell, 60, 408_600, false, 207),
        build_launch_order(&market, &act2_ticks, FlowSide::Sell, 62, 400_000, false, 208),
    ];

    let act2 = venue
        .apply_dark_cow_clearing(1, 1, launch_epoch + 1, &act2_orders)
        .expect("Act II $500k balanced Dark CoW clearing");

    // Session-funded entries consume only the proved balance delta. Include
    // ordinary orders once, with separate fee legs, and reconcile all outputs.
    let (ma, ga) = pocket_buy_0.balances();
    let (mb, gb) = pocket_sell_0.balances();
    let (ma1, ga1) = _pocket_buy_4.balances();
    let (mb1, gb1) = _pocket_sell_1.balances();
    let (mut minput, mut ginput) = (ma + mb - ma1 - mb1, ga + gb - ga1 - gb1);
    let mut principal = 0;
    for idx in [0, 1, 2] {
        let order = &act2_orders[idx];
        principal += order.terms.cap.escrow_amount + launch_fee_note(&market, &order.terms).unwrap().amount;
    }
    assert_eq!(minput, principal);
    assert_eq!(ginput, act2_orders[5].terms.cap.escrow_amount);
    for idx in [3, 4, 6, 7] {
        let o = &act2_orders[idx].terms;
        match o.witness.side {
            FlowSide::Sell => ginput += o.cap.escrow_amount,
            FlowSide::Buy => minput += o.cap.escrow_amount + launch_fee_note(&market, o).unwrap().amount,
        }
    }
    assert_eq!(
        minput + pre_act2_reserves.sol_reserve,
        venue.reserves().sol_reserve
            + act2.entries.iter().map(|e| e.out_money_amount).sum::<u64>()
            + act2.clearing_fees_collected
    );
    assert_eq!(
        ginput + pre_act2_reserves.token_reserve,
        venue.reserves().token_reserve + act2.entries.iter().map(|e| e.out_goods_amount).sum::<u64>()
    );
    let act2_gross_lamports = u128::from(810_000u64 * GRAINS) * u128::from(act2.clear.price);
    let act2_gross_usd = (act2_gross_lamports * u128::from(USD_PER_SOL)) / u128::from(LAMPORT_PER_SOL);
    assert!(
        act2_gross_usd >= 500_000,
        "Act II balanced CoW turnover must exceed $500k (got ${act2_gross_usd})"
    );
    assert_eq!(act2.clear.tick as usize, SPOT_TICK, "balanced CoW clears at SPOT_TICK");
    assert_eq!(
        act2.border,
        BatchBorder { into: 0, out: 0 },
        "balanced CoW leaves 0 residual for CurveBorder"
    );
    assert_eq!(
        venue.reserves(),
        pre_act2_reserves,
        "zero SOL or token reserve drain on $500k balanced CoW"
    );
    let post_act2_spot = venue.build_128_tick_border().unwrap()[SPOT_TICK].price;
    assert_eq!(post_act2_spot, pre_act2_spot, "ΔP = 0 on $500k balanced CoW");
    // Entry 1 (the `tick 40` missed-limit mobile tap) cleanly receives 0-fill 100% principal refund!
    assert_eq!(act2.entries[1].filled_grains, 0);
    assert_eq!(
        act2.entries[1].out_money_amount,
        act2.entries[1].terms.cap.escrow_amount
    );

    // =========================================================================
    // ACT III — `$200k` Multi-Batch Secret-Shared `StealthCeiling` (`H = 8`)
    // =========================================================================

    let act3_locked_ticks = venue.build_128_tick_border().expect("Act III locked border");
    let act3_locked_ladder = to_price_ladder(&act3_locked_ticks);
    let stealth_floor_price = act3_locked_ladder.prices[SPOT_TICK];

    // Early whale locks 320,000 lots (81,920,000 tokens > 1,019 SOL > $203k at $200/SOL)
    // into ONE resting 8-batch StealthCeiling (`start_batch = 2, horizon_batches = 8`).
    let whale_total_lots: u64 = 320_000;
    let whale_iceberg_cap: u64 = 70_000;
    let whale_notional_usd =
        (u128::from(whale_total_lots * GRAINS) * u128::from(stealth_floor_price) * u128::from(USD_PER_SOL))
            / u128::from(LAMPORT_PER_SOL);
    assert!(
        whale_notional_usd >= 200_000,
        "Act III stealth unwind notional must exceed $200k (got ${whale_notional_usd})"
    );

    let whale_base_order = build_launch_order(
        &market,
        &act3_locked_ticks,
        FlowSide::Sell,
        SPOT_TICK as u8,
        whale_total_lots,
        true,
        300,
    );
    let stealth_terms = StealthCeilingTerms {
        order: whale_base_order.terms.clone(),
        max_lots_per_batch: whale_iceberg_cap,
        start_batch: 2,
        horizon_batches: 8,
        passive_cow_only: true,
    };

    // Trap #3 check: non-quantized horizon (`H = 7` or `H = 12`) is rejected so settlement timing
    // cannot fingerprint individual whales (`H in {8, 16, 64, 256}` only).
    for bad_h in [1u64, 7, 12, 37] {
        let mut bad_terms = stealth_terms.clone();
        bad_terms.horizon_batches = bad_h;
        assert_eq!(
            share_ceiling(&market, &act3_locked_ladder, &bad_terms).err(),
            Some(StealthError::Terms),
            "non-quantized horizon H={bad_h} must be rejected"
        );
    }

    // Distinct escrows are counted. One owner could fund two escrows.
    {
        let mut probe_fork = ConfidentialLaunchVenue::init_fair_launch(
            venue_home,
            params,
            launch_epoch,
            Some(CreatorAllocation {
                amount: creator_alloc_amount,
                unlock_epoch: launch_epoch + 12,
                owner_root: [0xC1; 32],
                salt: [0xC2; 24],
            }),
        )
        .unwrap();
        probe_fork
            .apply_dark_cow_clearing(0, 0, launch_epoch, &genesis_orders)
            .unwrap();
        probe_fork
            .apply_dark_cow_clearing(1, 1, launch_epoch + 1, &act2_orders)
            .unwrap();
        let fork_ticks = probe_fork.build_128_tick_border().unwrap();
        let lone_probe = build_launch_order(&market, &fork_ticks, FlowSide::Buy, 66, 1, false, 9_501);
        let passive_slice =
            build_launch_order(&market, &fork_ticks, FlowSide::Sell, 64, whale_iceberg_cap, true, 9_502);
        let probe_res = probe_fork
            .apply_dark_cow_clearing(2, 2, launch_epoch + 1, &[lone_probe, passive_slice])
            .expect("lone probe batch");
        assert!(!probe_res.crowd_ok, "1-lot probe must fail min_stealth_crowd >= 2");
        assert_eq!(
            probe_res.k_passive_sell, 0,
            "stealth ceiling must remain unfilled on a one-escrow probe"
        );
        assert_eq!(
            probe_res.clearing_fees_collected, CLEARING_FEE,
            "probe buyer pays CLEARING_FEE"
        );
        assert_eq!(probe_res.entries[1].filled_grains, 0);
    }

    // Run the 8-batch StealthCeiling window (`batches 2..=9`):
    // - Batches 2 & 3: 2 quiet batches (`0` human buyers -> `ΔP = 0`, `k_passive_sell = 0`, `0` passive ration)
    // - Batches 4..=8: 5 retail FOMO buy waves (`61,250`, `80,000`, `70,000`, `78,000`, `55,000` lots)
    //   silently absorbing all `320,000` whale lots with `ΔP >= 0` in every batch (`0` red candles!)
    // - Batch 9: final batch of the H=8 window (`remaining_grains = 0`, small balanced retail CoW)
    let fomo_waves_by_offset: [Vec<(u64, u8)>; 8] = [
        vec![],                                                       // b=2: Quiet batch #1
        vec![],                                                       // b=3: Quiet batch #2
        vec![(25_000, 72), (20_000, 70), (16_250, 74)], // b=4: FOMO wave #1 (61,250 lots <= 70k cap -> ΔP = 0!)
        vec![(25_000, 75), (22_000, 74), (18_000, 73), (15_000, 76)], // b=5: FOMO wave #2 (80,000 lots -> 70k stealth + 10k curve, ΔP > 0!)
        vec![(30_000, 72), (22_000, 71), (18_000, 73)], // b=6: FOMO wave #3 on rescaled higher spot (70,000 lots -> ΔP = 0, price > initial!)
        vec![(28_000, 75), (26_000, 74), (24_000, 76)], // b=7: FOMO wave #4 (78,000 lots -> 70k stealth + 8k curve, ΔP > 0!)
        vec![(22_000, 75), (18_000, 74), (15_000, 73)], // b=8: FOMO wave #5 (55,000 lots -> remaining 48,750 stealth + 6,250 curve, ΔP > 0!)
        vec![], // b=9: Window close batch #8 (balanced retail CoW added below)
    ];

    let mut stealth_tape: Vec<StealthBatchClear> = Vec::with_capacity(8);
    // One funded resting note. Count every active escrow and output as well
    // and reconcile both asset totals against reserve movements at the end.
    let stealth_escrow_cm = stealth_terms.escrow_cm(&market, &act3_locked_ladder);
    let allocation = LaunchAuctionWindow::lock(venue.batch_id(), &[(stealth_escrow_cm, true)]).unwrap();
    let mut funded = std::collections::BTreeSet::from([stealth_escrow_cm]);
    let mut minted = std::collections::BTreeSet::new();
    let mut active_count = 0;
    let mut money_in = u128::from(venue.reserves().sol_reserve);
    let mut goods_in =
        u128::from(venue.reserves().token_reserve) + u128::from(stealth_terms.order.cap.escrow_amount);
    let (mut money_out, mut goods_out) = (0u128, 0u128);
    let mut seats = start_trio(&market, &act3_locked_ladder, &stealth_terms);
    assert!(
        venue
            .lock_ceiling(&allocation, 2, whale_base_order.escrow_cm, stealth_terms.clone())
            .is_err()
    );
    venue
        .lock_ceiling(&allocation, 2, stealth_escrow_cm, stealth_terms.clone())
        .unwrap();
    assert!(
        venue
            .lock_ceiling(&allocation, 2, stealth_escrow_cm, stealth_terms.clone())
            .is_err()
    );

    for (offset, wave) in fomo_waves_by_offset.iter().enumerate() {
        let b = 2 + offset as u64;
        let cur_ticks = venue.build_128_tick_border().expect("batch border");
        let pre_spot_px = cur_ticks[SPOT_TICK].price;
        let pre_res = venue.reserves();

        let mut batch_orders: Vec<LaunchOrder> = Vec::new();
        let views = offers(&mut seats);

        for (j, &(lots, lim)) in wave.iter().enumerate() {
            batch_orders.push(build_launch_order(
                &market,
                &cur_ticks,
                FlowSide::Buy,
                lim,
                lots,
                false,
                401 + b * 20 + j as u64,
            ));
        }

        if offset == 7 {
            // Balanced retail CoW on final window slot (`rem == 0`).
            batch_orders.push(build_launch_order(
                &market,
                &cur_ticks,
                FlowSide::Buy,
                66,
                2_000,
                false,
                591,
            ));
            batch_orders.push(build_launch_order(
                &market,
                &cur_ticks,
                FlowSide::Sell,
                62,
                2_000,
                false,
                592,
            ));
        }

        let mut locked = vec![(stealth_escrow_cm, true)];
        for o in &batch_orders {
            assert!(funded.insert(o.escrow_cm));
            locked.push((o.escrow_cm, false));
            let amount = u128::from(o.terms.cap.escrow_amount);
            match o.terms.witness.side {
                FlowSide::Sell => goods_in += amount,
                FlowSide::Buy => {
                    money_in += amount + u128::from(launch_fee_note(&market, &o.terms).unwrap().amount)
                }
            }
        }
        let lock = LaunchAuctionWindow::lock(venue.batch_id(), &locked).unwrap();
        if offset == 2 {
            let mut bad = views.clone();
            bad[0].lots[0] ^= 1;
            assert!(
                venue
                    .clear_with_ceiling(&lock, b, b, launch_epoch + 1, &batch_orders, &bad)
                    .is_err()
            );
            assert!(
                venue
                    .apply_dark_cow_clearing(b, b, launch_epoch + 1, &batch_orders)
                    .is_err()
            );
            assert_eq!(venue.reserves(), pre_res);
        }
        let settled = venue
            .clear_with_ceiling(&lock, b, b, launch_epoch + 1, &batch_orders, &views)
            .expect("single-escrow batch");
        assert_eq!(settled.entries.len(), batch_orders.len());
        active_count += batch_orders.len();
        money_out += u128::from(settled.clearing_fees_collected);
        for entry in &settled.entries {
            assert_ne!(entry.escrow_cm, stealth_escrow_cm);
            assert!(funded.remove(&entry.escrow_cm));
            assert!(minted.insert(entry.out_money_cm) && minted.insert(entry.out_goods_cm));
            money_out += u128::from(entry.out_money_amount);
            goods_out += u128::from(entry.out_goods_amount);
        }
        assert_eq!(funded.len(), 1);
        assert_eq!(minted.len(), 2 * active_count);
        let post_spot_px = venue.build_128_tick_border().unwrap()[SPOT_TICK].price;

        // Core Stealth Dump guarantee: NEVER a red candle (`ΔP >= 0`) across any of the 8 batches!
        assert!(
            post_spot_px >= pre_spot_px,
            "batch {b}: StealthCeiling must never induce negative price impact (pre={pre_spot_px}, post={post_spot_px})"
        );

        if offset < 2 {
            // Quiet batches 2 & 3: 0 fill, 0 reserve movement, ΔP = 0.
            assert_eq!(settled.k_passive_sell, 0);
            assert_eq!(post_spot_px, pre_spot_px, "quiet batch {b} must have ΔP = 0");
            assert_eq!(venue.reserves(), pre_res);
        }

        stealth_tape.push(StealthBatchClear {
            batch: b,
            clear: settled.clear,
            k_passive_buy: settled.k_passive_buy,
            k_passive_sell: settled.k_passive_sell,
            crowd_ok: settled.crowd_ok,
        });
        seats = advance_trio(seats, *stealth_tape.last().unwrap());
    }

    let horizon_pins = HorizonPins {
        escrow_cm: stealth_escrow_cm,
        tape_cm: tape_commitment(&stealth_escrow_cm, &act3_locked_ladder, &stealth_tape),
        settlement_batch: 10,
    };
    let rss_horizon_shares = seats.map(|(s, _)| s.finish().unwrap());
    let ref_horizon = run_stealth_ceiling(&market, &act3_locked_ladder, &stealth_terms, &stealth_tape).unwrap();
    assert_eq!(ref_horizon.remaining_grains, 0);
    assert_eq!(ref_horizon.goods, 0);
    assert!(ref_horizon.money > whale_total_lots * GRAINS * stealth_floor_price);
    let claim = ref_horizon.notes(&market, &stealth_terms);
    assert!(venue.close_ceiling(9, rss_horizon_shares.clone(), claim).is_err());
    assert!(
        venue
            .close_ceiling(10, rss_horizon_shares.clone(), [[0; 32]; 2])
            .is_err()
    );
    let settled_two_notes = venue.close_ceiling(10, rss_horizon_shares.clone(), claim).unwrap();
    assert_eq!(settled_two_notes, claim);
    assert!(venue.close_ceiling(10, rss_horizon_shares, claim).is_err());
    assert!(funded.remove(&stealth_escrow_cm));
    assert!(funded.is_empty());
    assert!(minted.insert(claim[0]) && minted.insert(claim[1]));
    assert_eq!(minted.len(), 2 * (active_count + 1));
    assert_eq!(
        money_in,
        money_out + u128::from(venue.reserves().sol_reserve) + u128::from(ref_horizon.money)
    );
    assert_eq!(
        goods_in,
        goods_out + u128::from(venue.reserves().token_reserve) + u128::from(ref_horizon.goods)
    );

    // Corrupt-committee tamper checks: 1-lamport under-credit or altered clearing price on tape fails.
    let underpaid_notes = Horizon {
        money: ref_horizon.money - 1,
        ..ref_horizon
    }
    .notes(&market, &stealth_terms);
    assert_eq!(
        verify_horizon(
            &horizon_pins,
            &market,
            &act3_locked_ladder,
            &stealth_terms,
            &stealth_tape,
            &underpaid_notes,
        ),
        Err(StealthError::Output),
        "1-lamport corrupt-committee underpayment must be rejected"
    );
    let mut forged_tape = stealth_tape.clone();
    forged_tape[2].clear.price -= 1;
    let forged_notes = run_stealth_ceiling(&market, &act3_locked_ladder, &stealth_terms, &forged_tape)
        .unwrap()
        .notes(&market, &stealth_terms);
    assert_eq!(
        verify_horizon(
            &horizon_pins,
            &market,
            &act3_locked_ladder,
            &stealth_terms,
            &forged_tape,
            &forged_notes,
        ),
        Err(StealthError::Tape),
        "forged horizon clearing tape must be rejected against pinned tape_cm"
    );

    // =========================================================================
    // ACT IV — Atomic Graduation into Keyless `AutopoieticVenue` Shielded AMM
    // =========================================================================

    assert!(venue.pool().is_none(), "pre-Act-IV curve has not yet graduated");
    let pre_grad_ticks = venue.build_128_tick_border().unwrap();
    let grad_orders = vec![
        build_launch_order(&market, &pre_grad_ticks, FlowSide::Buy, 105, 110_000, false, 701),
        build_launch_order(&market, &pre_grad_ticks, FlowSide::Buy, 104, 95_000, false, 702),
        build_launch_order(&market, &pre_grad_ticks, FlowSide::Buy, 103, 85_000, false, 703),
        build_launch_order(&market, &pre_grad_ticks, FlowSide::Buy, 102, 75_000, false, 704),
    ];
    let grad_epoch = launch_epoch + 2;
    let act4 = venue
        .apply_dark_cow_clearing(10, 10, grad_epoch, &grad_orders)
        .expect("Act IV graduation clearing");
    assert!(act4.border.into > 0);

    let grad_reserves = venue.reserves();
    assert!(
        grad_reserves.sol_reserve >= params.graduation_sol_target,
        "SOL reserve ({}) must reach graduation_sol_target ({})",
        grad_reserves.sol_reserve,
        params.graduation_sol_target
    );
    assert!(
        venue.build_128_tick_border().is_err(),
        "graduated venue must retire bonding curve"
    );

    let pool = venue.pool().expect("graduated keyless AutopoieticVenue");
    let pool_key = venue.pool_key().expect("graduated VenueKey");
    assert_eq!(pool.vault.quote, grad_reserves.sol_reserve);
    assert_eq!(pool.vault.base_lots, grad_reserves.token_reserve);
    assert!(pool.vault.is_backed(pool_key));
    let floor_lp_asset = lp_sub_asset(&venue_home, grad_epoch);
    let floor_depth = pool.vault.depth();
    assert_eq!(
        net(&venue.pool_holds().expect("graduated pool balances"), floor_lp_asset),
        -i128::from(floor_depth),
        "permanent LP floor shares remain bound at venue_home"
    );

    // Live post-graduation shielded AMM buy and sell swaps on the graduated AutopoieticVenue.
    let buy_deltas = venue
        .trade_pool(grad_epoch + 1, 25_000)
        .expect("post-graduation shielded AMM buy");
    assert!(net(&buy_deltas, NATIVE) > 0 && net(&buy_deltas, venue.launch_asset()) == -25_000);
    let sell_deltas = venue
        .trade_pool(grad_epoch + 1, -10_000)
        .expect("post-graduation shielded AMM sell");
    assert!(net(&sell_deltas, NATIVE) < 0 && net(&sell_deltas, venue.launch_asset()) == 10_000);
    assert!(venue.pool().unwrap().vault.is_backed(venue.pool_key().unwrap()));

    // Post-cliff creator unlock at epoch 112 (`launch_epoch + min_cliff_epochs`), single-use.
    let unlocked_creator_note = venue
        .release_creator(launch_epoch + params.min_cliff_epochs)
        .expect("post-cliff creator note release");
    assert_eq!(unlocked_creator_note.amount, creator_alloc_amount);
    assert_eq!(unlocked_creator_note.app_tag, [0u8; 32]);
    assert!(
        venue
            .release_creator(launch_epoch + params.min_cliff_epochs + 1)
            .is_err(),
        "second creator note release must be refused"
    );

    eprintln!(
        "[bench] confidential_launchpad_e2e | ActI p0*={p0_star} lamports/tok (12 buyers, 3 perms, 0 snipe) | \
         ActII MVH1 Fast128 prove={fast128_prove_ms:.2}ms verify={fast128_verify_ms:.2}ms size={fast128_bytes}B, \
         Qrom128 prove={qrom128_prove_ms:.2}ms admit={qrom128_admit_ms:.2}ms size={qrom128_bytes}B, \
         CoW=${act2_gross_usd} (ΔP=0, Δres=0) | \
         ActIII StealthCeiling H=8 proceeds={} lamports (${}) across 2 quiet + 5 FOMO waves (0 red candles) | \
         ActIV graduated SOL={} tok={} into keyless AutopoieticVenue",
        ref_horizon.money,
        (u128::from(ref_horizon.money) * u128::from(USD_PER_SOL)) / u128::from(LAMPORT_PER_SOL),
        grad_reserves.sol_reserve,
        grad_reserves.token_reserve,
    );
}

/// An independent, small launch with one funded ceiling. Both sides exercise
/// the same reservation path, including a partial fill and an exact refund.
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
