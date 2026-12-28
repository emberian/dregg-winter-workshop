// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use crate::solana_squared::step::{Ledger, account};
use sdk::hash::{climb_path_64, derived_key, h as sdk_h, kv_leaf};
use sdk::lending_swap::{
    DEMO_CONFIG, OP_DEPOSIT_AND_BORROW, OP_LIQUIDATE, OP_REPAY_AND_WITHDRAW, OP_SEED_LIQUIDITY,
    OP_SET_ORACLE, OP_SWAP, ORACLE, OracleState, POOL, POSITIONS, PoolState, Position,
    borrower_tag56,
};
use sdk::{Context, StorageMap};

const INST: Root = [0x19, 0x20, 0x21, 0x22];
const CONTRACT: Address = [0xC001, 0xC002, 0xC003, 0xC004];
const CONTRACT_2: Address = [0xC101, 0xC102, 0xC103, 0xC104];
const ALICE: Address = [0xA101, 0xA102, 0xA103, 0xA104];
const BOB: Address = [0xB201, 0xB202, 0xB203, 0xB204];

fn batch_for(store: &KvStateStore, slot: u64) -> Batch {
    let accounts = vec![
        (CONTRACT, account(&[1; 4], &store.root())),
        (ALICE, account(&[2; 4], &ZERO)),
        (BOB, account(&[3; 4], &ZERO)),
        (DEMO_CONFIG.oracle_authority, account(&[4; 4], &ZERO)),
    ];
    let mut l = Ledger::genesis(accounts, &[]).unwrap();
    l.slot = slot;
    Batch::new(INST, &l)
}

#[test]
fn sdk_hash_matches_lean_golden_and_step_h() {
    let a = [1u64, 2, 3, 4];
    let b = [5u64, 6, 7, 8];
    let expected = [
        0x595df5b4c276cbf2u64,
        0x1fc80b999013bcc4,
        0x2132f13083d2ac5a,
        0x2967b1f418dee993,
    ];
    assert_eq!(sdk_h(a, b), expected);
    assert_eq!(sdk_h(a, b), h(a, b));
    // Domain separation between empty/present zero and distinct namespaces.
    let ns1 = sdk::ns_id(*b"MAPONE01");
    let ns2 = sdk::ns_id(*b"MAPTWO01");
    assert_ne!(derived_key(ns1, [0; 4]), derived_key(ns2, [0; 4]));
    assert_ne!(kv_leaf(ns1, [0; 4], ZERO, true), kv_leaf(ns1, [0; 4], ZERO, false));
    assert_eq!(kv_leaf(ns1, [0; 4], ZERO, false), ZERO);
}

#[test]
fn kv_state_store_depth64_edge_keys_zero_value_vs_absence_and_100k_positions() {
    // 1. Edge keys (0, 1, u64::MAX - 1, u64::MAX) and explicit zero-value vs absence discipline.
    let map = StorageMap::<u64, u64>::new(*b"EDGEU641");
    let mut s = KvStateStore::new();
    let empty_root = s.root();
    assert_eq!(empty_root, empty64(KV_DEPTH));

    let edge_keys = [0u64, 1, 2, u64::MAX - 1, u64::MAX];
    for &k in &edge_keys {
        assert_eq!(s.get_map(&map, k).unwrap(), None);
        let sibs = s.put_map(&map, k, 0u64).unwrap();
        let idx = derived_key(map.namespace(), [k, 0, 0, 0])[0];
        let leaf = kv_leaf(map.namespace(), [k, 0, 0, 0], [0; 4], true);
        assert_eq!(climb_path_64(leaf, idx, &sibs), s.root());
        // Present zero value MUST be strictly distinguishable from absence!
        assert_ne!(s.root(), empty_root);
        assert_eq!(s.get_map(&map, k).unwrap(), Some(0u64));
    }
    // Verify sibling openings for ALL inserted edge keys simultaneously against final root.
    for &k in &edge_keys {
        let idx = derived_key(map.namespace(), [k, 0, 0, 0])[0];
        let sibs = s.siblings(map.namespace(), [k, 0, 0, 0]);
        let present_leaf = kv_leaf(map.namespace(), [k, 0, 0, 0], [0; 4], true);
        assert_eq!(climb_path_64(present_leaf, idx, &sibs), s.root());
        assert_ne!(climb_path_64(ZERO, idx, &sibs), s.root());
    }
    // Update key 0 and u64::MAX to nonzero, then remove every key and confirm history-independent root!
    s.put_map(&map, 0u64, 42).unwrap();
    s.put_map(&map, u64::MAX, 99).unwrap();
    assert_eq!(s.get_map(&map, 0u64).unwrap(), Some(42));
    assert_eq!(s.get_map(&map, u64::MAX).unwrap(), Some(99));
    for &k in &edge_keys {
        s.remove_raw(map.namespace(), [k, 0, 0, 0]).unwrap();
        assert_eq!(s.get_map(&map, k).unwrap(), None);
    }
    assert_eq!(s.len(), 0);
    assert_eq!(s.root(), empty_root, "deleting all keys must restore exact canonical empty root");

    // 1b. Direct GuestKv decoder negatives: duplicate raw key, noncanonical presence, nonzero value
    //     when absent, and nonzero inactive row MUST all be refused!
    {
        let ns = map.namespace();
        let mut dup_rows = [[0u64; ROW_WORDS]; 2];
        dup_rows[0] = [ns, 7, 0, 0, 0, 1, 0, 0, 0, 1];
        dup_rows[1] = [ns, 7, 0, 0, 0, 2, 0, 0, 0, 1];
        assert_eq!(GuestKv::<2>::open(&mut dup_rows, 2).err(), Some(ContractError::Layout));

        let mut bad_pres = [[0u64; ROW_WORDS]; 2];
        bad_pres[0] = [ns, 7, 0, 0, 0, 0, 0, 0, 0, 2];
        assert_eq!(GuestKv::<2>::open(&mut bad_pres, 1).err(), Some(ContractError::Layout));

        let mut bad_abs_val = [[0u64; ROW_WORDS]; 2];
        bad_abs_val[0] = [ns, 7, 0, 0, 0, 9, 0, 0, 0, 0];
        assert_eq!(GuestKv::<2>::open(&mut bad_abs_val, 1).err(), Some(ContractError::Layout));

        let mut nonzero_inactive = [[0u64; ROW_WORDS]; 2];
        nonzero_inactive[0] = [ns, 7, 0, 0, 0, 0, 0, 0, 0, 1];
        nonzero_inactive[1][0] = 1; // row 1 is inactive (active = 1) yet nonzero!
        assert_eq!(GuestKv::<2>::open(&mut nonzero_inactive, 1).err(), Some(ContractError::Layout));
    }

    // 2. Populate 100,000 (10^5) sparse Address -> Position entries and run the full lending & swap
    //    lifecycle through RecordingKv + GuestKv against the real 100k-slot depth-64 Merkle root!
    let t0 = std::time::Instant::now();
    let mut store = KvStateStore::new();
    const N_POSITIONS: u64 = 100_000;
    for i in 0..N_POSITIONS {
        let user: Address = [0x1000_0000 + i, 0x2000_0000 ^ i, 0x3000_0000 + (i << 1), 0x4000_0000];
        let pos = Position {
            collateral_a: 100 + (i % 900),
            debt_b: 50 + (i % 400),
            last_slot: 1,
            owner_tag: borrower_tag56(user),
        };
        store.put_map(&POSITIONS, user, pos).unwrap();
    }
    let seed_ms = t0.elapsed().as_millis();
    assert_eq!(store.len(), N_POSITIONS as usize);
    println!("KvStateStore populated {N_POSITIONS} depth-64 sparse positions in {seed_ms} ms");

    // Step A (Mode 0 Bundle): Oracle sets Asset A price to $2.00 (2_000_000).
    let call_oracle = Context::<4>::pack_call_arg(OP_SET_ORACLE, 2_000_000).unwrap();
    let oracle_intent = BundleIntent::from_simulation::<3, 4>(
        DEMO_CONFIG.oracle_authority,
        CONTRACT,
        0,
        0,
        0,
        call_oracle,
        10,
        &store,
        |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
    )
    .unwrap();
    assert_eq!(oracle_intent.keys.len(), 1);
    let b_oracle = PortfolioBundle::<3>::new([1; 4], vec![oracle_intent]).unwrap();
    let prep_oracle = b_oracle
        .prepare::<4>(
            0,
            &batch_for(&store, 10),
            &store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    store = prep_oracle.after().clone();
    assert_eq!(store.get_cell(&ORACLE).unwrap().unwrap().price_a_in_b_e6, 2_000_000);

    // Step B (Mode 1 Portfolio): LP (Bob) seeds pool with +10_000 A and +20_000 B atomically.
    let seed_rights = multi_asset_transfers(&[
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, BOB, CONTRACT, 10_000),
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, BOB, CONTRACT, 20_000),
    ])
    .unwrap();
    let seed_plan = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_SEED_LIQUIDITY, 1).unwrap(),
        vec![(CONTRACT, Moves::default())],
        vec![(BOB, Moves::default())],
        seed_rights,
        0,
    )
    .unwrap();
    let prep_seed = seed_plan
        .prepare_contract::<3, 4>(
            CONTRACT,
            BOB,
            &batch_for(&store, 11),
            &store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    store = prep_seed.after().clone();
    assert_eq!(
        store.get_cell(&POOL).unwrap().unwrap(),
        PoolState { reserve_a: 10_000, reserve_b: 20_000, total_collateral_a: 0, total_debt_b: 0 }
    );

    // Step C (Mode 1 Portfolio): Alice atomically deposits +1_000 A and borrows -1_200 B (60% LTV <= 75%).
    let db_rights = multi_asset_transfers(&[
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, ALICE, CONTRACT, 1_000),
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, CONTRACT, ALICE, 1_200),
    ])
    .unwrap();
    let db_plan = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_DEPOSIT_AND_BORROW, 2).unwrap(),
        vec![(CONTRACT, Moves::default())],
        vec![(ALICE, Moves::default())],
        db_rights,
        0,
    )
    .unwrap();
    let prep_db = db_plan
        .prepare_contract::<3, 4>(
            CONTRACT,
            ALICE,
            &batch_for(&store, 12),
            &store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    assert_eq!(prep_db.active_rows(), 3);
    store = prep_db.after().clone();
    assert_eq!(
        store.get_map(&POSITIONS, ALICE).unwrap().unwrap(),
        Position { collateral_a: 1_000, debt_b: 1_200, last_slot: 12, owner_tag: borrower_tag56(ALICE) }
    );
    // Spot-check untouched 100k-entry neighbor is completely intact!
    let sample_user: Address = [0x1000_0000 + 77_777, 0x2000_0000 ^ 77_777, 0x3000_0000 + (77_777 << 1), 0x4000_0000];
    assert_eq!(store.get_map(&POSITIONS, sample_user).unwrap().unwrap().collateral_a, 100 + (77_777 % 900));

    // Step D (Mode 1 Portfolio): Bob swaps +500 A -> -949 B: the most the curve gives, whatever is on loan.
    let swap_rights = multi_asset_transfers(&[
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, BOB, CONTRACT, 500),
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, CONTRACT, BOB, 949),
    ])
    .unwrap();
    let swap_plan = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_SWAP, 900).unwrap(),
        vec![(CONTRACT, Moves::default())],
        vec![(BOB, Moves::default())],
        swap_rights,
        0,
    )
    .unwrap();
    let prep_swap = swap_plan
        .prepare_contract::<3, 4>(
            CONTRACT,
            BOB,
            &batch_for(&store, 13),
            &store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    assert_eq!(prep_swap.active_rows(), 1);
    store = prep_swap.after().clone();

    // Step E (Mode 0 Bundle): Oracle crashes price to $1.40 (1_400_000) -> Alice LTV = 1200/1400 = 85.7% > 80%!
    let crash_arg = Context::<4>::pack_call_arg(OP_SET_ORACLE, 1_400_000).unwrap();
    let crash_intent = BundleIntent::from_simulation::<3, 4>(
        DEMO_CONFIG.oracle_authority,
        CONTRACT,
        0,
        0,
        0,
        crash_arg,
        14,
        &store,
        |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
    )
    .unwrap();
    let b_crash = PortfolioBundle::<3>::new([2; 4], vec![crash_intent]).unwrap();
    store = b_crash
        .prepare::<4>(
            0,
            &batch_for(&store, 14),
            &store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap()
        .after()
        .clone();

    // Step F (Mode 1 Portfolio): Liquidator Bob atomically repays +600 B and seizes -450 A from Alice!
    // max_seize_a = floor(600 * 1_000_000 * 10_500 / (1_400_000 * 10_000)) = 450.
    let liq_rights = multi_asset_transfers(&[
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, BOB, CONTRACT, 600),
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, CONTRACT, BOB, 450),
    ])
    .unwrap();
    let liq_plan = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_LIQUIDATE, borrower_tag56(ALICE)).unwrap(),
        vec![(CONTRACT, Moves::default())],
        vec![(BOB, Moves::default())],
        liq_rights,
        0,
    )
    .unwrap();
    let prep_liq = liq_plan
        .prepare_contract::<3, 4>(
            CONTRACT,
            BOB,
            &batch_for(&store, 15),
            &store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    store = prep_liq.after().clone();
    assert_eq!(
        store.get_map(&POSITIONS, ALICE).unwrap().unwrap(),
        Position { collateral_a: 550, debt_b: 600, last_slot: 15, owner_tag: borrower_tag56(ALICE) }
    );

    // Step G (Mode 1 Portfolio): Alice repays remaining +600 B and withdraws all -550 A -> position deleted!
    let repay_rights = multi_asset_transfers(&[
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, ALICE, CONTRACT, 600),
        (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, CONTRACT, ALICE, 550),
    ])
    .unwrap();
    let repay_plan = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_REPAY_AND_WITHDRAW, 3).unwrap(),
        vec![(CONTRACT, Moves::default())],
        vec![(ALICE, Moves::default())],
        repay_rights,
        0,
    )
    .unwrap();
    store = repay_plan
        .prepare_contract::<3, 4>(
            CONTRACT,
            ALICE,
            &batch_for(&store, 16),
            &store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap()
        .after()
        .clone();
    assert_eq!(store.get_map(&POSITIONS, ALICE).unwrap(), None);
}

#[test]
fn lending_swap_refuses_underwater_borrow_healthy_liquidation_over_seizure_fake_issuer_and_slippage() {
    let mut store = KvStateStore::new();
    store
        .put_cell(
            &ORACLE,
            OracleState {
                price_a_in_b_e6: 2_000_000,
                updated_slot: 1,
                max_ltv_bps: 7_500,
                liq_threshold_bps: 8_000,
            },
        )
        .unwrap();
    store
        .put_cell(
            &POOL,
            PoolState { reserve_a: 10_000, reserve_b: 18_800, total_collateral_a: 1_000, total_debt_b: 1_200 },
        )
        .unwrap();
    store
        .put_map(
            &POSITIONS,
            ALICE,
            Position { collateral_a: 1_000, debt_b: 1_200, last_slot: 1, owner_tag: borrower_tag56(ALICE) },
        )
        .unwrap();

    let try_port = |store: &KvStateStore, caller: Address, arg: u64, transfers: &[(Address, u64, Address, Address, u64)]| {
        let rights = multi_asset_transfers(transfers).unwrap();
        let plan = PortfolioRightsPlan::new(
            arg,
            vec![(CONTRACT, Moves::default())],
            vec![(caller, Moves::default())],
            rights,
            0,
        )
        .unwrap();
        plan.prepare_contract::<3, 4>(
            CONTRACT,
            caller,
            &batch_for(store, 2),
            store,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
    };

    // 1. Underwater borrow: Bob deposits 1_000 A ($2_000 value) and tries to borrow 1_501 B (> 75% LTV).
    assert!(try_port(
        &store,
        BOB,
        Context::<4>::pack_call_arg(OP_DEPOSIT_AND_BORROW, 1).unwrap(),
        &[
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, BOB, CONTRACT, 1_000),
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, CONTRACT, BOB, 1_501),
        ],
    )
    .is_err());

    // 2. Fake asset issuer: Bob tries to deposit collateral issued by an attacker instead of DEMO_CONFIG.asset_issuer!
    let fake_issuer: Address = [0xBAD1, 0xBAD2, 0xBAD3, 0xBAD4];
    assert!(try_port(
        &store,
        BOB,
        Context::<4>::pack_call_arg(OP_DEPOSIT_AND_BORROW, 2).unwrap(),
        &[
            (fake_issuer, DEMO_CONFIG.collateral_kind, BOB, CONTRACT, 10_000),
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, CONTRACT, BOB, 1_000),
        ],
    )
    .is_err());

    // 3. Liquidating a healthy position (Alice is at 60% LTV <= 80% liq threshold): MUST be refused!
    assert!(try_port(
        &store,
        BOB,
        Context::<4>::pack_call_arg(OP_LIQUIDATE, borrower_tag56(ALICE)).unwrap(),
        &[
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, BOB, CONTRACT, 600),
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, CONTRACT, BOB, 300),
        ],
    )
    .is_err());

    // 4. After price drops to $1.40, over-seizing (451 > 450 cap) AND self-liquidation MUST be refused!
    let mut crashed = store.clone();
    crashed
        .put_cell(
            &ORACLE,
            OracleState {
                price_a_in_b_e6: 1_400_000,
                updated_slot: 2,
                max_ltv_bps: 7_500,
                liq_threshold_bps: 8_000,
            },
        )
        .unwrap();
    assert!(try_port(
        &crashed,
        BOB,
        Context::<4>::pack_call_arg(OP_LIQUIDATE, borrower_tag56(ALICE)).unwrap(),
        &[
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, BOB, CONTRACT, 600),
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, CONTRACT, BOB, 451),
        ],
    )
    .is_err());
    assert!(try_port(
        &crashed,
        ALICE,
        Context::<4>::pack_call_arg(OP_LIQUIDATE, borrower_tag56(ALICE)).unwrap(),
        &[
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, ALICE, CONTRACT, 600),
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, CONTRACT, ALICE, 450),
        ],
    )
    .is_err());

    // 5. Unauthorized oracle update (Bob != oracle_authority): MUST be refused!
    assert!(BundleIntent::from_simulation::<3, 4>(
        BOB,
        CONTRACT,
        0,
        0,
        0,
        Context::<4>::pack_call_arg(OP_SET_ORACLE, 100).unwrap(),
        2,
        &store,
        |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
    )
    .is_err());

    // 6. AMM swap violating k-invariant or slippage floor: MUST be refused!
    assert!(try_port(
        &store,
        BOB,
        Context::<4>::pack_call_arg(OP_SWAP, 945).unwrap(), // slippage floor 945 > out 940
        &[
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, BOB, CONTRACT, 500),
            (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, CONTRACT, BOB, 940),
        ],
    )
    .is_err());
    // 500 A buys 949 B with the 30 bps fee, and not 950.
    let swap_a = |out_b: u64| {
        try_port(
            &store,
            BOB,
            Context::<4>::pack_call_arg(OP_SWAP, 0).unwrap(),
            &[
                (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, BOB, CONTRACT, 500),
                (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, CONTRACT, BOB, out_b),
            ],
        )
    };
    assert!(swap_a(949).is_ok());
    assert!(swap_a(950).is_err());

    // 7. A loan does not move the swap price: with nearly all of B lent, 100 B buys what it bought before (49 A) and no more.
    let swap_b = |lent: u64, out_a: u64| {
        let mut s = store.clone();
        s.put_cell(
            &POOL,
            PoolState { reserve_a: 10_000, reserve_b: 20_000 - lent, total_collateral_a: 15_000, total_debt_b: lent },
        )
        .unwrap();
        try_port(
            &s,
            BOB,
            Context::<4>::pack_call_arg(OP_SWAP, 0).unwrap(),
            &[
                (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.borrow_kind, BOB, CONTRACT, 100),
                (DEMO_CONFIG.asset_issuer, DEMO_CONFIG.collateral_kind, CONTRACT, BOB, out_a),
            ],
        )
    };
    for lent in [0, 19_999] {
        assert!(swap_b(lent, 49).is_ok(), "lent {lent}");
        assert!(swap_b(lent, 50).is_err(), "lent {lent}");
    }
}

#[test]
fn two_contract_atomic_rights_tx_composition_and_negatives() {
    // Two independent AMM swap pools (CONTRACT & CONTRACT_2) + user ALICE execute a split-route
    // multi-asset atomic swap inside ONE single RightsTx!
    let mut store1 = KvStateStore::new();
    let mut store2 = KvStateStore::new();
    let init_pool = PoolState { reserve_a: 10_000, reserve_b: 20_000, total_collateral_a: 0, total_debt_b: 0 };
    store1.put_cell(&POOL, init_pool).unwrap();
    store2.put_cell(&POOL, init_pool).unwrap();

    // Alice sends 500 A to CONTRACT (receives 940 B) AND 500 A to CONTRACT_2 (receives 940 B)
    // in ONE atomic multi-contract RightsTx!
    let mut rights = StepRightsBook::default();
    rights.0.push((OwingPort { home: DEMO_CONFIG.asset_issuer, kind: DEMO_CONFIG.collateral_kind, owner: ALICE }, -1_000));
    rights.0.push((OwingPort { home: DEMO_CONFIG.asset_issuer, kind: DEMO_CONFIG.collateral_kind, owner: CONTRACT }, 500));
    rights.0.push((OwingPort { home: DEMO_CONFIG.asset_issuer, kind: DEMO_CONFIG.collateral_kind, owner: CONTRACT_2 }, 500));
    rights.0.push((OwingPort { home: DEMO_CONFIG.asset_issuer, kind: DEMO_CONFIG.borrow_kind, owner: CONTRACT }, -940));
    rights.0.push((OwingPort { home: DEMO_CONFIG.asset_issuer, kind: DEMO_CONFIG.borrow_kind, owner: CONTRACT_2 }, -940));
    rights.0.push((OwingPort { home: DEMO_CONFIG.asset_issuer, kind: DEMO_CONFIG.borrow_kind, owner: ALICE }, 1_880));

    let plan = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_SWAP, 900).unwrap(),
        vec![(CONTRACT, Moves::default()), (CONTRACT_2, Moves::default())],
        vec![(ALICE, Moves::default())],
        rights,
        0,
    )
    .unwrap();

    let ledger = Ledger::genesis(
        vec![
            (CONTRACT, account(&[1; 4], &store1.root())),
            (CONTRACT_2, account(&[2; 4], &store2.root())),
            (ALICE, account(&[3; 4], &ZERO)),
        ],
        &[],
    )
    .unwrap();
    let b = Batch::new(INST, &ledger);
    let prep1 = plan
        .prepare_contract::<3, 4>(
            CONTRACT,
            ALICE,
            &b,
            &store1,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    let prep2 = plan
        .prepare_contract::<3, 4>(
            CONTRACT_2,
            ALICE,
            &b,
            &store2,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .unwrap();
    assert_eq!(prep1.after().get_cell(&POOL).unwrap().unwrap().reserve_a, 10_500);
    assert_eq!(prep1.after().get_cell(&POOL).unwrap().unwrap().reserve_b, 19_060);
    assert_eq!(prep2.after().get_cell(&POOL).unwrap().unwrap().reserve_a, 10_500);
    assert_eq!(prep2.after().get_cell(&POOL).unwrap().unwrap().reserve_b, 19_060);

    // Wrong-contract negative: preparing BOB (not in plan.programs) or mismatched store root MUST fail!
    assert!(plan
        .prepare_contract::<3, 4>(
            BOB,
            ALICE,
            &b,
            &store1,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .is_err());
    assert!(plan
        .prepare_contract::<3, 4>(
            CONTRACT,
            ALICE,
            &b,
            prep1.after(), // wrong pre-state root vs ledger
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .is_err());
    // Phantom-delta negative: adding an extra unrelated kind to CONTRACT's deltas MUST be refused by guest!
    let mut phantom = plan.rights.clone();
    phantom.0.push((OwingPort { home: DEMO_CONFIG.asset_issuer, kind: 99, owner: ALICE }, -1));
    phantom.0.push((OwingPort { home: DEMO_CONFIG.asset_issuer, kind: 99, owner: CONTRACT }, 1));
    let bad_plan = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_SWAP, 900).unwrap(),
        vec![(CONTRACT, Moves::default()), (CONTRACT_2, Moves::default())],
        vec![(ALICE, Moves::default())],
        phantom,
        0,
    )
    .unwrap();
    assert!(bad_plan
        .prepare_contract::<3, 4>(
            CONTRACT,
            ALICE,
            &b,
            &store1,
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
            |c, db| sdk::lending_swap::apply(&DEMO_CONFIG, c, db),
        )
        .is_err());
    // Different RightsTx.number changes tx digest (prevents cross-tx certificate reuse!).
    let other_num = PortfolioRightsPlan::new(
        Context::<4>::pack_call_arg(OP_SWAP, 901).unwrap(),
        vec![(CONTRACT, Moves::default()), (CONTRACT_2, Moves::default())],
        vec![(ALICE, Moves::default())],
        plan.rights.clone(),
        0,
    )
    .unwrap();
    assert_ne!(plan.tx(), other_num.tx());
}

/// Real compiled RV64IMC + Lean emitter marker mutual exclusion (3-way) AND explicit zero-value
/// vs absence (`Some(0)` vs `None`) on boundary keys `0` and `u64::MAX` via `ssq_kv_edge`!
#[test]
#[ignore = "requires Lean emitters (rv-cfg-key, rv-cfg-wit, panzk-verifier-emit) and scripts/riscv-rustc"]
fn portfolio_kv_marker_mutual_exclusion_and_edge_zero_values() {
    use crate::sem_vm::{SemOutcome, SemVmProgram};
    use std::{env, fs, path::PathBuf, process::Command};

    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let emitter = env::var_os("SSQ_PROGRAM_EMITTER")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("panzk/lean/.lake/build/bin/panzk-verifier-emit"));
    let rv_cfg_key = env::var_os("SSQ_RV_CFG_KEY")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("rvlift/lean/.lake/build/bin/rv-cfg-key"));
    let rv_cfg_wit = env::var_os("SSQ_RV_CFG_WIT")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo.join("rvlift/lean/.lake/build/bin/rv-cfg-wit"));
    let rustc_out = Command::new(repo.join("scripts/riscv-rustc")).output().expect("scripts/riscv-rustc");
    assert!(rustc_out.status.success());
    let rustc = String::from_utf8(rustc_out.stdout).unwrap().trim().to_string();

    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let work = Cleanup(env::temp_dir().join(format!("ssq-pkv-edge-{}-{nanos}", std::process::id())));
    fs::create_dir_all(&work.0).unwrap();
    let target_dir = work.0.join("target");
    let build = Command::new("cargo")
        .current_dir(repo.join("rvlift/guests"))
        .env("RUSTC", &rustc)
        .env("RUSTFLAGS", "-C target-feature=+c")
        .args([
            "build", "--locked", "-j4", "--release",
            "--target", "riscv64im-succinct-zkvm-elf",
            "--target-dir", target_dir.to_str().unwrap(),
            "--bin", "ssq_lending_swap", "--bin", "ssq_kv_edge", "--bin", "ssq_kv_vault", "--bin", "fib",
        ])
        .status()
        .unwrap();
    assert!(build.success(), "building RV64IMC guests failed");

    let rel = target_dir.join("riscv64im-succinct-zkvm-elf/release");
    for name in ["ssq_lending_swap", "ssq_kv_edge", "ssq_kv_vault", "fib"] {
        let d = work.0.join(name);
        fs::create_dir_all(&d).unwrap();
        assert!(Command::new(&rv_cfg_key).arg(rel.join(name)).arg(&d).status().unwrap().success());
    }

    // 3-way marker mutual exclusion:
    let run_emit = |args: &[String]| Command::new(&emitter).args(args).output().unwrap().status.success();
    let k = |n: &str| work.0.join(n).join("cfg.key").to_string_lossy().into_owned();
    let m = |n: &str| work.0.join(n).join("cfg.mosvk").to_string_lossy().into_owned();
    let o = |n: &str| work.0.join(n).to_string_lossy().into_owned();
    assert!(!run_emit(&["--rvcfg-port-leg".into(), k("ssq_lending_swap"), m("ssq_lending_swap"), "30".into(), "0".into(), o("bad1.s")]));
    assert!(!run_emit(&["--rvcfg-leg".into(), k("ssq_lending_swap"), m("ssq_lending_swap"), "30".into(), o("bad2.s")]));
    assert!(!run_emit(&["--rvcfg-kv-leg".into(), k("ssq_lending_swap"), m("ssq_lending_swap"), "3".into(), "0".into(), o("bad3.s")]));
    assert!(!run_emit(&["--rvcfg-portfolio-kv-leg".into(), k("ssq_kv_vault"), m("ssq_kv_vault"), "1".into(), "1".into(), "0".into(), o("bad4.s")]));
    assert!(!run_emit(&["--rvcfg-portfolio-kv-leg".into(), k("fib"), m("fib"), "1".into(), "1".into(), "0".into(), o("bad5.s")]));
    assert!(run_emit(&["--rvcfg-portfolio-kv-leg".into(), k("ssq_kv_edge"), m("ssq_kv_edge"), "2".into(), "1".into(), "0".into(), o("edge.semstate")]));

    // Execute real RV64IMC ssq_kv_edge against emitted Lean book:
    // insert Some(0) on keys 0 and u64::MAX, prove Some(0) != None, increment to 1, remove back to empty root!
    let edge_bytes = fs::read(work.0.join("edge.semstate")).unwrap();
    let edge_book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&edge_bytes).unwrap()));
    let edge_key = fs::read(work.0.join("ssq_kv_edge/cfg.key")).unwrap();
    let edge_vk = fs::read(work.0.join("ssq_kv_edge/cfg.mosvk")).unwrap();
    let edge_prog = PortfolioProgram::new(&edge_key, &edge_vk, 2, 1, 0, edge_book).unwrap();
    let edge_guest = PortfolioGuest {
        runner: &rv_cfg_wit,
        elf: &rel.join("ssq_kv_edge"),
        key_dir: &work.0.join("ssq_kv_edge"),
    };
    let edge_table = StorageMap::<u64, u64>::new(*b"EDGEU641");
    let edge_apply = |ctx: &Context<1>, db: &mut dyn KvStorage| -> std::result::Result<(), ContractError> {
        let key = match ctx.arg_u56() {
            0 => 0u64,
            1 => u64::MAX,
            x => x,
        };
        match ctx.op() {
            1 => {
                db.set_raw(edge_table.namespace(), [key, 0, 0, 0], [0; 4])
            }
            2 => {
                if db.get_raw(edge_table.namespace(), [key, 0, 0, 0])? != Some([0; 4]) {
                    return Err(ContractError::Refused);
                }
                db.set_raw(edge_table.namespace(), [key, 0, 0, 0], [1, 0, 0, 0])
            }
            3 => {
                if db.get_raw(edge_table.namespace(), [key, 0, 0, 0])?.is_none() {
                    return Err(ContractError::Refused);
                }
                db.remove_raw(edge_table.namespace(), [key, 0, 0, 0])
            }
            _ => Err(ContractError::InvalidOp),
        }
    };
    let mut store = KvStateStore::new();
    let empty_root = store.root();
    let mut step_id = 0usize;
    for key_sel in [0u64, 1u64] {
        // op 1: insert Some(0)
        for op in [1u8, 2u8, 3u8] {
            step_id += 1;
            let arg = Context::<1>::pack_call_arg(op, key_sel).unwrap();
            let intent = BundleIntent::from_simulation::<2, 1>(
                ALICE, CONTRACT, 0, 0, 0, arg, step_id as u64, &store,
                |c, db| edge_apply(c, db),
            ).unwrap();
            let bundle = PortfolioBundle::<2>::new([step_id as u64; 4], vec![intent]).unwrap();
            let prep = bundle.prepare::<1>(
                0, &batch_for(&store, step_id as u64), &store,
                |c, db| edge_apply(c, db),
                |c, db| edge_apply(c, db),
            ).unwrap();
            let wit = edge_guest.record(prep, &work.0.join(format!("edge_tr_{step_id}"))).unwrap();
            let exec = edge_prog.execute(&wit).unwrap();
            assert_eq!(exec.statement.outcome, SemOutcome::Ok);
            if op == 1 {
                assert_ne!(exec.statement.settled_root, empty_root, "Some(0) MUST change Merkle root vs None");
            }
            store = wit.after().clone();
        }
        assert_eq!(store.root(), empty_root, "removing key {key_sel} must restore exact empty root");
    }
}
