// SPDX-License-Identifier: Apache-2.0 OR MIT
use dreggference_wire::col_dispute::{ptq1_block_leaf_hash, PTQ1_BLOCK_BYTES, TILE};
use dreggference_wire::pouw::{
    block_admissible, decode_ptq1_block_mod_p, kronecker_unfold_rank, ptq1_inadmissible_minor,
    TileDisputeBundle, TileOpeningKind,
};
use dreggference_wire::protocol::{
    compute_payment_split, compute_ed448_fraud_slash_split, compute_reputation_weight,
    compute_slash_split, ptq1_inadmissible_minor_noalloc, registry, InitConfigArgs, ModelRecord,
    OperatorBond, ProtocolConfig, RegisterModelArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
    ED448_FRAUD_FINDER_BPS,
};
use dreggference_wire::{merkle_verify, Prime, PRIMES18};

const FIXTURE_TILE_PTQ1: &[u8] = include_bytes!("../../../tests/fixtures/winning_tile_ptq1_r128.bin");
const FIXTURE_INADMISSIBLE_H128: &[u8] =
    include_bytes!("../../../tests/fixtures/inadmissible_ptq1_stacked_h_r128.bin");

#[test]
fn payment_split_conserves_every_atomic_unit() {
    for total in [0, 1, 2, 3, 7, 99, 101, 1_000_000, u64::MAX] {
        for royalty in [0, 1, 500, 2_500] {
            for is_dregg in [false, true] {
                let s =
                    compute_payment_split(total, is_dregg, DEFAULT_TREASURY_BPS, royalty).unwrap();
                assert_eq!(s.creator_royalty + s.worker_payout + s.treasury_payout, total);
                if is_dregg {
                    assert_eq!(s.treasury_payout, 0);
                    assert_eq!(s.worker_payout + s.creator_royalty, total);
                }
            }
        }
    }
    assert!(compute_payment_split(100, false, 10_001, 0).is_none());
    assert!(compute_payment_split(100, false, 0, 10_001).is_none());
}

#[test]
fn slash_split_and_reputation_weight_invariants() {
    for total in [0, 1, 2, 3, 10_000, u64::MAX] {
        let (slash, bounty, treasury) = compute_slash_split(total, DEFAULT_SLASH_BPS).unwrap();
        assert_eq!(bounty + treasury, slash);
        assert!(slash <= total);

        let (ed_slash, finder, ed_treasury) =
            compute_ed448_fraud_slash_split(total, DEFAULT_SLASH_BPS).unwrap();
        assert_eq!(ed_slash, slash);
        assert_eq!(finder + ed_treasury, ed_slash);
        assert_eq!(finder, ((ed_slash as u128) * (ED448_FRAUD_FINDER_BPS as u128) / 10_000) as u64);
        assert!(ed_treasury >= finder * 9);
    }
    assert!(compute_ed448_fraud_slash_split(10_000, 10_001).is_none());
    assert_eq!(compute_reputation_weight(100, 50, 0), 50);
    assert_eq!(compute_reputation_weight(100, 50, 15), 200);
    assert_eq!(compute_reputation_weight(100, 50, 100), 200);
}

#[test]
fn zero_alloc_ptq1_inadmissible_matches_hfhss_wire_exactly() {
    // 1. Stacked Walsh-Hadamard H_128 fixture must be caught by zero-alloc verifier.
    let bad_root: [u8; 32] = FIXTURE_INADMISSIBLE_H128[..32].try_into().unwrap();
    let bad_bundle = TileDisputeBundle::from_bytes(&FIXTURE_INADMISSIBLE_H128[32..]).unwrap();
    let TileOpeningKind::InadmissiblePtq1Block {
        prime_idx,
        bl,
        bj,
        off_diag_idx,
        ref opening,
    } = bad_bundle.opening
    else {
        panic!("expected InadmissiblePtq1Block");
    };
    let leaf = ptq1_block_leaf_hash(bl as usize, bj as usize, &opening.blocks, &opening.q);
    assert!(merkle_verify(
        &bad_root,
        leaf,
        (bl as usize) * (bad_bundle.dims.n / TILE) + (bj as usize),
        &opening.path
    ));
    let f = Prime::new(PRIMES18[prime_idx as usize]);
    let decoded = decode_ptq1_block_mod_p(&opening.blocks, &opening.q, &f);
    assert_eq!(kronecker_unfold_rank(&decoded, TILE, &f), 1);
    assert!(!block_admissible(&decoded, TILE, &f));
    assert!(ptq1_inadmissible_minor_noalloc(
        &opening.blocks,
        &opening.q,
        &f,
        off_diag_idx
    ));

    // 2. Honest admissible PTQ1_0 tile must NEVER be flagged inadmissible.
    let honest_bundle = TileDisputeBundle::from_bytes(&FIXTURE_TILE_PTQ1[32..]).unwrap();
    let TileOpeningKind::Ptq1(ref po) = honest_bundle.opening else {
        panic!("expected Ptq1 opening");
    };
    for &p in &PRIMES18[..4] {
        let pf = Prime::new(p);
        for sel in 0..12 {
            assert!(!ptq1_inadmissible_minor_noalloc(&po.blocks, &po.q, &pf, sel));
            assert_eq!(
                ptq1_inadmissible_minor_noalloc(&po.blocks, &po.q, &pf, sel),
                ptq1_inadmissible_minor(&po.blocks, &po.q, &pf, sel)
            );
        }
    }

    // 3. Pseudorandom blocks and zero-scale degenerate blocks agree bit-for-bit with hfhss-wire.
    let mut seed = 71u32;
    let mut byte = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        (seed >> 24) as u8
    };
    let blocks: Vec<u8> = (0..TILE * PTQ1_BLOCK_BYTES).map(|_| byte()).collect();
    let mut scales: Vec<i8> = (0..TILE).map(|_| byte() as i8).collect();
    scales[0] = -128;
    for &p in &[PRIMES18[0], PRIMES18[4], PRIMES18[17]] {
        let pf = Prime::new(p);
        for q in [&scales[..], &[0i8; TILE][..]] {
            for sel in [0u8, 5, 11] {
                assert_eq!(
                    ptq1_inadmissible_minor_noalloc(&blocks, q, &pf, sel),
                    ptq1_inadmissible_minor(&blocks, q, &pf, sel)
                );
            }
        }
    }
}

#[test]
fn account_and_registry_in_place_codecs_roundtrip() {
    let cfg = ProtocolConfig {
        authority: [1; 32],
        dregg_mint: [2; 32],
        builder_treasury: [3; 32],
        col_dispute_program_id: [4; 32],
        treasury_bps: DEFAULT_TREASURY_BPS,
        slash_bps: DEFAULT_SLASH_BPS,
        unbond_slots: 600,
        challenge_window_slots: 10,
        max_bond_cap: 100_000,
        min_operator_bond: 1_000,
        active_operator_count: 1,
        dregg_decimals: 6,
        bump: 254,
    };
    let mut buf = [0u8; ProtocolConfig::LEN];
    cfg.pack(&mut buf).unwrap();
    assert_eq!(ProtocolConfig::unpack(&buf), Some(cfg));

    let model = ModelRecord {
        model_id: 7,
        registrar: [5; 32],
        ptq1_merkle_root: [6; 32],
        dim_m: 1,
        dim_k: 5120,
        dim_n: 128,
        dim_r: 128,
        num_layers: 401,
        block_admissible_flag: 1,
        creator_royalty_pubkey: [7; 32],
        royalty_bps: 500,
        bump: 253,
        w_mat_root: [9; 32],
        h_mat_root: [10; 32],
        case_a_len: 16_384,
        scale_mode: 0,
        scale_shift_s: 0,
    };
    assert_eq!(ModelRecord::LEN, 206);
    assert!(model.is_manifest());
    let mut mbuf = [0u8; ModelRecord::LEN];
    model.pack(&mut mbuf).unwrap();
    assert_eq!(ModelRecord::unpack(&mbuf), Some(model));

    let bond = OperatorBond {
        operator: [8; 32],
        vault: [9; 32],
        bonded_amount: 50_000,
        unbonding_amount: 0,
        unbond_requested_slot: 0,
        unbond_ready_slot: 0,
        withdraw_locked_until_slot: 0,
        epochs_clean: 3,
        reputation_weight: 100_000,
        slashed_count: 0,
        active_challenges: 0,
        active_disputes: 0,
        total_slashed: 0,
        auto_compound: 1,
        active: 1,
        bump: 252,
        vault_bump: 251,
        last_clean_epoch: 12,
    };
    assert_eq!(OperatorBond::LEN, 168);
    let mut bbuf = [0u8; OperatorBond::LEN];
    bond.pack(&mut bbuf).unwrap();
    assert_eq!(OperatorBond::unpack(&bbuf), Some(bond));

    let mut reg = vec![0u8; registry::LEN];
    registry::init(&mut reg, 250).unwrap();
    assert_eq!(registry::insert(&mut reg, &[1; 32], 10).unwrap(), 1);
    assert_eq!(registry::insert(&mut reg, &[2; 32], 20).unwrap(), 2);
    assert_eq!(registry::insert(&mut reg, &[1; 32], 30).unwrap(), 2);
    assert_eq!(registry::entry(&reg, 0), Some(([1; 32], 30)));
    assert_eq!(registry::remove(&mut reg, &[1; 32]).unwrap(), 1);
    assert_eq!(registry::entry(&reg, 0), Some(([2; 32], 20)));

    let init_args = InitConfigArgs {
        col_dispute_program_id: [1; 32],
        dregg_mint: [2; 32],
        builder_treasury: [3; 32],
        treasury_bps: DEFAULT_TREASURY_BPS,
        slash_bps: DEFAULT_SLASH_BPS,
        unbond_slots: 100,
        challenge_window_slots: 10,
        max_bond_cap: 100_000,
        min_operator_bond: 1_000,
        dregg_decimals: 6,
    };
    let enc = init_args.encode_bytes();
    assert_eq!(InitConfigArgs::decode(&enc[1..]), Some(init_args));

    let reg_args = RegisterModelArgs {
        model_id: 1,
        ptq1_merkle_root: [9; 32],
        dim_m: 1,
        dim_k: 5120,
        dim_n: 128,
        dim_r: 128,
        num_layers: 401,
        block_admissible_flag: 1,
        creator_royalty_pubkey: [8; 32],
        royalty_bps: 250,
    };
    let renc = reg_args.encode_bytes();
    assert_eq!(RegisterModelArgs::decode(&renc[1..]), Some(reg_args));
}
