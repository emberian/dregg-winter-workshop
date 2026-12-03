// SPDX-License-Identifier: Apache-2.0 OR MIT
use dreggference_wire::{
    codec::{unpack_l2_witness, unpack_wide},
    fp::{reduce122, reduce128, Fp, P},
    outer_lab::{outer_lab_statement_digest, OuterLabPlan, OLAB_STMT_MAGIC},
    pouw::{
        check_block_inadmissible_fast, decode_ptq1_block_mod_p, ptq1_inadmissible_minor,
        tile_arith_fits, Prime, PRIMES18, PTQ1_BLOCK_BYTES, TILE,
    },
    protocol::compute_settlement_split,
    ring71::{Ring71Coeff, Ring71CoeffSbfExt as _, DEG71, RING71_WIRE_BYTES},
};

#[test]
fn reductions_match_integer_remainder_at_word_and_modulus_boundaries() {
    let p = u128::from(P);
    for x in [
        0,
        1,
        p - 1,
        p,
        p + 1,
        p * p - 1,
        p * p,
        1u128 << 64,
        (1u128 << 122) - 1,
        1u128 << 122,
        u128::MAX,
    ] {
        assert_eq!(u128::from(reduce128(x)), x % p);
        if x < (1u128 << 122) {
            assert_eq!(u128::from(reduce122(x)), x % p);
        }
    }
}

#[test]
fn ring_encoding_rejects_noncanonical_limbs_and_padding() {
    let r = Ring71Coeff(core::array::from_fn(|i| Fp::new(P - i as u64 - 1)));
    let mut bytes = r.to_wire_bytes();
    assert_eq!(Ring71Coeff::from_wire_bytes(&bytes), Some(r));
    bytes[RING71_WIRE_BYTES - 1] |= 0x80;
    assert!(Ring71Coeff::from_wire_bytes(&bytes).is_none());
    let mut bytes = [0; RING71_WIRE_BYTES];
    bytes[..8].copy_from_slice(&P.to_le_bytes());
    assert!(Ring71Coeff::from_wire_bytes(&bytes).is_none());
    let c = Ring71Coeff::from_signed(&core::array::from_fn::<_, DEG71, _>(|i| i as i64 % 5 - 2));
    assert_eq!(r.mul(&c), r.mul_short_chal(&c));
}

#[test]
fn compressed_ptq1_minors_match_expanded_matrix_for_all_selectors() {
    let mut seed = 71u32;
    let mut byte = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        (seed >> 24) as u8
    };
    let blocks: Vec<_> = (0..TILE * PTQ1_BLOCK_BYTES).map(|_| byte()).collect();
    let mut scales: Vec<_> = (0..TILE).map(|_| byte() as i8).collect();
    scales[0] = -128;
    for &p in &PRIMES18 {
        let f = Prime::new(p);
        for scales in [&scales[..], &[0; TILE][..]] {
            let expanded = decode_ptq1_block_mod_p(&blocks, scales, &f);
            for selector in 0..12 {
                assert_eq!(
                    ptq1_inadmissible_minor(&blocks, scales, &f, selector),
                    check_block_inadmissible_fast(&expanded, TILE, &f, selector)
                );
            }
        }
    }
}

#[test]
fn tile_bound_matches_native_accumulator_width() {
    let max_r = (u32::MAX - 250) / (250 * 250);
    assert!(tile_arith_fits(251, max_r as usize));
    assert!(!tile_arith_fits(251, max_r as usize + 1));
    assert!(!tile_arith_fits(0, TILE));
}

#[test]
fn codecs_reject_counts_exceeding_the_payload() {
    assert!(unpack_wide(&[64], usize::MAX).is_none());
    assert!(unpack_l2_witness(&[4], usize::MAX).is_none());
}

#[test]
fn plan_requires_canonical_encodings() {
    let fixture = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r1.bin");
    assert_eq!(&fixture[..4], &OLAB_STMT_MAGIC);
    assert!(outer_lab_statement_digest(fixture).is_some());
    // Skip OLAB(4) + crs_seed(32) + lane_seed(32) + proto_len(2) + proto + rhs(534) to reach plan bytes.
    let proto_len = u16::from_le_bytes(fixture[68..70].try_into().unwrap()) as usize;
    let plan_off = 70 + proto_len + RING71_WIRE_BYTES;
    let mut plan_slice = &fixture[plan_off..];
    assert!(OuterLabPlan::read_from(&mut plan_slice).is_some());
    let mut bad = fixture[plan_off..].to_vec();
    let first_round = 4 + 16 + 1;
    bad[first_round + 16] = 2; // non-canonical bool for commit_t
    assert!(OuterLabPlan::read_from(&mut &bad[..]).is_none());
}

#[test]
fn settlement_conserves_each_atomic_unit_including_odd_remainders() {
    for total in [0, 1, 2, 3, 7, 99, 101, u64::MAX] {
        for royalty in [0, 1, 2_500] {
            for native_token in [false, true] {
                let s =
                    compute_settlement_split(total, native_token, 1_500, 1_500, royalty).unwrap();
                assert_eq!(
                    s.creator_royalty
                        + s.treasury_payout
                        + s.gpu_payout
                        + s.custodian_payouts.iter().sum::<u64>(),
                    total
                );
            }
        }
    }
}

#[test]
fn committees_require_three_distinct_operators() {
    use dreggference_wire::protocol::select_committee;
    assert_eq!(
        select_committee(&[1; 32], &[[1; 32], [2; 32], [1; 32]], &[1; 3], &[7; 32], 0),
        None
    );
    assert!(
        select_committee(&[1; 32], &[[1; 32], [2; 32], [3; 32]], &[1; 3], &[7; 32], 0).is_some()
    );
}

#[test]
fn settlement_rejects_out_of_range_basis_points() {
    assert!(compute_settlement_split(u64::MAX, false, 1, 10_000, 0).is_none());
    assert!(compute_settlement_split(u64::MAX, false, 0, 0, 10_001).is_none());
}

#[test]
fn native_attestation_offsets_require_canonical_non_torsion_points() {
    use dreggference_wire::protocol::{
        build_ed25519_batch3_ix_data, verify_ed25519_batch3_ix_data,
    };
    let mut base = [0x66; 32];
    base[0] = 0x58;
    let mut sig = [0; 64];
    sig[..32].copy_from_slice(&base);
    let msg = [42; 32];
    let matches = |keys, sigs| {
        let data = build_ed25519_batch3_ix_data(&keys, &msg, &sigs);
        verify_ed25519_batch3_ix_data(&data, &keys, &msg, &sigs)
    };
    // This parser checks offsets and encodings. The precompile verifies the equation.
    assert!(matches([base; 3], [sig; 3]));
    for point in [[0; 32], [0xff; 32]] {
        assert!(!matches([point; 3], [sig; 3]));
        let mut bad_r = sig;
        bad_r[..32].copy_from_slice(&point);
        assert!(!matches([base; 3], [bad_r; 3]));
    }
}

#[test]
fn weighted_selection_uses_the_snapshot_and_excludes_zero_stake() {
    use dreggference_wire::protocol::select_committee;
    let keys = [[1; 32], [2; 32], [3; 32], [4; 32]];
    let weights = [1, 1, 1u128 << 96, 0];
    // Fixed beacon vectors make this test deterministic.
    for id in 0..64 {
        let draw = select_committee(&[1; 32], &keys, &weights, &[9; 32], id).unwrap();
        assert_eq!(draw[0], keys[2]);
        assert!(!draw.contains(&keys[3]));
        assert_ne!(draw[1], draw[2]);
    }
}
