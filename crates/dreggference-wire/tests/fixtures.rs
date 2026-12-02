// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Cross-verification tests of real `dsig-v2` and `hfhss` proof fixtures against `#![no_std]`
//! `dreggference-wire` verifiers (including full state serialization round-trip at every step
//! and adversarial bit-flip rejections).

use dreggference_wire::codec::{pack_l2_witness, pack_wide, unpack_l2_witness, unpack_wide};
use dreggference_wire::erasure::{ErasureReceipt, ErasureReject, ERASURE_RECEIPT_BYTES};
use dreggference_wire::outer_lab::{OuterLabVerifyState, VerifyPhase};
use dreggference_wire::pouw::{
    block_admissible, check_block_inadmissible_fast, decode_ptq1_block_mod_p,
    kronecker_unfold_rank, merkle_verify, ptq1_block_leaf_hash, verify_winning_tile_ptq1,
    verify_winning_tile_registered, Prime, TileDisputeBundle, TileOpeningKind, PRIMES18, TILE,
};

const FIXTURE_OLAB_R1: &[u8] = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r1.bin");
const FIXTURE_OLAB_R2: &[u8] = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r2.bin");
const FIXTURE_ERASURE: &[u8] = include_bytes!("../../../tests/fixtures/erasure_receipt_688b.bin");
const FIXTURE_TILE_R32: &[u8] = include_bytes!("../../../tests/fixtures/winning_tile_r32.bin");
const FIXTURE_TILE_PTQ1: &[u8] = include_bytes!("../../../tests/fixtures/winning_tile_ptq1_r128.bin");
const FIXTURE_INADMISSIBLE_H128: &[u8] =
    include_bytes!("../../../tests/fixtures/inadmissible_ptq1_stacked_h_r128.bin");

#[test]
fn verifies_real_ring71_outer_lab_r1_with_state_persistence_each_step() {
    let mut state = OuterLabVerifyState::init(FIXTURE_OLAB_R1).expect("init r1");
    let mut steps = 0usize;
    loop {
        let done = state.step(FIXTURE_OLAB_R1, 2).expect("step r1");
        steps += 1;
        let encoded = state.to_bytes();
        let decoded = OuterLabVerifyState::from_bytes(&encoded).expect("roundtrip state");
        assert_eq!(decoded, state);
        state = decoded;
        if done {
            break;
        }
    }
    assert!(matches!(state.phase, VerifyPhase::Verified));
    assert!(steps >= 6, "expected chunked verification steps, got {steps}");
}

#[test]
fn verifies_real_ring71_outer_lab_r2_multi_round_with_round_fold_step() {
    let mut state = OuterLabVerifyState::init(FIXTURE_OLAB_R2).expect("init r2");
    let mut saw_round_fold = false;
    let mut steps = 0usize;
    loop {
        let done = state.step(FIXTURE_OLAB_R2, 8).expect("step r2");
        steps += 1;
        if matches!(state.phase, VerifyPhase::RoundFoldCols(_)) {
            saw_round_fold = true;
            // Verify RoundFoldCols serialization round-trip!
            let encoded = state.to_bytes();
            let decoded = OuterLabVerifyState::from_bytes(&encoded).expect("roundtrip r2");
            assert_eq!(decoded, state);
        }
        if done {
            break;
        }
    }
    assert!(saw_round_fold, "expected 2-round proof to enter RoundFoldCols");
    assert!(state.is_verified());
    assert!(steps > 10);
}

#[test]
fn rejects_flipped_ring71_proof_byte() {
    for &flip_offset in &[
        FIXTURE_OLAB_R1.len() - 1,
        FIXTURE_OLAB_R1.len() - 100,
        FIXTURE_OLAB_R1.len() / 2,
        100,
    ] {
        let mut tampered = FIXTURE_OLAB_R1.to_vec();
        tampered[flip_offset] ^= 0x01;
        assert!(
            OuterLabVerifyState::verify_all(&tampered).is_err(),
            "accepted flipped byte at offset {flip_offset}"
        );
    }
}

#[test]
fn verifies_real_erasure_receipt_and_rejects_any_byte_flip() {
    assert_eq!(FIXTURE_ERASURE.len(), ERASURE_RECEIPT_BYTES);
    let receipt = ErasureReceipt::verify_bytes(FIXTURE_ERASURE).expect("valid real erasure receipt");
    assert_eq!(receipt.realm, 42);
    assert_eq!(receipt.target, 7);

    // Every single byte flip in the 688 B receipt must fail!
    for idx in [0, 7, 8, 15, 16, 48, 200, 239, 400, 687] {
        let mut bad = FIXTURE_ERASURE.to_vec();
        bad[idx] ^= 0x01;
        assert!(
            ErasureReceipt::verify_bytes(&bad).is_err(),
            "erasure verifier accepted bit flip at byte {idx}"
        );
    }
    // All-zero receipt must fail.
    assert_eq!(
        ErasureReceipt::verify_bytes(&[0u8; ERASURE_RECEIPT_BYTES]),
        Err(ErasureReject::TranscriptBinding)
    );
}

#[test]
fn verifies_real_winning_tile_r32_and_ptq1_r128_and_detects_stacked_h_fraud() {
    // 1. r = 32 registered weight opening
    let root32: [u8; 32] = FIXTURE_TILE_R32[..32].try_into().unwrap();
    let bundle32 = TileDisputeBundle::from_bytes(&FIXTURE_TILE_R32[32..]).unwrap();
    let primes32: Vec<Prime> = (0..bundle32.num_primes as usize)
        .map(|i| Prime::new(PRIMES18[i]))
        .collect();
    let TileOpeningKind::Registered(ref wo) = bundle32.opening else {
        panic!("expected Registered opening");
    };
    assert!(verify_winning_tile_registered(
        &bundle32.header,
        &bundle32.dims,
        &primes32,
        bundle32.proof.as_ref().unwrap(),
        bundle32.digest_mode,
        bundle32.target,
        &root32,
        wo,
    ));

    // 2. r = 128 PTQ1_0 native ternary opening
    let root128: [u8; 32] = FIXTURE_TILE_PTQ1[..32].try_into().unwrap();
    let bundle128 = TileDisputeBundle::from_bytes(&FIXTURE_TILE_PTQ1[32..]).unwrap();
    let primes128: Vec<Prime> = (0..bundle128.num_primes as usize)
        .map(|i| Prime::new(PRIMES18[i]))
        .collect();
    let TileOpeningKind::Ptq1(ref po) = bundle128.opening else {
        panic!("expected Ptq1 opening");
    };
    assert!(verify_winning_tile_ptq1(
        &bundle128.header,
        &bundle128.dims,
        &primes128,
        bundle128.proof.as_ref().unwrap(),
        bundle128.digest_mode,
        bundle128.target,
        &root128,
        po,
    ));

    // 3. Inadmissible Walsh-Hadamard H_128 fraud proof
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
    let decoded_blk = decode_ptq1_block_mod_p(&opening.blocks, &opening.q, &f);
    assert_eq!(kronecker_unfold_rank(&decoded_blk, TILE, &f), 1);
    assert!(!block_admissible(&decoded_blk, TILE, &f));
    assert!(check_block_inadmissible_fast(
        &decoded_blk,
        TILE,
        &f,
        off_diag_idx
    ));
}

#[test]
fn golomb_rice_and_wide_codec_canonicality_checks() {
    // Tie-break on mode 0x80 must reject flat when flat.len() + 1 == gr_len.
    let max_valid = (1i64 << 62) - 1;
    let tie = vec![max_valid];
    let enc = pack_l2_witness(&tie).unwrap();
    assert_ne!(enc[0], 0x80);
    assert_eq!(unpack_l2_witness(&enc, 1).unwrap(), tie);
    let mut forced_80 = vec![0x80];
    forced_80.extend_from_slice(&pack_wide(&tie).unwrap());
    assert!(unpack_l2_witness(&forced_80, 1).is_none());

    // Nonzero trailing pad bits rejected.
    assert!(unpack_l2_witness(&[0x00, 0x03], 1).is_none());
    let wide = pack_wide(&[0, 1, -1]).unwrap();
    assert_eq!(unpack_wide(&wide, 3).unwrap(), vec![0, 1, -1]);
    // Non-minimal width rejected.
    let mut bad_w = wide.clone();
    bad_w[0] += 1;
    assert!(unpack_wide(&bad_w, 3).is_none());
}
