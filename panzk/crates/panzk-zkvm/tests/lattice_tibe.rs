// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unit and protocol regression tests for `panzk_zkvm::solana_squared::lattice_tibe` (`pqtr-c1`).

use panzk_zkvm::solana_squared::lattice_tibe::*;

/// Bit-for-bit regression against `pqtr-core/src/body.rs::seal_transcript_is_fixed`.
#[test]
fn key_committing_body_matches_pqtr_core_vector() {
    let mut transcript = dsig_field::keccak::Shake256::new();
    let mut msg = vec![0u8; 65_600];
    dsig_field::keccak::shake256_parts(&[b"seal-transcript/msg"], &mut msg);
    let lengths = (0..=300).chain([511, 512, 513, 1023, 1024, 4103, 65_539, 65_600]);
    for (i, len) in lengths.enumerate() {
        let mut key = [0u8; 32];
        dsig_field::keccak::shake256_parts(
            &[b"seal-transcript/key", &(i as u64).to_le_bytes()],
            &mut key,
        );
        let body = body_seal(&key, &(len as u32).to_le_bytes(), &msg[..len]).unwrap();
        transcript.update(&body);
    }
    let mut digest = [0u8; 32];
    transcript.finalize_into(&mut digest);
    let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        hex,
        "7aef17b34ac94dd93dc6574e4e8ccd0fb92a48d8477ff99cfc240b24b0a94650"
    );
}

#[test]
fn pure_core_math_matches_std_f64() {
    for x in [0.75_f64, 1.0, 2.5, 11.2, 4096.0, 142_401_000_000.0, 1e18] {
        let rel_sqrt = (gauss::sqrt_f64(x) - x.sqrt()).abs() / x.sqrt();
        assert!(rel_sqrt < 1e-14, "sqrt({x}): rel={rel_sqrt}");
        let rel_ln = (gauss::ln_f64(x) - x.ln()).abs() / x.ln().abs().max(1.0);
        assert!(rel_ln < 1e-13, "ln({x}): rel={rel_ln}");
    }
    assert_eq!(gauss::ceil_nonneg_usize(14.2), 15);
    assert_eq!(gauss::ceil_nonneg_usize(15.0), 15);
}

#[test]
fn dem_roundtrip_and_tamper_rejection() {
    let key = [0x42u8; 32];
    let wrong_key = [0x43u8; 32];
    let ct = dem_seal(&key, b"ctx-1", b"hello erasure-free world");
    assert_eq!(ct.len(), b"hello erasure-free world".len() + DEM_OVERHEAD);
    assert_eq!(
        dem_open(&key, b"ctx-1", &ct).unwrap(),
        b"hello erasure-free world"
    );
    assert_eq!(dem_open(&wrong_key, b"ctx-1", &ct), Err(DemError::KeyCommitment));
    assert_eq!(dem_open(&key, b"ctx-2", &ct), Err(DemError::Tag));
    let mut bent = ct.clone();
    bent[40] ^= 1;
    assert_eq!(dem_open(&key, b"ctx-1", &bent), Err(DemError::Tag));
}

#[test]
fn lock_before_omega_refuses_second_syndrome_and_forked_pool() {
    let mut guard = LockGuard::default();
    let id1 = TibeBatchId {
        instance: [1; 32],
        epoch: 0,
        seq: 7,
        batch_id: [0xaa; 32],
    };
    let id2 = TibeBatchId {
        batch_id: [0xbb; 32],
        ..id1
    };
    // Cannot emit omega before Lock.
    assert_eq!(guard.check_omega_allowed(7, &id1), Err(LockGuardError::NotLocked));
    // Lock succeeds and is idempotent.
    guard.record_lock(1024, 7, &id1).unwrap();
    guard.record_lock(1024, 7, &id1).unwrap();
    guard.check_omega_allowed(7, &id1).unwrap();
    // Second batch_id on same (epoch, seq) or same pool is refused (stops 2-syndrome p3 solve).
    assert_eq!(guard.record_lock(1024, 7, &id2), Err(LockGuardError::ConflictingSlot));
    assert_eq!(guard.record_lock(1024, 8, &id2), Err(LockGuardError::ConflictingSlot));
    let next_seq = TibeBatchId { seq: 8, ..id2 };
    assert_eq!(guard.record_lock(1024, 7, &next_seq), Err(LockGuardError::ConflictingPool));
    // Single echo per pool and single zeta consumption.
    guard.record_echo(7, [0x11; 32]).unwrap();
    guard.record_echo(7, [0x11; 32]).unwrap();
    assert_eq!(guard.record_echo(7, [0x22; 32]), Err(LockGuardError::ConflictingEcho));
    assert_eq!(guard.consume_for_zeta(7, [0x22; 32]), Err(LockGuardError::ConflictingEcho));
    guard.consume_for_zeta(7, [0x11; 32]).unwrap();
    assert_eq!(guard.consume_for_zeta(7, [0x11; 32]), Err(LockGuardError::PoolConsumed));
    assert_eq!(guard.check_omega_allowed(7, &id1), Err(LockGuardError::PoolConsumed));
}

#[test]
fn full_p_r4096_n4_dkg_prep_extract_void_and_subset_independence() {
    // Real 222-bit security profile `P_R4096_N4` (d = 4096, q = 2^61 - 139263, n = 4, f = 1)!
    let params = C1Params::P_R4096_N4;
    assert_eq!(params.mpk_bytes(), 31_296);
    assert_eq!(params.ct_kem_bytes(), 74_400);
    let setup = TibeSetup::try_new(params, 4, 1).unwrap();
    let ring = RingCtx::new(params);
    let shamir = ShamirCtx::new(params.q, setup.n);
    let sampler = PoolSampler::new(&params);

    let (rho_a, rho_t) = public_epoch_seeds(&[0x55; 32], 0, &[0x66; 32]);
    let dkg_dealers: Vec<(usize, Hash32)> = (0..4).map(|i| (i, [0x10 + i as u8; 32])).collect();
    let dkg = run_epoch_dkg(&setup, &ring, &shamir, &sampler, rho_a, rho_t, &dkg_dealers).unwrap();
    let mpk_wire = dkg.mpk.to_bytes();
    assert_eq!(mpk_wire.len(), 1 + 31_296);
    let mpk_decoded = MasterPubKey::from_bytes(&mpk_wire).unwrap();
    assert_eq!(mpk_decoded, dkg.mpk);
    let mpk = Mpk::new(&ring, dkg.mpk.clone());

    // Pairwise roots for erasure-free Prep dealing (3 online dealers, seat 3 offline/Byzantine!).
    let pw = |j: usize, i: usize| {
        Hasher::new(b"test/pw")
            .u64(j as u64)
            .u64(i as u64)
            .finish()
    };
    let pool = 300u64; // > 256!
    let pkgs: Vec<DealerPoolPackage> = (0..3)
        .map(|j| {
            let roots: Vec<Hash32> = (0..4).map(|i| pw(j, i)).collect();
            dealer_deal_pool(&setup, &ring, &shamir, &sampler, pool, j, &[0x20 + j as u8; 32], &roots)
        })
        .collect();
    let pool_shares: Vec<PoolShare> = (0..4)
        .map(|seat| {
            let refs: Vec<(&DealerPoolPackage, Hash32)> =
                pkgs.iter().map(|p| (p, pw(p.dealer, seat))).collect();
            receive_pool_share(&setup, &ring, pool, seat, &refs).unwrap()
        })
        .collect();

    // Client seals offline via `TibeSealJob` (`SSQTIBE1`, zero `GetSlotColumns` round-trip!).
    let batch = TibeBatchId {
        instance: [0x55; 32],
        epoch: 0,
        seq: 300,
        batch_id: [0x77; 32],
    };
    let id = batch.to_identity_bytes();
    let payer = [0x99; 32];
    let aad = order_aad(10, &payer);
    let pt = b"real P_R4096_N4 order at batch 300";
    let job = TibeSealJob {
        mpk_bytes: mpk_wire,
        expected_mpk_digest: mpk.digest,
        id_bytes: id.to_vec(),
        aad: aad.to_vec(),
        seed: [0xab; 32],
        plaintext: pt.to_vec(),
    };
    let job_bytes = job.to_bytes();
    let ct_bytes = TibeSealJob::from_bytes(&job_bytes).unwrap().execute().unwrap();
    assert_eq!(ct_bytes.len(), params.ciphertext_overhead() + pt.len());

    // Seat 3 injects a Byzantine off-polynomial omega AND off-polynomial zeta!
    let mut omegas: Vec<PreShare> = (0..4)
        .map(|i| PreShare::compute(&ring, &mpk, &id, i, pool, &pool_shares[i]))
        .collect();
    omegas[3].omega.0[0] = ring.m.add(omegas[3].omega.0[0], 12345);
    let cert_w = certify_omega(&setup, &shamir, pool, &id, &omegas, &[0x33; 32]).unwrap();
    assert_eq!(cert_w.agree_seats, vec![0, 1, 2]);
    assert_eq!(cert_w.off_seats, vec![3]);

    // Also test 1 seat completely offline (only seats 0, 1, 2 respond): exact same `w`!
    let cert_w_offline = certify_omega(&setup, &shamir, pool, &id, &omegas[..3], &[0x33; 32]).unwrap();
    assert_eq!(cert_w_offline.w, cert_w.w);

    let mut zetas: Vec<RelShare> = (0..4)
        .map(|i| RelShare::compute(&ring, &mpk, pool, cert_w.w_digest, &cert_w.w, &dkg.seat_shares[i], &pool_shares[i]))
        .collect();
    zetas[3].z1.0[1] = ring.m.add(zetas[3].z1.0[1], 777);
    let comb = combine_zeta(&setup, &ring, &shamir, &mpk, pool, &id, &cert_w.w, &zetas, &[0x44; 32]).unwrap();
    assert_eq!(comb.agree_seats, vec![0, 1, 2]);
    assert_eq!(comb.off_seats, vec![3]);

    // Deterministic opening & void-reserve accounting: order 10 honest, order 11 corrupted (void).
    let mut bad_ct = ct_bytes.clone();
    bad_ct[500] ^= 0x80;
    let aad_bad = order_aad(11, &payer);
    let orders: Vec<(u32, &[u8], &[u8])> = vec![
        (10, ct_bytes.as_slice(), &aad),
        (11, bad_ct.as_slice(), &aad_bad),
    ];
    let part = build_key_part(&ring, &mpk, &setup.key_bounds(), &id, &comb.key, &orders).unwrap();
    assert!(matches!(part.entries[0], TibeEntry::Opened { ticket: 10, seed } if seed == [0xab; 32]));
    assert!(matches!(part.entries[1], TibeEntry::Void { ticket: 11 }));
    assert!(part.posted_key.is_some());

    let decoded_part = TibeKeyPart::decode(&part.encode()).unwrap();
    assert_eq!(decoded_part, part);
    let opened = check_key_part(
        &ring,
        &mpk,
        &setup.key_bounds(),
        &id,
        setup.posted_key_budget_bytes(),
        &orders,
        &decoded_part,
    )
    .unwrap();
    assert_eq!(opened[0], (10, Some(pt.to_vec())));
    assert_eq!(opened[1], (11, None));

    // Framing an honest order as void is refused (`FalseVoid`, Lean `honest_never_voided`).
    let mut framed = part.clone();
    framed.entries[0] = TibeEntry::Void { ticket: 10 };
    assert_eq!(
        check_key_part(&ring, &mpk, &setup.key_bounds(), &id, setup.posted_key_budget_bytes(), &orders, &framed),
        Err(TibeInvalid::FalseVoid(10))
    );

    // Void-reserve conservation: honest order 10 pays 0, spoiler 11 pays full cost.
    let settled = settle_void_reserves(&part.entries, 50_000, 35_000);
    assert_eq!(settled[&10], VoidSettled { charged: 0, refunded: 50_000 });
    assert_eq!(settled[&11], VoidSettled { charged: 35_000, refunded: 15_000 });
}

#[test]
fn stake_weighted_seating_and_subset_independent_keys_open_identically() {
    // Stake-weighted PUBLIC `[30, 25, 20, 15, 10]` with 14 seats `[4, 4, 3, 2, 1]`, threshold 10 (f = 4).
    let params = C1Params::TOY_D256;
    let setup = TibeSetup::from_seating(params, 14, 10).unwrap();
    assert_eq!((setup.n, setup.threshold, setup.f, setup.degree), (14, 10, 4, 4));
    let ring = RingCtx::new(params);
    let shamir = ShamirCtx::new(params.q, setup.n);
    let sampler = PoolSampler::new(&params);
    let (rho_a, rho_t) = public_epoch_seeds(&[0x12; 32], 1, &[0x34; 32]);
    let seat_weights = [4usize, 4, 3, 2, 1];
    let dealers: Vec<(usize, usize, Hash32)> = seat_weights
        .iter()
        .enumerate()
        .map(|(m, &w)| (m, w, [m as u8 + 1; 32]))
        .collect();
    let dkg = run_epoch_dkg_weighted(&setup, &ring, &shamir, &sampler, rho_a, rho_t, &dealers).unwrap();
    let mpk = Mpk::new(&ring, dkg.mpk.clone());

    // Member 4 offline during Prep: 4 online members hold 13/14 seats (>= f+1 = 5)!
    let pw = |j: usize, i: usize| Hasher::new(b"pw2").u64(j as u64).u64(i as u64).finish();
    let pkgs: Vec<DealerPoolPackage> = (0..4)
        .map(|j| {
            let roots: Vec<Hash32> = (0..14).map(|i| pw(j, i)).collect();
            dealer_deal_pool(&setup, &ring, &shamir, &sampler, 1024, j, &[j as u8 + 9; 32], &roots)
        })
        .collect();
    let pool_shares: Vec<PoolShare> = (0..14)
        .map(|s| {
            let refs: Vec<(&DealerPoolPackage, Hash32, usize)> =
                pkgs.iter().map(|p| (p, pw(p.dealer, s), seat_weights[p.dealer])).collect();
            receive_pool_share_weighted(&setup, &ring, 1024, s, &refs).unwrap()
        })
        .collect();

    let id = TibeBatchId {
        instance: [0x12; 32],
        epoch: 1,
        seq: 1024,
        batch_id: [0x88; 32],
    }
    .to_identity_bytes();
    let ct = encrypt_with_seed(&ring, &mpk, &id, b"batch-1024-payload", b"aad", [0x5a; 32]);

    let omegas: Vec<PreShare> = (0..14)
        .map(|s| PreShare::compute(&ring, &mpk, &id, s, 1024, &pool_shares[s]))
        .collect();
    // Two different 10-seat quorums (seats 0..10 vs seats 4..14) derive the exact same `w` and key!
    let w_a = certify_omega(&setup, &shamir, 1024, &id, &omegas[0..10], &[1; 32]).unwrap();
    let w_b = certify_omega(&setup, &shamir, 1024, &id, &omegas[4..14], &[2; 32]).unwrap();
    assert_eq!(w_a.w, w_b.w);

    let zetas: Vec<RelShare> = (0..14)
        .map(|s| RelShare::compute(&ring, &mpk, 1024, w_a.w_digest, &w_a.w, &dkg.seat_shares[s], &pool_shares[s]))
        .collect();
    let k_a = combine_zeta(&setup, &ring, &shamir, &mpk, 1024, &id, &w_a.w, &zetas[0..10], &[3; 32]).unwrap();
    let k_b = combine_zeta(&setup, &ring, &shamir, &mpk, 1024, &id, &w_b.w, &zetas[4..14], &[4; 32]).unwrap();
    assert_eq!(k_a.key, k_b.key);
    assert_eq!(
        decrypt(&ring, &mpk, &setup.key_bounds(), &id, &k_a.key, &ct, b"aad").unwrap(),
        b"batch-1024-payload"
    );
    assert_eq!(
        decrypt(&ring, &mpk, &setup.key_bounds(), &id, &k_b.key, &ct, b"aad").unwrap(),
        b"batch-1024-payload"
    );
}
