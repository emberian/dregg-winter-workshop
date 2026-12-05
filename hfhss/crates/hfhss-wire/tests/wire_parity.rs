// SPDX-License-Identifier: Apache-2.0 OR MIT
use ed25519_dalek::{Signer, SigningKey, VerifyingKey};
use hfhss_wire::col_dispute::{
    col_dispute_cache_size_ext, dot_ptq1_column_mod_q5, ptq1_0_encode, ptq1_0_trit,
    valid_col_dispute_dims,
};
use hfhss_wire::ed25519_strict::{
    ed25519_is_on_curve, ed25519_keypair_from_seed, ed25519_pk_to_montgomery, ed25519_sign,
    verify_ed25519_strict, x25519_mul, x25519_public_key,
};
use hfhss_wire::fp61::{Prime, H5, Q5};
use hfhss_wire::pouw::{
    block_admissible_detailed, decode_ptq1_block_mod_p, TileDisputeBundle, TileOpeningKind,
};
use hfhss_wire::zc::{
    add_q, exact_int_gemm_seq, ZcHintNttCore, ZcLayerParams, ZcParams, ZcReject, ZcSessionCore,
};

#[test]
fn ed25519_sign_and_strict_verify_match_dalek() {
    for seed_byte in [1u8, 7, 42, 0xA5] {
        let seed = [seed_byte; 32];
        let sk = SigningKey::from_bytes(&seed);
        let expected_pk = sk.verifying_key().to_bytes();
        let (pk, _) = ed25519_keypair_from_seed(&seed);
        assert_eq!(pk, expected_pk);
        assert!(ed25519_is_on_curve(&pk));

        let msg = b"hfhss-wire ed25519 strict parity test";
        let sig_wire = ed25519_sign(&seed, msg);
        let sig_dalek = sk.sign(msg).to_bytes();
        assert_eq!(sig_wire, sig_dalek, "RFC 8032 deterministic signature mismatch");

        let vk = VerifyingKey::from_bytes(&pk).unwrap();
        assert!(vk.verify_strict(msg, &ed25519_dalek::Signature::from_bytes(&sig_wire)).is_ok());
        assert!(verify_ed25519_strict(&pk, msg, &sig_wire).is_ok());

        let mut bad_sig = sig_wire;
        bad_sig[63] ^= 1;
        assert_eq!(verify_ed25519_strict(&pk, msg, &bad_sig), Err(true));
    }
    let mut id_pk = [0u8; 32];
    id_pk[0] = 1;
    let (_, _) = ed25519_keypair_from_seed(&[1u8; 32]);
    let sample_sig = ed25519_sign(&[1u8; 32], b"m");
    assert_eq!(verify_ed25519_strict(&id_pk, b"m", &sample_sig), Err(false));
}

#[test]
fn x25519_diffie_hellman_and_ed25519_conversion_agree() {
    let (_, sk_a) = ed25519_keypair_from_seed(&[0x11; 32]);
    let (pk_b_ed, sk_b) = ed25519_keypair_from_seed(&[0x22; 32]);
    let pk_a_x = x25519_public_key(&sk_a);
    let pk_b_x = ed25519_pk_to_montgomery(&pk_b_ed).expect("valid Edwards pk");
    assert_eq!(pk_b_x, x25519_public_key(&sk_b));
    let sh_ab = x25519_mul(&sk_a, &pk_b_x).expect("non-zero shared");
    let sh_ba = x25519_mul(&sk_b, &pk_a_x).expect("non-zero shared");
    assert_eq!(sh_ab, sh_ba);
    // Low-order all-zero input must be rejected.
    assert!(x25519_mul(&sk_a, &[0u8; 32]).is_none());
}

#[test]
fn ptq1_codec_and_bonsai27b_col_dispute_dims() {
    let mut trits = [0i8; 128];
    for (i, t) in trits.iter_mut().enumerate() {
        *t = ((i % 3) as i8) - 1;
    }
    let blk = ptq1_0_encode(&trits, 0x3c00);
    for (i, &want) in trits.iter().enumerate() {
        assert_eq!(ptq1_0_trit(&blk, i), want);
    }
    for k in [5120usize, 6144, 10240, 17408] {
        assert!(valid_col_dispute_dims(k, 248_320));
        assert_eq!(col_dispute_cache_size_ext(k), 45 + (k / 128) * 29);
    }
    // Check dot_ptq1_column_mod_q5 at K = 17,408 (136 groups) with extreme i40 entries (no i64 overflow!).
    let groups = 17408 / 128;
    let mut col = Vec::with_capacity(groups * 29);
    let mut row_i40 = Vec::with_capacity(17408 * 5);
    let mut expected = 0i128;
    for g in 0..groups {
        let scale = 127i8;
        col.extend_from_slice(&blk);
        col.push(scale as u8);
        for e in 0..128 {
            let v: i64 = if (g + e) % 2 == 0 { H5 as i64 } else { -(H5 as i64) };
            row_i40.extend_from_slice(&v.to_le_bytes()[..5]);
            expected += (v as i128) * (trits[e] as i128) * (scale as i128);
        }
    }
    assert_eq!(
        dot_ptq1_column_mod_q5(&row_i40, &col),
        expected.rem_euclid(Q5 as i128) as u64
    );
}

#[test]
fn zc_core_roundtrip_and_eprint_2026_3039_tamper_rejection() {
    let params = ZcParams::insecure_test(16, 32);
    let seed = [0x42u8; 32];
    let (k, n_cols, rows) = (32usize, 40usize, 2usize);
    let mut s = 0x1234_5678_9abc_def0u64;
    let mut next = || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        s
    };
    let w: Vec<i8> = (0..k * n_cols)
        .map(|_| ((next() >> 33) % 11) as i8 - 5)
        .collect();
    let hint = ZcHintNttCore::setup(&params, &seed, 1, &w, k, n_cols).expect("setup");
    let lp = ZcLayerParams::derive_from_weight(
        params,
        seed,
        1,
        k,
        n_cols,
        &w,
        hint.w_digest,
        hint.digest,
        rows,
    )
    .expect("layer params");
    let mut sess = ZcSessionCore::new_from_key(&params, &seed, rows, [0x77u8; 32]);
    let upload: Vec<u64> = (0..rows).flat_map(|m| sess.upload_row(m)).collect();
    let a_prime: Vec<u64> = (0..rows).flat_map(|m| hint.public_mask_row(m)).collect();
    let x: Vec<i8> = (0..rows * k).map(|i| (i % 5) as i8 - 2).collect();
    let pad = sess.precompute_pad(&lp).expect("pad");
    let (query, pending) = sess.encrypt_with_pad(&lp, pad, &x).expect("encrypt");
    let resp = hint.respond(&w, &query, &upload).expect("respond");

    // Tampered b* single NTT slot must reject BEFORE touching sk_hat!
    let mut bad = resp.clone();
    bad.b_star[7] = add_q(bad.b_star[7], 1);
    assert_eq!(
        sess.verify_and_decrypt(&pending, &lp, &w, &hint, &a_prime, &bad)
            .unwrap_err(),
        ZcReject::Mask
    );
    assert_eq!(sess.sk_decryptions(), 0);

    // Tampered y5 must reject BEFORE touching sk_hat!
    let mut bad_y = resp.clone();
    bad_y.y5[0] += 1;
    assert_eq!(
        sess.verify_and_decrypt(&pending, &lp, &w, &hint, &a_prime, &bad_y)
            .unwrap_err(),
        ZcReject::Product
    );
    assert_eq!(sess.sk_decryptions(), 0);

    // Honest response decrypts exact X * W.
    let got = sess
        .verify_and_decrypt(&pending, &lp, &w, &hint, &a_prime, &resp)
        .expect("honest decrypt");
    let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
    let want: Vec<i64> = exact_int_gemm_seq(&xi, &w, rows, k, n_cols)
        .into_iter()
        .map(|v| v as i64)
        .collect();
    assert_eq!(got, want);
    assert_eq!(sess.sk_decryptions(), 1);

    // Keep TileDisputeBundle and block_admissible_detailed live in tests.
    let f = Prime::new(251);
    let zeros = vec![0u8; 128 * 28];
    let qz = vec![0i8; 128];
    let blk = decode_ptq1_block_mod_p(&zeros, &qz, &f);
    assert_ne!(block_admissible_detailed(&blk, 128, &f).status, 0);
    assert!(TileDisputeBundle::from_bytes(b"NOPE").is_none());
    let _ = TileOpeningKind::Ptq1;
}
