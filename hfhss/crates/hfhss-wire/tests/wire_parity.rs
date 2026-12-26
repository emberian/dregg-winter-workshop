// SPDX-License-Identifier: AGPL-3.0-or-later
use hfhss_wire::col_dispute::{
    col_dispute_cache_size_ext, dot_ptq1_column_mod_q5, ptq1_0_encode, ptq1_0_trit,
    valid_col_dispute_dims,
};
use hfhss_wire::ed448_strict::{
    ed448_is_valid_pk, ed448_pubkey_from_seed, ed448_sign, verify_ed448_strict, x448_mul,
    x448_public_key, Ed448SigningKey, IdError,
};
use hfhss_wire::erasure::{
    erasure_receipt_bytes, erasure_receipt_core_bytes, erasure_sign, erasure_transcript_tag,
    ErasureReceipt, ErasureReject, ErasureScope,
};
use hfhss_wire::fp61::{ext5_from_raw_u64s, Ext5, Prime, H5, P61, Q5};
use hfhss_wire::pouw::{
    block_admissible_detailed, decode_ptq1_block_mod_p, TileDisputeBundle, TileOpeningKind,
};
use hfhss_wire::zc::{
    add_q, exact_int_gemm_seq, ZcHintNttCore, ZcLayerParams, ZcParams, ZcReject, ZcSessionCore,
};

fn unhex<const N: usize>(h: &str) -> [u8; N] {
    assert_eq!(h.len(), 2 * N);
    core::array::from_fn(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap())
}

/// RFC 8032 section 7.4 Ed448 vectors (empty context): (secret, public, message, signature).
const RFC8032_ED448: [(&str, &str, &[u8], &str); 2] = [
    (
        "6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b",
        "5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180",
        b"",
        "533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4dbb61149f05a7363268c71d95808ff2e652600",
    ),
    (
        "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e",
        "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480",
        b"\x03",
        "26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f4352541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cbcee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0ff3348ab21aa4adafd1d234441cf807c03a00",
    ),
];

#[test]
fn ed448_strict_matches_rfc8032_and_rejects_malleability() {
    for (sk_hex, pk_hex, msg, sig_hex) in RFC8032_ED448 {
        let seed: [u8; 57] = unhex(sk_hex);
        let pk: [u8; 57] = unhex(pk_hex);
        let sig: [u8; 114] = unhex(sig_hex);
        assert_eq!(ed448_pubkey_from_seed(&seed), pk);
        assert!(ed448_is_valid_pk(&pk));
        assert_eq!(ed448_sign(&seed, msg), sig, "RFC 8032 deterministic signature mismatch");
        assert_eq!(verify_ed448_strict(&pk, msg, &sig), Ok(()));

        let mut bad = sig;
        bad[3] ^= 1;
        assert!(verify_ed448_strict(&pk, msg, &bad).is_err());
        assert!(verify_ed448_strict(&pk, b"other message", &sig).is_err());

        // S + L (non-canonical scalar) must be rejected even though it satisfies the group equation.
        const L: [u8; 57] = {
            let mut l = [0u8; 57];
            let le = [
                0xf3u8, 0x44, 0x58, 0xab, 0x92, 0xc2, 0x78, 0x23, 0x55, 0x8f, 0xc5, 0x8d, 0x72, 0xc2,
                0x6c, 0x21, 0x90, 0x36, 0xd6, 0xae, 0x49, 0xdb, 0x4e, 0xc4, 0xe9, 0x23, 0xca, 0x7c,
            ];
            let mut i = 0;
            while i < 28 {
                l[i] = le[i];
                i += 1;
            }
            while i < 55 {
                l[i] = 0xff;
                i += 1;
            }
            l[55] = 0x3f;
            l
        };
        let mut s_plus_l = sig;
        let mut carry = 0u16;
        for i in 0..57 {
            let v = s_plus_l[57 + i] as u16 + L[i] as u16 + carry;
            s_plus_l[57 + i] = v as u8;
            carry = v >> 8;
        }
        assert_eq!(
            verify_ed448_strict(&pk, msg, &s_plus_l),
            Err(IdError::NonCanonicalScalar)
        );
    }
    // Identity (y = 1) is small-order and the all-ones y is non-canonical.
    let mut identity = [0u8; 57];
    identity[0] = 1;
    assert!(!ed448_is_valid_pk(&identity));
    assert!(!ed448_is_valid_pk(&[0xff; 57]));
    let sig = ed448_sign(&[7u8; 57], b"m");
    assert!(verify_ed448_strict(&identity, b"m", &sig).is_err());
}

#[test]
fn x448_diffie_hellman_agrees_and_rejects_low_order() {
    let (a, b) = ([0x11u8; 56], [0x22u8; 56]);
    let (pa, pb) = (x448_public_key(&a), x448_public_key(&b));
    let sh_ab = x448_mul(&a, &pb).expect("non-zero shared");
    let sh_ba = x448_mul(&b, &pa).expect("non-zero shared");
    assert_eq!(sh_ab, sh_ba);
    assert_ne!(pa, pb);
    assert!(x448_mul(&a, &[0u8; 56]).is_none());
}

fn ext5(seed: u64) -> Ext5 {
    let mut s = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let limbs = core::array::from_fn(|_| {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s % P61
    });
    ext5_from_raw_u64s(limbs).unwrap()
}

/// Honest `n`-custodian receipt: additive shares of zero in pi columns 0, 1, 3, a non-zero
/// opened fingerprint in column 2, distinct chained commits, Ed448 custodian signatures.
fn honest_receipt(n: usize, scope: &ErasureScope) -> (ErasureReceipt, Vec<[u8; 57]>) {
    let mut pi: Vec<[Ext5; 4]> = (0..n)
        .map(|i| core::array::from_fn(|k| ext5((i * 4 + k + 1) as u64)))
        .collect();
    for k in [0usize, 1, 3] {
        let rest = pi[..n - 1].iter().fold(Ext5::ZERO, |acc, row| acc + row[k]);
        pi[n - 1][k] = Ext5::ZERO - rest;
    }
    signed_receipt(pi, scope)
}

fn signed_receipt(pi: Vec<[Ext5; 4]>, scope: &ErasureScope) -> (ErasureReceipt, Vec<[u8; 57]>) {
    let n = pi.len();
    let keys: Vec<Ed448SigningKey> = (0..n)
        .map(|i| Ed448SigningKey::from_seed([0x40 + i as u8; 57]))
        .collect();
    let pks: Vec<[u8; 57]> = keys.iter().map(|k| k.verifying_key().0).collect();
    let prev_commits: Vec<[u8; 32]> = (0..n).map(|i| [0x10 + i as u8; 32]).collect();
    let commits: Vec<[u8; 32]> = (0..n).map(|i| [0x80 + i as u8; 32]).collect();
    let (realm, target) = (scope.job_id, scope.job_id);
    let transcript_tags = (0..n)
        .map(|i| erasure_transcript_tag(i, realm, target, &prev_commits, &commits, &pi))
        .collect();
    let mut r = ErasureReceipt {
        realm,
        target,
        prev_commits,
        commits,
        pi,
        transcript_tags,
        custodian_pks: pks.clone(),
        signatures: vec![[0u8; 114]; n],
    };
    let digest = r.attestation_digest(scope);
    r.signatures = keys.iter().map(|k| erasure_sign(k, &digest)).collect();
    (r, pks)
}

#[test]
fn erasure_receipt_n_custodian_ed448_roundtrip_and_tamper_rejection() {
    let scope = ErasureScope { program: [0xAB; 32], job_id: 77 };
    // The Lean Wire.sampleReceipt uses the same two keys and the same deterministic signatures.
    let mut pi = vec![[Ext5::ZERO; 4]; 2];
    pi[0][2] = Ext5::ONE;
    let (sample, keys) = signed_receipt(pi, &scope);
    assert_eq!(
        sample.attestation_digest(&scope),
        unhex::<32>("b92a49d145f3644b84897f91ec0fb27a5845c3d423d470431a30b30caa1ed140")
    );
    ErasureReceipt::verify_bytes(&sample.to_bytes(), &scope, &keys, &sample.prev_commits).unwrap();

    for n in [2usize, 3, 5, 64] {
        let (r, pks) = honest_receipt(n, &scope);
        let bytes = r.to_bytes();
        assert_eq!(bytes.len(), erasure_receipt_bytes(n));
        assert_eq!(bytes[16] as usize, n);
        let parsed = ErasureReceipt::from_bytes(&bytes).unwrap();
        assert_eq!(parsed, r);
        let prev = r.prev_commits.clone();
        assert_eq!(ErasureReceipt::verify_bytes(&bytes, &scope, &pks, &prev).map(|_| ()), Ok(()));

        // Each custodian signature is load-bearing.
        for i in 0..n {
            let mut bad = r.clone();
            bad.signatures[i][5] ^= 1;
            assert_eq!(bad.verify(&scope, &pks, &prev), Err(ErasureReject::InvalidSignature));
        }
        // Scope binding.
        let other = ErasureScope { program: [0xAC; 32], ..scope };
        assert_eq!(r.verify(&other, &pks, &prev), Err(ErasureReject::InvalidSignature));
        let other_job = ErasureScope { job_id: 78, ..scope };
        assert_eq!(r.verify(&other_job, &pks, &prev), Err(ErasureReject::InvalidSignature));
        if n == 2 {
            // Valid signatures for a different job do not authorize settlement there.
            let mut scoped = r.clone();
            let digest = scoped.attestation_digest(&other_job);
            for (i, sig) in scoped.signatures.iter_mut().enumerate() {
                *sig = erasure_sign(&Ed448SigningKey::from_seed([0x40 + i as u8; 57]), &digest);
            }
            assert_eq!(scoped.verify(&other_job, &pks, &prev), Ok(()));
            assert_eq!(scoped.verify_settlement(&other_job, &pks, &prev), Err(ErasureReject::TranscriptBinding));
        }
        // Committee order, size and identity binding.
        let mut swapped = pks.clone();
        swapped.swap(0, n - 1);
        assert_eq!(r.verify(&scope, &swapped, &prev), Err(ErasureReject::CustodianMismatch));
        assert_eq!(r.verify(&scope, &pks[..n - 1], &prev), Err(ErasureReject::CustodianMismatch));
        // Every share sums to zero: perturbing one custodian row breaks the transcript tags.
        let mut bad = r.clone();
        bad.pi[n - 1][0] = bad.pi[n - 1][0] + ext5(999);
        assert_eq!(bad.verify(&scope, &pks, &prev), Err(ErasureReject::TranscriptBinding));
        // Chain binding.
        let mut wrong_prev = prev.clone();
        wrong_prev[0][0] ^= 1;
        assert_eq!(r.verify(&scope, &pks, &wrong_prev), Err(ErasureReject::PrevCommitMismatch));
        // Length / header strictness.
        assert_eq!(ErasureReceipt::from_bytes(&bytes[..bytes.len() - 1]), Err(ErasureReject::MalformedEncoding));
        let mut longer = bytes.clone();
        longer.push(0);
        assert_eq!(ErasureReceipt::from_bytes(&longer), Err(ErasureReject::MalformedEncoding));
        let mut wrong_n = bytes.clone();
        wrong_n[16] = (n + 1) as u8;
        assert_eq!(ErasureReceipt::from_bytes(&wrong_n), Err(ErasureReject::MalformedEncoding));
    }
    // Exact lengths, reduced limbs. The count alone must disqualify each encoding.
    for n in [1usize, 65] {
        let mut bytes = vec![0u8; erasure_receipt_bytes(n)];
        bytes[16] = n as u8;
        assert_eq!(ErasureReceipt::from_bytes(&bytes), Err(ErasureReject::MalformedEncoding));
        assert_eq!(
            ErasureReceipt::from_core_bytes(&bytes[..erasure_receipt_core_bytes(n)]),
            Err(ErasureReject::MalformedEncoding)
        );
    }
    // N = 1 is not a committee.
    let (mut r, _) = honest_receipt(2, &scope);
    for v in [&mut r.prev_commits, &mut r.commits, &mut r.transcript_tags] {
        v.truncate(1);
    }
    r.pi.truncate(1);
    r.custodian_pks.truncate(1);
    r.signatures.truncate(1);
    assert_eq!(r.verify_algebraic_core_only(), Err(ErasureReject::MalformedEncoding));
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
