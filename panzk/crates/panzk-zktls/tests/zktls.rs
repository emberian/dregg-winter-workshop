//! Word-spine `ChaCha20-Poly1305` record proofs: round trips, wire codec, falsifiers, and the
//! pinned Lean-emitted gadgets. Proxy provenance and HTTP framing are tested beside their code.

use dsig_field::rng::XofRng;
use panzk_zktls::aead::{chacha20_poly1305_encrypt, chacha20_xor};
use panzk_zktls::{
    BinZkProfile, OracleQuote, WordChaChaPolyReceipt, prove_tls_record_word_spine,
    prove_tls_record_word_spine_revealing, tls13_record_aad, verify_tls_record_word_spine,
    verify_tls_record_word_spine_revealing, word_chacha_poly_stats,
};

fn sample_quote() -> OracleQuote {
    let mut mint = [0u8; 32];
    for (i, slot) in mint.iter_mut().enumerate() {
        *slot = (0xA0u8).wrapping_add((i as u8).wrapping_mul(7));
    }
    // $185.420000 (`185_420_000` at `PRICE_SCALE = 1_000_000`)
    OracleQuote::new(mint, 185_420_000, 1_764_662_400).unwrap()
}

#[test]
fn word_spine_chacha20_poly1305_tls13_176b_roundtrip_and_falsifiers() {
    // Construct a real 176-byte TLS 1.3 ApplicationData HTTP 200 OK JSON oracle record:
    let quote = sample_quote();
    let json = quote.canonical_json().unwrap();
    let mut pt = Vec::with_capacity(176);
    pt.extend_from_slice(b"HTTP/1.1 200 OK\r\nSet-Cookie: sid=sk_live_word_99\r\n\r\n");
    pt.extend_from_slice(&json);
    assert!(pt.len() + 1 <= 176);
    pt.resize(175, b' ');
    pt.push(0x17);
    assert_eq!(pt.len(), 176);

    let key = [0x44u8; 32];
    let nonce = *b"tls13_word01";
    let aad = tls13_record_aad(pt.len()).unwrap();
    let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);

    let (word_count, word_entries, n_poly, bit_vars) = word_chacha_poly_stats(&aad, &ct).unwrap();
    assert_eq!(n_poly, 13);
    assert!(word_count <= 1024, "176B word-spine fits in <= 1024 words (got {word_count})");
    assert_eq!(bit_vars, 18, "176B word-spine fits in a 2^18-bit table (got 2^{bit_vars})");
    eprintln!(
        "[word-spine 176B] word_count={word_count}, word_entries={word_entries}, poly_steps={n_poly}, table=2^{bit_vars}"
    );

    let mut rng = XofRng::from_seed([0xD1; 32]);
    let rec_e80 = prove_tls_record_word_spine(
        &key,
        &nonce,
        &aad,
        &ct,
        &tag,
        &pt,
        BinZkProfile::Everyday80,
        &mut rng,
    )
    .unwrap();
    assert_eq!(rec_e80.profile(), BinZkProfile::Everyday80);
    verify_tls_record_word_spine(
        &nonce,
        &aad,
        &ct,
        &tag,
        pt.len(),
        BinZkProfile::Everyday80,
        &rec_e80,
    )
    .unwrap();

    let rec_s128 = prove_tls_record_word_spine(
        &key,
        &nonce,
        &aad,
        &ct,
        &tag,
        &pt,
        BinZkProfile::Standard128,
        &mut rng,
    )
    .unwrap();
    assert_eq!(rec_s128.profile(), BinZkProfile::Standard128);
    verify_tls_record_word_spine(
        &nonce,
        &aad,
        &ct,
        &tag,
        pt.len(),
        BinZkProfile::Standard128,
        &rec_s128,
    )
    .unwrap();

    // Exact wire roundtrip for BOTH Everyday80 and Standard128 + truncation/trailing rejection:
    for (profile, rec) in [
        (BinZkProfile::Everyday80, &rec_e80),
        (BinZkProfile::Standard128, &rec_s128),
    ] {
        let raw = rec.to_bytes();
        let dec = WordChaChaPolyReceipt::from_bytes(&raw).unwrap();
        assert_eq!(&dec, rec);
        verify_tls_record_word_spine(&nonce, &aad, &ct, &tag, pt.len(), profile, &dec).unwrap();
        assert!(WordChaChaPolyReceipt::from_bytes(&raw[..raw.len() - 1]).is_err());
        let mut with_tail = raw.clone();
        with_tail.push(0);
        assert!(WordChaChaPolyReceipt::from_bytes(&with_tail).is_err());
    }

    // Falsifier 1: flipped ciphertext byte MUST reject!
    let mut bad_ct = ct.clone();
    bad_ct[42] ^= 0x01;
    assert!(
        verify_tls_record_word_spine(&nonce, &aad, &bad_ct, &tag, pt.len(), BinZkProfile::Everyday80, &rec_e80)
            .is_err()
    );
    assert!(
        verify_tls_record_word_spine(&nonce, &aad, &bad_ct, &tag, pt.len(), BinZkProfile::Standard128, &rec_s128)
            .is_err()
    );

    // Falsifier 2: flipped Poly1305 tag byte MUST reject!
    let mut bad_tag = tag;
    bad_tag[0] ^= 0x01;
    assert!(
        verify_tls_record_word_spine(&nonce, &aad, &ct, &bad_tag, pt.len(), BinZkProfile::Everyday80, &rec_e80)
            .is_err()
    );
    assert!(
        verify_tls_record_word_spine(&nonce, &aad, &ct, &bad_tag, pt.len(), BinZkProfile::Standard128, &rec_s128)
            .is_err()
    );

    // Falsifier 3: flipped AAD or nonce byte MUST reject!
    let mut bad_aad = aad;
    bad_aad[4] ^= 0x01;
    assert!(
        verify_tls_record_word_spine(&nonce, &bad_aad, &ct, &tag, pt.len(), BinZkProfile::Everyday80, &rec_e80)
            .is_err()
    );
    let mut bad_nonce = nonce;
    bad_nonce[11] ^= 0x01;
    assert!(
        verify_tls_record_word_spine(&bad_nonce, &aad, &ct, &tag, pt.len(), BinZkProfile::Everyday80, &rec_e80)
            .is_err()
    );

    // Falsifier 4: profile downgrade (`Everyday80` receipt passed to `Standard128` verifier) MUST reject!
    let down_err = verify_tls_record_word_spine(
        &nonce,
        &aad,
        &ct,
        &tag,
        pt.len(),
        BinZkProfile::Standard128,
        &rec_e80,
    )
    .unwrap_err();
    assert!(
        format!("{down_err:?}").contains("ProfileMismatch"),
        "expected ProfileMismatch on downgrade, got {down_err:?}"
    );
    let up_err = verify_tls_record_word_spine(
        &nonce,
        &aad,
        &ct,
        &tag,
        pt.len(),
        BinZkProfile::Everyday80,
        &rec_s128,
    )
    .unwrap_err();
    assert!(
        format!("{up_err:?}").contains("ProfileMismatch"),
        "expected ProfileMismatch on upgrade mismatch, got {up_err:?}"
    );

    // Falsifier 5: wrong secret key or wrong pt rejected at prove time:
    let mut wrong_key = key;
    wrong_key[0] ^= 0xFF;
    assert!(
        prove_tls_record_word_spine(&wrong_key, &nonce, &aad, &ct, &tag, &pt, BinZkProfile::Everyday80, &mut rng)
            .is_err()
    );

    // Edge case: ciphertext containing all-0xFF limbs (`blk[0] == u64::MAX`, exercising `b0 + 5` carry into `b1`/`b2`!):
    let edge_key = [0x9Bu8; 32];
    let edge_nonce = *b"edge_ovf_001";
    let edge_aad = [0xFFu8; 16];
    let edge_ks = chacha20_xor(&edge_key, 1, &edge_nonce, &[0u8; 32]);
    let edge_pt: Vec<u8> = edge_ks.iter().map(|&k| k ^ 0xFF).collect(); // makes ct == [0xFF; 32]!
    let (edge_ct, edge_tag) = chacha20_poly1305_encrypt(&edge_key, &edge_nonce, &edge_aad, &edge_pt);
    assert!(edge_ct.iter().all(|&b| b == 0xFF));
    let edge_rec = prove_tls_record_word_spine(
        &edge_key,
        &edge_nonce,
        &edge_aad,
        &edge_ct,
        &edge_tag,
        &edge_pt,
        BinZkProfile::Everyday80,
        &mut rng,
    )
    .unwrap();
    verify_tls_record_word_spine(
        &edge_nonce,
        &edge_aad,
        &edge_ct,
        &edge_tag,
        edge_pt.len(),
        BinZkProfile::Everyday80,
        &edge_rec,
    )
    .unwrap();
}

#[test]
fn pinned_chacha_poly_wprg_artifacts_match_lean_sha256_and_unaligned_edges() {
    let sums = include_str!("../artifacts/SHA256SUMS");
    let artifacts: [(&str, &[u8], &str); 5] = [
        ("chacha20_otk.wprog", panzk_zktls::CHACHA20_OTK_WPROG, panzk_zktls::CHACHA20_OTK_SHA256),
        ("chacha20_enc_block.wprog", panzk_zktls::CHACHA20_ENC_BLOCK_WPROG, panzk_zktls::CHACHA20_ENC_BLOCK_SHA256),
        ("poly1305_step0.wprog", panzk_zktls::POLY1305_STEP0_WPROG, panzk_zktls::POLY1305_STEP0_SHA256),
        ("poly1305_step.wprog", panzk_zktls::POLY1305_STEP_WPROG, panzk_zktls::POLY1305_STEP_SHA256),
        ("poly1305_finalize.wprog", panzk_zktls::POLY1305_FINALIZE_WPROG, panzk_zktls::POLY1305_FINALIZE_SHA256),
    ];
    for (name, bytes, pinned) in artifacts {
        let hex: String = dsig_realcrypto::sha256::sha256(bytes).iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex, pinned, "{name} pinned SHA-256 constant mismatch");
        let expected = sums
            .lines()
            .find_map(|line| {
                let mut parts = line.split_whitespace();
                let digest = parts.next()?;
                let fname = parts.next()?;
                (fname == name).then_some(digest)
            })
            .unwrap_or_else(|| panic!("{name} missing from artifacts/SHA256SUMS"));
        assert_eq!(hex, expected, "{name} differs from Lean-emitted SHA256SUMS");
    }

    // Exercise 0-byte empty record, unaligned 50B ciphertext, and multi-block 37B AAD + 19B CT:
    let mut rng = XofRng::from_seed([0xE7; 32]);
    let cases: [(&[u8], Vec<u8>); 3] = [
        (b"", Vec::new()),
        (b"aad16", (0u8..50).map(|i| i.wrapping_mul(17) ^ 0xA5).collect()),
        (b"multi-block-aad-spanning-37-bytes-ok!", (0u8..19).map(|i| i ^ 0x5C).collect()),
    ];
    let key = [0x63u8; 32];
    let nonce = *b"edge_cases01";
    for (aad, pt) in cases {
        let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, aad, &pt);
        let rec = prove_tls_record_word_spine(&key, &nonce, aad, &ct, &tag, &pt, BinZkProfile::Everyday80, &mut rng)
            .unwrap();
        verify_tls_record_word_spine(&nonce, aad, &ct, &tag, pt.len(), BinZkProfile::Everyday80, &rec).unwrap();
        if !aad.is_empty() {
            let mut bad_aad = aad.to_vec();
            bad_aad[aad.len() - 1] ^= 0x01;
            assert!(
                verify_tls_record_word_spine(&nonce, &bad_aad, &ct, &tag, pt.len(), BinZkProfile::Everyday80, &rec)
                    .is_err()
            );
        }
        if !ct.is_empty() {
            let mut bad_ct = ct.clone();
            bad_ct[ct.len() - 1] ^= 0x01;
            assert!(
                verify_tls_record_word_spine(&nonce, aad, &bad_ct, &tag, pt.len(), BinZkProfile::Everyday80, &rec)
                    .is_err()
            );
        }
    }
}

#[test]
fn a_revealed_slice_is_bound_to_its_offset_and_bytes() {
    let pt = b"HTTP/1.1 200 OK\r\nContent-Length: 20\r\n\r\n{\"price\":\"187.42\"}\x17".to_vec();
    let at = pt.windows(7).position(|w| w == b"\"price\"").unwrap();
    let slice = &pt[at..at + 16];
    let (key, nonce) = ([0x31u8; 32], *b"reveal_rec01");
    let aad = tls13_record_aad(pt.len()).unwrap();
    let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);
    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([0xC3; 32]);
    let rec = prove_tls_record_word_spine_revealing(&key, &nonce, &aad, &ct, &tag, &pt, at..at + 16, profile, &mut rng)
        .unwrap();
    let verify = |offset: usize, slice: &[u8]| {
        verify_tls_record_word_spine_revealing(&nonce, &aad, &ct, &tag, pt.len(), offset, slice, profile, &rec)
    };
    verify(at, slice).unwrap();
    // The same bytes at another offset, other bytes at this offset, a shorter slice.
    assert!(verify(at + 1, slice).is_err());
    let mut dearer = slice.to_vec();
    dearer[9] = b'9';
    assert!(verify(at, &dearer).is_err());
    assert!(verify(at, &slice[..15]).is_err());
    // A revealing receipt is not a plain one, and an empty or outside slice is no statement.
    assert!(verify_tls_record_word_spine(&nonce, &aad, &ct, &tag, pt.len(), profile, &rec).is_err());
    assert!(verify(at, &[]).is_err());
    assert!(verify(pt.len() - 3, slice).is_err());
    #[allow(clippy::reversed_empty_ranges)]
    let backwards = at + 4..at;
    assert!(
        prove_tls_record_word_spine_revealing(&key, &nonce, &aad, &ct, &tag, &pt, backwards, profile, &mut rng).is_err()
    );
}
