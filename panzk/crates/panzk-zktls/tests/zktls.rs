//! End-to-end positive, hiding, and adversarial falsifier tests for `panzk-zktls` (`ZkSpine`
//! 128-bit QROM + `panzk-voleith` Quicksilver ZK).

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use panzk_voleith::field::{Gf, and_bit};
use panzk_voleith::{Instance, Masking, Params, prove_with, verifier_view, verify_with};
use panzk_xorand::Lin;
use panzk_xorand::chacha20::chacha20_poly1305_encrypt;
use panzk_xorand::zk::{BLIND_VARS, XorAndZkCo, rows_hide, segment_eval};
use panzk_zktls::{
    BinZkProfile, OracleQuote, PRICE_SCALE, WordChaChaPolyReceipt, ZKTLS_ZK_DOMAIN, ZkTlsProver,
    ZkTlsReceipt, ZkTlsShape, ZkTlsStatement, ZkTlsWitness, build_tls13_oracle_session,
    compute_session_commitment, prove_tls_record_word_spine, tls13_record_aad,
    verify_tls_record_word_spine, word_chacha_poly_stats,
};

const ENDPOINT_PREFIX: &[u8] =
    b"GET /v1/oracle/price HTTP/1.1\r\nHost: price.pyth.network\r\n";

fn sample_quote() -> OracleQuote {
    let mut mint = [0u8; 32];
    for (i, slot) in mint.iter_mut().enumerate() {
        *slot = (0xA0u8).wrapping_add((i as u8).wrapping_mul(7));
    }
    // $185.420000 (`185_420_000` at `PRICE_SCALE = 1_000_000`)
    OracleQuote::new(mint, 185_420_000, 1_764_662_400).unwrap()
}

fn solve_gf2(vs: &[BinExt], target: BinExt) -> Option<Vec<bool>> {
    let bits = |x: BinExt| -> [u64; 5] { core::array::from_fn(|i| x.0[i].0) };
    let get = |x: &[u64], p: usize| (x[p / 64] >> (p % 64)) & 1 == 1;
    let n = vs.len();
    let mut basis: Vec<([u64; 5], Vec<u64>, usize)> = Vec::new();
    for (j, &v) in vs.iter().enumerate() {
        let mut x = bits(v);
        let mut c = vec![0u64; n.div_ceil(64)];
        c[j / 64] |= 1 << (j % 64);
        for (b, bc, p) in &basis {
            if get(&x, *p) {
                x.iter_mut().zip(b).for_each(|(a, y)| *a ^= y);
                c.iter_mut().zip(bc).for_each(|(a, y)| *a ^= y);
            }
        }
        if let Some(p) = (0..320).find(|&p| get(&x, p)) {
            basis.push((x, c, p));
        }
    }
    let mut x = bits(target);
    let mut c = vec![0u64; n.div_ceil(64)];
    for (b, bc, p) in &basis {
        if get(&x, *p) {
            x.iter_mut().zip(b).for_each(|(a, y)| *a ^= y);
            c.iter_mut().zip(bc).for_each(|(a, y)| *a ^= y);
        }
    }
    (x == [0; 5]).then(|| (0..n).map(|j| get(&c, j)).collect())
}

fn vole_quicksilver_a1(inst: &Instance<'_>, w: &[bool], tag: &[Gf], chi: &[Gf]) -> Gf {
    let c = inst.circuit;
    let form = |l: &Lin| (l.eval(w), l.ws.iter().fold(Gf::ZERO, |acc, &i| acc + tag[i as usize]));
    let nonlinear_rows: Vec<_> = c
        .rows()
        .iter()
        .filter(|r| !r.a.ws.is_empty() && !r.b.ws.is_empty())
        .collect();
    let mut sa1 = Gf::ZERO;
    for (r, &x) in nonlinear_rows.iter().zip(chi) {
        let ((a, va), (b, vb), (_, vc)) = (form(&r.a), form(&r.b), form(&r.c));
        sa1 += x * (and_bit(vb, a) + and_bit(va, b) + vc + tag[r.out as usize]);
    }
    for ((l, _), &x) in inst.claims.iter().zip(&chi[nonlinear_rows.len()..]) {
        sa1 += x * form(l).1;
    }
    sa1
}

#[test]
fn proves_and_verifies_tls13_oracle_price_receipt_roundtrip() {
    let shape = ZkTlsShape::default_oracle_feed(ENDPOINT_PREFIX.len());
    let prover = ZkTlsProver::build(shape).unwrap();
    let quote = sample_quote();

    // Verify `dreggference` `PRICE_SCALE` (`1_000_000`) alignment: 10 units @ $185.420000 = $1,854.200000.
    assert_eq!(PRICE_SCALE, 1_000_000);
    assert_eq!(quote.to_vault_price_e6(), 185_420_000);
    assert_eq!(
        quote.checked_quote_value(10 * PRICE_SCALE),
        Some(1_854_200_000)
    );

    // Use non-8-byte-aligned response headers (`29` bytes -> `hdr_end_byte = 44`, `json_byte_offset = 48 + 3 = 51`)
    // to exercise sub-word unaligned barrel shifting on both `\r\n\r\n` and JSON decoding!
    let (mut stmt, mut wit) = build_tls13_oracle_session(
        &shape,
        ENDPOINT_PREFIX,
        b"Authorization: Bearer sk_live_alpha_secret_token_9912\r\n",
        b"Content-Type: text/json;v=1\r\n",
        quote,
        [0x11; 32],
        [0x22; 32],
        [0x33; 32],
        *b"req_nonce_01",
        *b"rsp_nonce_01",
    )
    .unwrap();

    // Shift JSON body by 3 leading spaces after `\r\n\r\n` so `json_byte_offset % 8 != 0` too!
    let json = quote.canonical_json().unwrap();
    let mut unaligned_resp = Vec::with_capacity(shape.resp_pt_bytes);
    unaligned_resp.extend_from_slice(b"HTTP/1.1 200 OK\r\nContent-Type: text/json;v=1\r\n\r\n   ");
    unaligned_resp.extend_from_slice(&json);
    unaligned_resp.resize(shape.resp_pt_bytes - 1, b' ');
    unaligned_resp.push(0x17);
    let (resp_ct, resp_tag) =
        chacha20_poly1305_encrypt(&wit.server_key, &stmt.resp_nonce, &stmt.resp_aad, &unaligned_resp);
    stmt.resp_ciphertext = resp_ct;
    stmt.resp_tag = resp_tag;
    wit.resp_inner_plaintext = unaligned_resp;

    let offsets = prover.scan_offsets(&wit).unwrap();
    assert_ne!(offsets.hdr_end_byte % 8, 0, "hdr_end_byte exercises unaligned load");
    assert_ne!(offsets.json_byte_offset % 8, 0, "json_byte_offset exercises unaligned load");
    assert!(prover.check_witness(&stmt, &wit).unwrap());

    // 1. Primary 128-bit QROM `ZkSpine` receipt + full binary serialization roundtrip:
    let mut rng = XofRng::from_seed([0x71; 32]);
    let receipt = prover.prove(&stmt, &wit, &mut rng).unwrap();
    prover.verify(&stmt, &receipt).unwrap();

    let encoded = receipt.to_bytes();
    let decoded = ZkTlsReceipt::from_bytes(&encoded).unwrap();
    assert_eq!(decoded, receipt);
    prover.verify(&stmt, &decoded).unwrap();

    // Serialization rejection checks: truncated buffer & trailing byte.
    assert!(ZkTlsReceipt::from_bytes(&encoded[..encoded.len() - 1]).is_err());
    let mut with_trailing = encoded.clone();
    with_trailing.push(0);
    assert!(ZkTlsReceipt::from_bytes(&with_trailing).is_err());

    // 2. Post-quantum VOLE-in-the-head (`Params::qrom_s()`) verification on the same circuit:
    let qrom = Params::qrom_s();
    let vole_proof = prover.prove_vole(&qrom, &stmt, &wit, [0x72; 32]).unwrap();
    prover.verify_vole(&qrom, &stmt, &vole_proof).unwrap();

    // 3. Single-record TLS 1.3 receipt (`ZkTlsShape::single_record_oracle(192)`, 1-block BLAKE3
    //    `key_commitment = BLAKE3(server_key || blind)`) roundtrip:
    let single_shape = ZkTlsShape::single_record_oracle(192);
    let single_prover = ZkTlsProver::build(single_shape).unwrap();
    let (s_stmt, s_wit) = build_tls13_oracle_session(
        &single_shape,
        b"",
        b"",
        b"Authorization: Bearer sk_live_echoed_token\r\n",
        quote,
        [0x88; 32],
        [0u8; 32],
        [0x99; 32],
        [0u8; 12],
        *b"rsp_single01",
    )
    .unwrap();
    let s_receipt = single_prover.prove(&s_stmt, &s_wit, &mut rng).unwrap();
    single_prover.verify(&s_stmt, &s_receipt).unwrap();
}

#[test]
fn hides_secret_auth_headers_and_session_key() {
    let shape = ZkTlsShape::default_oracle_feed(ENDPOINT_PREFIX.len());
    let prover = ZkTlsProver::build(shape).unwrap();
    let quote = sample_quote();

    let auth_variants: [&[u8]; 3] = [
        b"Authorization: Bearer sk_live_secret_bearer_0001\r\n",
        b"Cookie: session=eyJhbGciOiJIUzI1NiJ9_secret_cookie\r\n",
        b"X-Api-Key: pyth_pro_secret_key_abcdef0123456789\r\n",
    ];
    let sessions: Vec<(ZkTlsStatement, ZkTlsWitness)> = auth_variants
        .iter()
        .enumerate()
        .map(|(i, hdr)| {
            build_tls13_oracle_session(
                &shape,
                ENDPOINT_PREFIX,
                hdr,
                b"Set-Cookie: sid=private_resp_cookie\r\n",
                quote,
                [0x40 + i as u8; 32],
                [0x50 + i as u8; 32],
                [0x60 + i as u8; 32],
                [0x10 + i as u8; 12],
                [0x20 + i as u8; 12],
            )
            .unwrap()
        })
        .collect();

    // Verify all three private header styles (`Authorization: Bearer`, `Cookie:`, `X-Api-Key:`)
    // prove and verify cleanly on `ZkSlabProver`.
    let mut rng = XofRng::from_seed([0x81; 32]);
    let receipt0 = prover.prove(&sessions[0].0, &sessions[0].1, &mut rng).unwrap();
    prover.verify(&sessions[0].0, &receipt0).unwrap();
    for (stmt, wit) in &sessions[1..] {
        assert!(prover.check_witness(stmt, wit).unwrap());
    }

    // --- Part A: `ZkSpine` (`XorAndZkCo`) rank-320 hiding & algebraic replay distinguisher ---
    let layout = prover.spine_layout();
    let co = XorAndZkCo::new(layout, "zktls", prover.spine_circuit()).unwrap();
    let stmt0_bytes = sessions[0].0.statement_bytes(&shape);
    let mut t = BinTranscript::new(ZKTLS_ZK_DOMAIN);
    t.absorb(b"dsig-spine/zk/statement", &stmt0_bytes);
    t.absorb(b"dsig-spine/zk/statement", &layout.descriptor());
    t.absorb(b"dsig-spine/zk/statement", &[receipt0.opening.profile().id()]);
    t.absorb(b"dsig-spine/zk/roots", receipt0.opening.commitment_root());
    t.absorb(b"dsig-spine/zk/coprocessor", &0u64.to_le_bytes());

    let (rho, _, rho2) = co
        .replay_points(layout, &receipt0.co_proof, &mut t)
        .expect("exact transcript replay of XorAndZkCo");
    assert!(rows_hide(&rho), "blinding sub-cube must achieve full GF(2) rank 320 at rho");

    let revealed = [
        receipt0.co_proof.finals[0],
        receipt0.co_proof.finals[1],
        receipt0.co_proof.finals[2],
        receipt0.co_proof.value,
    ];
    let w_candidates: Vec<Vec<bool>> = sessions
        .iter()
        .map(|(s, w)| prover.spine_witness_wires(s, w).unwrap())
        .collect();

    let zk_shape = co.shape.clone();
    let seg_bits = |w: &[bool], r: &[bool], upper: &[bool]| -> Vec<bool> {
        let n = 1usize << zk_shape.vars;
        let half = n / 2;
        (0..n)
            .map(|i| {
                if i < w.len() {
                    w[i]
                } else if i >= zk_shape.w0 && i < zk_shape.w0 + r.len() {
                    r[i - zk_shape.w0]
                } else if i >= half {
                    upper[i - half]
                } else {
                    false
                }
            })
            .collect()
    };
    let blind_b = 1usize << BLIND_VARS;
    let zero_r = vec![false; 3 * blind_b];
    let zero_upper = vec![false; 1 << (zk_shape.vars - 1)];

    // Unblinded evaluation matches ZERO candidates (not even the true `Authorization: Bearer` witness!).
    let unblinded_hits = w_candidates
        .iter()
        .filter(|w| co.revealed(&seg_bits(w, &zero_r, &zero_upper), &rho, &rho2) == revealed)
        .count();
    assert_eq!(unblinded_hits, 0, "ZkSpine blinding hides all candidate auth headers and keys");

    // Moreover, solving the segment blinding bits `(r1, r2, r3, upper)` makes BOTH the `Cookie:`
    // witness AND the `X-Api-Key:` witness reproduce the EXACT revealed values of the `Bearer` proof!
    let e = eq_table(&rho);
    let f = eq_table(&rho2);
    let row_vectors: Vec<BinExt> = (0..blind_b).map(|j| e[zk_shape.r0 + j]).collect();
    let half = 1usize << (zk_shape.vars - 1);
    let upper_vectors: Vec<BinExt> = (0..1024).map(|i| f[half + i]).collect();

    for w_alt in &w_candidates[1..] {
        let alt_data = co.revealed(&seg_bits(w_alt, &zero_r, &zero_upper), &rho, &rho2);
        let mut r_bits = Vec::with_capacity(3 * blind_b);
        for k in 0..3 {
            r_bits.extend(solve_gf2(&row_vectors, revealed[k] + alt_data[k]).expect("rank-320 row blinding spans"));
        }
        let partial = seg_bits(w_alt, &r_bits, &zero_upper);
        let mut upper = solve_gf2(&upper_vectors, revealed[3] + segment_eval(&partial, &rho2))
            .expect("upper-half segment blinding spans");
        upper.resize(half, false);
        let m_alt = seg_bits(w_alt, &r_bits, &upper);
        assert!(prover.spine_circuit().sat(&m_alt[..prover.spine_circuit().wires()]));
        assert_eq!(
            co.revealed(&m_alt, &rho, &rho2),
            revealed,
            "alternative Cookie / X-Api-Key witness is information-theoretically indistinguishable at revealed points"
        );
    }

    // --- Part B: `panzk_voleith::verifier_view` distinguisher (`NoQsMask` = 100% leak vs `Full` = 0 hits) ---
    let params = Params::faest_128f();
    let (pub0, wit0) = prover.inputs_and_witness(&sessions[0].0, &sessions[0].1).unwrap();
    let inst0 = prover.compiled().instance(&pub0).unwrap();
    let glue_candidates: Vec<Vec<bool>> = sessions
        .iter()
        .map(|(s, w)| {
            let (pi, wi) = prover.inputs_and_witness(s, w).unwrap();
            prover.compiled().witness_wires(&pi, &wi).unwrap()
        })
        .collect();

    let distinguish_vole = |proof: &panzk_voleith::Proof| -> Vec<usize> {
        let (key, delta, chi) = verifier_view(&inst0, &params, proof).unwrap();
        glue_candidates
            .iter()
            .enumerate()
            .filter_map(|(idx, w)| {
                let tag: Vec<Gf> = key.iter().zip(w).map(|(&q, &b)| q + and_bit(delta, b)).collect();
                (vole_quicksilver_a1(&inst0, w, &tag, &chi) == proof.msg3.a_tilde).then_some(idx)
            })
            .collect()
    };

    let w0_glue = prover.compiled().witness_wires(&pub0, &wit0).unwrap();
    let leaky = prove_with(inst0.clone(), &params, w0_glue.clone(), [0x82; 32], Masking::NoQsMask).unwrap();
    assert_eq!(verify_with(&inst0, &params, &leaky, Masking::NoQsMask), Ok(()));
    assert_eq!(
        distinguish_vole(&leaky),
        vec![0],
        "positive control: unmasked NoQsMask leaks the exact Bearer witness"
    );

    let hiding = prove_with(inst0.clone(), &params, w0_glue, [0x83; 32], Masking::Full).unwrap();
    assert_eq!(verify_with(&inst0, &params, &hiding, Masking::Full), Ok(()));
    assert_eq!(
        distinguish_vole(&hiding),
        Vec::<usize>::new(),
        "real Masking::Full proof leaks 0 distinguisher hits across all candidate auth headers"
    );
}

#[test]
fn rejects_tampered_price_field() {
    let shape = ZkTlsShape::default_oracle_feed(ENDPOINT_PREFIX.len());
    let prover = ZkTlsProver::build(shape).unwrap();
    let quote = sample_quote();
    let (stmt, wit) = build_tls13_oracle_session(
        &shape,
        ENDPOINT_PREFIX,
        b"Authorization: Bearer sk_live_price_test\r\n",
        b"",
        quote,
        [0x14; 32],
        [0x24; 32],
        [0x34; 32],
        *b"req_nonce_04",
        *b"rsp_nonce_04",
    )
    .unwrap();

    let mut rng = XofRng::from_seed([0x91; 32]);
    let receipt = prover.prove(&stmt, &wit, &mut rng).unwrap();
    prover.verify(&stmt, &receipt).unwrap();

    // 1. Tampering public `price_e6` (`+1`, `-1`, `*10`), `timestamp`, or `mint` on a valid receipt fails.
    for bad_price in [quote.price_e6 + 1, quote.price_e6 - 1, quote.price_e6 * 10] {
        let mut bad_stmt = stmt.clone();
        bad_stmt.quote.price_e6 = bad_price;
        let err = prover.verify(&bad_stmt, &receipt).unwrap_err();
        assert!(format!("{err:?}").contains("Outer"), "Round-0 sumcheck must reject bad price: {err:?}");
    }
    let mut bad_ts = stmt.clone();
    bad_ts.quote.timestamp += 1;
    assert!(prover.verify(&bad_ts, &receipt).is_err());

    let mut bad_mint = stmt.clone();
    bad_mint.quote.mint[15] ^= 0x01;
    assert!(prover.verify(&bad_mint, &receipt).is_err());

    // 2. Witness JSON holds a different price (`185_420_001`), validly encrypted under `server_key`,
    //    while public statement claims `185_420_000`: must fail witness check & proving!
    let wrong_quote = OracleQuote::new(quote.mint, quote.price_e6 + 1, quote.timestamp).unwrap();
    let (mut mismatch_stmt, mismatch_wit) = build_tls13_oracle_session(
        &shape,
        ENDPOINT_PREFIX,
        b"Authorization: Bearer sk_live_price_test\r\n",
        b"",
        wrong_quote,
        [0x14; 32],
        [0x24; 32],
        [0x34; 32],
        *b"req_nonce_04",
        *b"rsp_nonce_04",
    )
    .unwrap();
    mismatch_stmt.quote.price_e6 = quote.price_e6;
    assert!(!prover.check_witness(&mismatch_stmt, &mismatch_wit).unwrap());
    assert!(prover.prove(&mismatch_stmt, &mismatch_wit, &mut rng).is_err());

    // 3. Digit-truncation attack: witness JSON has `price_e6 = 185420000` (`9` digits), adversarial
    //    prover supplies `price_len = 6` claiming `price_e6 = 185420`! Rejected because byte 6 is `'0'`, not `','`!
    let mut trunc_offsets = prover.scan_offsets(&wit).unwrap();
    trunc_offsets.price_len = 6;
    let mut trunc_stmt = stmt.clone();
    trunc_stmt.quote.price_e6 = 185_420;
    let (trunc_pub, trunc_wit) = prover
        .inputs_and_witness_with_offsets(&trunc_stmt, &wit, trunc_offsets)
        .unwrap();
    assert!(
        !prover.compiled().check_witness(&trunc_pub, &trunc_wit).unwrap(),
        "truncating trailing decimal digits via forged price_len must fail delimiter check"
    );

    // 4. Leading zero `"0185420000"` in JSON `price_e6` is rejected by canonical `'1'..'9'` first-digit check.
    let mut hex_mint = String::new();
    for &b in &quote.mint {
        hex_mint.push_str(&format!("{b:02x}"));
    }
    let non_canonical_json = format!(
        "{{\"mint\":\"{hex_mint}\",\"price_e6\":0185420000,\"timestamp\":{}}}",
        quote.timestamp
    );
    let mut lead_zero_resp = Vec::with_capacity(shape.resp_pt_bytes);
    lead_zero_resp.extend_from_slice(b"HTTP/1.1 200 OK\r\n\r\n");
    lead_zero_resp.extend_from_slice(non_canonical_json.as_bytes());
    lead_zero_resp.resize(shape.resp_pt_bytes - 1, b' ');
    lead_zero_resp.push(0x17);
    let (lz_ct, lz_tag) =
        chacha20_poly1305_encrypt(&wit.server_key, &stmt.resp_nonce, &stmt.resp_aad, &lead_zero_resp);
    let mut lz_stmt = stmt.clone();
    lz_stmt.resp_ciphertext = lz_ct;
    lz_stmt.resp_tag = lz_tag;
    let mut lz_wit = wit.clone();
    lz_wit.resp_inner_plaintext = lead_zero_resp;
    assert!(!prover.check_witness(&lz_stmt, &lz_wit).unwrap());
}

#[test]
fn rejects_forged_poly1305_tag() {
    let shape = ZkTlsShape::default_oracle_feed(ENDPOINT_PREFIX.len());
    let prover = ZkTlsProver::build(shape).unwrap();
    let quote = sample_quote();
    let (stmt, wit) = build_tls13_oracle_session(
        &shape,
        ENDPOINT_PREFIX,
        b"X-Api-Key: secret_api_key_for_tag_test\r\n",
        b"",
        quote,
        [0x15; 32],
        [0x25; 32],
        [0x35; 32],
        *b"req_nonce_05",
        *b"rsp_nonce_05",
    )
    .unwrap();

    let mut rng = XofRng::from_seed([0xA1; 32]);
    let receipt = prover.prove(&stmt, &wit, &mut rng).unwrap();
    prover.verify(&stmt, &receipt).unwrap();

    // 1-bit tamper on `resp_tag`:
    let mut bad_tag = stmt.clone();
    bad_tag.resp_tag[0] ^= 0x01;
    assert!(prover.verify(&bad_tag, &receipt).is_err());

    // 1-bit tamper on `resp_ciphertext`:
    let mut bad_ct = stmt.clone();
    bad_ct.resp_ciphertext[42] ^= 0x80;
    assert!(prover.verify(&bad_ct, &receipt).is_err());

    // 1-bit tamper on `resp_aad`:
    let mut bad_aad = stmt.clone();
    bad_aad.resp_aad[4] ^= 0x01;
    assert!(prover.verify(&bad_aad, &receipt).is_err());

    // 1-bit tamper on `resp_nonce`:
    let mut bad_nonce = stmt.clone();
    bad_nonce.resp_nonce[11] ^= 0x01;
    assert!(prover.verify(&bad_nonce, &receipt).is_err());

    // 1-bit tamper on `session_commitment`:
    let mut bad_commit = stmt.clone();
    bad_commit.session_commitment[31] ^= 0x01;
    assert!(prover.verify(&bad_commit, &receipt).is_err());

    // Forged Poly1305 tag in witness/statement under wrong `server_key`:
    let mut wrong_key_wit = wit.clone();
    wrong_key_wit.server_key[0] ^= 0xFF;
    wrong_key_wit.blind = [0x99; 32];
    let (_, req_tag) =
        chacha20_poly1305_encrypt(&wrong_key_wit.client_key, &wrong_key_wit.req_nonce, &wrong_key_wit.req_aad, &wrong_key_wit.req_inner_plaintext);
    let mut wrong_key_stmt = stmt.clone();
    wrong_key_stmt.session_commitment = compute_session_commitment(
        &wrong_key_wit.server_key,
        &wrong_key_wit.client_key,
        &req_tag,
        &wrong_key_wit.blind,
    );
    assert!(!prover.check_witness(&wrong_key_stmt, &wrong_key_wit).unwrap());
    assert!(prover.prove(&wrong_key_stmt, &wrong_key_wit, &mut rng).is_err());
}

#[test]
fn rejects_leaked_auth_header() {
    // Use a 320-byte server response shape so a full 119-byte smuggled JSON quote fits inside
    // an HTTP header BEFORE `\r\n\r\n` while the real JSON quote sits in the body AFTER `\r\n\r\n`!
    let shape = ZkTlsShape {
        req_pt_bytes: 128,
        resp_pt_bytes: 320,
        endpoint_prefix_len: ENDPOINT_PREFIX.len(),
    };
    let prover = ZkTlsProver::build(shape).unwrap();
    let real_quote = sample_quote();
    let (stmt, _wit) = build_tls13_oracle_session(
        &shape,
        ENDPOINT_PREFIX,
        b"Authorization: Bearer sk_live_top_secret_do_not_leak\r\n",
        b"Set-Cookie: auth=ultra_secret_cookie\r\n",
        real_quote,
        [0x16; 32],
        [0x26; 32],
        [0x36; 32],
        *b"req_nonce_06",
        *b"rsp_nonce_06",
    )
    .unwrap();

    // --- 1. Static Circuit & Wiring Zero-Leakage Audit ---
    // Prove that ZERO wires from `client_key`, `req_nonce`, `private_req_headers`, `server_key`,
    // `private_resp_headers_and_body`, or `session_blind` appear in `Instance::fixed`,
    // `Wiring::fixed`, or single-wire `static_claims`!
    let pub_in = prover.public_inputs(&stmt).unwrap();
    let inst = prover.compiled().instance(&pub_in).unwrap();
    let wiring = prover.spine_wiring_for(&stmt).unwrap();
    let co = XorAndZkCo::new(prover.spine_layout(), "zktls", prover.spine_circuit()).unwrap();
    let private_ranges = prover.private_wire_ranges();

    for (region_name, range) in &private_ranges {
        assert!(!range.is_empty(), "{region_name} must be non-empty");
        for &(w_idx, _) in &inst.fixed {
            assert!(
                !range.contains(&(w_idx as usize)),
                "LEAK: private wire {w_idx} in {region_name} ({range:?}) was fixed in Instance::fixed!"
            );
        }
        for (lin, _) in prover.compiled().static_claims() {
            if lin.ws.len() == 1 {
                let w = lin.ws[0] as usize;
                assert!(
                    !range.contains(&w),
                    "LEAK: private wire {w} in {region_name} was pinned by a single-wire static claim!"
                );
            }
        }
        let spine_positions: std::collections::HashSet<usize> =
            range.clone().map(|w| co.position(prover.spine_layout(), w)).collect();
        for &(pos, _) in &wiring.fixed {
            assert!(
                !spine_positions.contains(&pos),
                "LEAK: private spine position {pos} in {region_name} was fixed in Wiring::fixed!"
            );
        }
    }

    // --- 2. Dynamic HTTP Header-Smuggling Falsifier ---
    // Server echoes a smuggled JSON quote (`price_e6 = 999_999_999`) inside an `X-Echo` header
    // BEFORE `\r\n\r\n`, while the real HTTP body AFTER `\r\n\r\n` has `price_e6 = 185_420_000`.
    let poisoned_quote = OracleQuote::new(real_quote.mint, 999_999_999, real_quote.timestamp).unwrap();
    let poisoned_json = poisoned_quote.canonical_json().unwrap();
    let mut smuggled_hdr = b"X-Echo: ".to_vec();
    smuggled_hdr.extend_from_slice(&poisoned_json);
    smuggled_hdr.extend_from_slice(b"\r\n");

    let (honest_stmt, smuggled_wit) = build_tls13_oracle_session(
        &shape,
        ENDPOINT_PREFIX,
        b"Authorization: Bearer sk_live_top_secret_do_not_leak\r\n",
        &smuggled_hdr,
        real_quote,
        [0x16; 32],
        [0x26; 32],
        [0x36; 32],
        *b"req_nonce_06",
        *b"rsp_nonce_06",
    )
    .unwrap();

    // Honest body quote (`185_420_000`) after `\r\n\r\n` STILL verifies!
    assert!(prover.check_witness(&honest_stmt, &smuggled_wit).unwrap());

    // Now attempt to claim `poisoned_quote` (`999_999_999`) by pointing `json_byte_offset` at the
    // smuggled `X-Echo` header (`byte 25`, BEFORE the real `\r\n\r\n`!):
    let smuggled_json_off = smuggled_wit
        .resp_inner_plaintext
        .windows(9)
        .position(|w| w == b"{\"mint\":\"")
        .unwrap() as u64;
    let real_offsets = prover.scan_offsets(&smuggled_wit).unwrap();
    assert!(smuggled_json_off < real_offsets.hdr_end_byte);

    let mut forged_stmt = honest_stmt.clone();
    forged_stmt.quote = poisoned_quote;

    // Test both keeping `hdr_end_byte` at the real `\r\n\r\n` (violating `hdr_end + 4 <= json_off`)
    // AND trying every candidate `hdr_end_byte < smuggled_json_off` (violating `\r\n\r\n` equality)!
    let mut candidate_hdr_ends: Vec<u64> = (0..=smuggled_json_off).collect();
    candidate_hdr_ends.push(real_offsets.hdr_end_byte);
    for cand_hdr_end in candidate_hdr_ends {
        let adv_offsets = panzk_zktls::ZkTlsOffsets {
            req_hdr_end_byte: real_offsets.req_hdr_end_byte,
            hdr_end_byte: cand_hdr_end,
            json_byte_offset: smuggled_json_off,
            price_len: 9,
            ts_len: real_offsets.ts_len,
        };
        let (adv_pub, adv_wit) = prover
            .inputs_and_witness_with_offsets(&forged_stmt, &smuggled_wit, adv_offsets)
            .unwrap();
        assert!(
            !prover.compiled().check_witness(&adv_pub, &adv_wit).unwrap(),
            "header-smuggled JSON at offset {smuggled_json_off} with hdr_end={cand_hdr_end} MUST be rejected!"
        );
    }
}

#[test]
fn rejects_wrong_tls13_inner_content_type() {
    let shape = ZkTlsShape::default_oracle_feed(ENDPOINT_PREFIX.len());
    let prover = ZkTlsProver::build(shape).unwrap();
    let quote = sample_quote();
    let (stmt, wit) = build_tls13_oracle_session(
        &shape,
        ENDPOINT_PREFIX,
        b"Authorization: Bearer sk_live_content_type_test\r\n",
        b"",
        quote,
        [0x17; 32],
        [0x27; 32],
        [0x37; 32],
        *b"req_nonce_07",
        *b"rsp_nonce_07",
    )
    .unwrap();
    assert!(prover.check_witness(&stmt, &wit).unwrap());

    // 1. Mutate server response trailing `0x17` (`ApplicationData`) to `0x16` (`Handshake`) and
    //    re-encrypt honestly under `server_key`: circuit must reject!
    let mut bad_resp_wit = wit.clone();
    *bad_resp_wit.resp_inner_plaintext.last_mut().unwrap() = 0x16;
    let resp_aad = tls13_record_aad(shape.resp_pt_bytes).unwrap();
    let (bad_ct, bad_tag) = chacha20_poly1305_encrypt(
        &bad_resp_wit.server_key,
        &stmt.resp_nonce,
        &resp_aad,
        &bad_resp_wit.resp_inner_plaintext,
    );
    let mut bad_resp_stmt = stmt.clone();
    bad_resp_stmt.resp_ciphertext = bad_ct;
    bad_resp_stmt.resp_tag = bad_tag;

    assert!(!prover.check_witness(&bad_resp_stmt, &bad_resp_wit).unwrap());
    let mut rng = XofRng::from_seed([0xB1; 32]);
    assert!(prover.prove(&bad_resp_stmt, &bad_resp_wit, &mut rng).is_err());

    // 2. Mutate client request trailing `0x17` to `0x16` (`Handshake`) and recompute `session_commitment`:
    //    circuit must reject!
    let mut bad_req_wit = wit.clone();
    *bad_req_wit.req_inner_plaintext.last_mut().unwrap() = 0x16;
    let (_, bad_req_tag) = chacha20_poly1305_encrypt(
        &bad_req_wit.client_key,
        &bad_req_wit.req_nonce,
        &bad_req_wit.req_aad,
        &bad_req_wit.req_inner_plaintext,
    );
    let mut bad_req_stmt = stmt.clone();
    bad_req_stmt.session_commitment = compute_session_commitment(
        &bad_req_wit.server_key,
        &bad_req_wit.client_key,
        &bad_req_tag,
        &bad_req_wit.blind,
    );
    assert!(!prover.check_witness(&bad_req_stmt, &bad_req_wit).unwrap());
    assert!(prover.prove(&bad_req_stmt, &bad_req_wit, &mut rng).is_err());
}

#[test]
fn zktls_prover_supports_everyday80_and_standard128_and_rejects_downgrade() {
    let shape = ZkTlsShape::single_record_oracle(176);
    let prover = ZkTlsProver::build(shape).unwrap();
    let quote = sample_quote();
    let (stmt, wit) = build_tls13_oracle_session(
        &shape,
        b"",
        b"",
        b"Set-Cookie: sid=sk_live_tier_test\r\n",
        quote,
        [0x21; 32],
        [0u8; 32],
        [0x31; 32],
        [0u8; 12],
        *b"rsp_tier_001",
    )
    .unwrap();

    let mut rng = XofRng::from_seed([0xC1; 32]);
    let rec_e80 = prover.prove(&stmt, &wit, &mut rng).unwrap();
    assert_eq!(rec_e80.profile(), BinZkProfile::Everyday80);
    prover.verify(&stmt, &rec_e80).unwrap();
    prover
        .verify_with_profile(&stmt, BinZkProfile::Everyday80, &rec_e80)
        .unwrap();

    let rec_s128 = prover
        .prove_with_profile(&stmt, &wit, BinZkProfile::Standard128, &mut rng)
        .unwrap();
    assert_eq!(rec_s128.profile(), BinZkProfile::Standard128);
    prover
        .verify_with_profile(&stmt, BinZkProfile::Standard128, &rec_s128)
        .unwrap();

    // Strict profile mismatch / downgrade rejection in both directions:
    let err_down = prover
        .verify_with_profile(&stmt, BinZkProfile::Standard128, &rec_e80)
        .unwrap_err();
    assert!(
        format!("{err_down:?}").contains("ProfileMismatch"),
        "expected ProfileMismatch on Everyday80 -> Standard128 downgrade, got {err_down:?}"
    );
    let err_up = prover
        .verify_with_profile(&stmt, BinZkProfile::Everyday80, &rec_s128)
        .unwrap_err();
    assert!(
        format!("{err_up:?}").contains("ProfileMismatch"),
        "expected ProfileMismatch on Standard128 -> Everyday80 mismatch, got {err_up:?}"
    );

    // Exact canonical wire roundtrip for BOTH profiles + profile-byte tamper rejection:
    for (profile, rec) in [
        (BinZkProfile::Everyday80, &rec_e80),
        (BinZkProfile::Standard128, &rec_s128),
    ] {
        let raw = rec.to_bytes();
        let dec = ZkTlsReceipt::from_bytes(&raw).unwrap();
        assert_eq!(&dec, rec);
        prover.verify_with_profile(&stmt, profile, &dec).unwrap();
        assert!(ZkTlsReceipt::from_bytes(&raw[..raw.len() - 1]).is_err());
        let mut trailing = raw.clone();
        trailing.push(0xAA);
        assert!(ZkTlsReceipt::from_bytes(&trailing).is_err());

        // Flip profile byte immediately after `ZKO2` wire tag inside `ZkOpening`:
        let zko_pos = raw.windows(4).position(|w| w == b"ZKO2").expect("ZKO2 tag");
        let mut bad_prof = raw;
        bad_prof[zko_pos + 4] ^= 1;
        assert!(
            ZkTlsReceipt::from_bytes(&bad_prof).is_err(),
            "mutating ZkOpening profile byte must fail wire deserialization"
        );
    }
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
    let edge_ks = panzk_xorand::chacha20::chacha20_xor(&edge_key, 1, &edge_nonce, &[0u8; 32]);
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
