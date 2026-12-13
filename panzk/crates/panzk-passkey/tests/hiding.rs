//! Zero-knowledge hiding, soundness, wire-codec, and arbitrary-origin tests for the composed
//! WebAuthn passkey proof (`ZkPasskeySystem`: Unified `GF(2^64)` Binary Spine + native
//! `Circle-P256`).
//!
//! An ECDSA signature `(r, s)` and its twin `(r, n - s)` both verify, so an assertion and its twin
//! are two valid witnesses for one statement. The replay probes compare their randomized
//! commitments and MACs under independent prover seeds.

use std::time::Instant;

use dsig_binfield::BinExt;
use dsig_circle_p256::CircleLinkedProof;
use dsig_realcrypto::p256_ecdsa::{Modulus, N as P256_N, ProjectivePoint, U256, divrem_wide, inv_mod, verify_prehash};
use dsig_realcrypto::sha256::sha256;
use dsig_slab::zk::set_force_general_position_fails_for_test;
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::statement::{COSE_CONSTANTS, COSE_X, COSE_Y};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkPasskeySystem, ZkSpinePasskeyProof};

const N: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xbc, 0xe6, 0xfa, 0xad, 0xa7,
    0x17, 0x9e, 0x84, 0xf3, 0xb9, 0xca, 0xc2, 0xfc, 0x63, 0x25, 0x51,
];

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn arr32(s: &str) -> [u8; 32] {
    unhex(s).try_into().expect("32 bytes")
}

fn valid() -> (Statement, Assertion) {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    let v = all.as_array().unwrap().iter().find(|v| v["name"] == "valid").expect("the valid vector");
    let (st, a) = (&v["statement"], &v["assertion"]);
    let s = |x: &serde_json::Value| x.as_str().expect("string").to_string();
    let cdj = unhex(&s(&a["client_data_json"]));
    let stmt = Statement {
        base: 1 << 20,
        rp_id: s(&st["rp_id"]).into_bytes(),
        challenge: unhex(&s(&st["challenge"])),
        origin: s(&st["origin"]),
        stored_sign_count: st["stored_sign_count"].as_u64().unwrap() as u32,
        require_uv: st["require_uv"].as_bool().unwrap(),
        key_commitment: arr32(&s(&st["key_commitment"])),
        cdj_len: cdj.len(),
    };
    let assertion = Assertion {
        auth_data: unhex(&s(&a["authenticator_data"])),
        client_data_json: cdj,
        cose_key: unhex(&s(&a["credential_public_key"])),
        blind: arr32(&s(&a["blind"])),
        sig_r: arr32(&s(&a["sig_r"])),
        sig_s: arr32(&s(&a["sig_s"])),
    };
    (stmt, assertion)
}

fn neg_mod_n(s: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut borrow = 0i16;
    for i in (0..32).rev() {
        let d = N[i] as i16 - s[i] as i16 - borrow;
        borrow = (d < 0) as i16;
        out[i] = d.rem_euclid(256) as u8;
    }
    assert_eq!(borrow, 0, "s < n");
    out
}

fn high(s: &[u8; 32]) -> bool {
    *s > neg_mod_n(s)
}

fn twins() -> (Statement, [Assertion; 2]) {
    let (stmt, a) = valid();
    let mut b = a.clone();
    b.sig_s = neg_mod_n(&a.sig_s);
    let pair = if high(&a.sig_s) { [b, a] } else { [a, b] };
    (stmt, pair)
}

fn circle_root(p: &CircleLinkedProof) -> &[u8] {
    match p {
        CircleLinkedProof::Everyday80 { commitment, .. } => &commitment.root,
        CircleLinkedProof::Standard128 { commitment, .. } => &commitment.root,
    }
}

fn custom_origin_assertion(origin: &str, rp_id: &str) -> (Statement, Assertion) {
    let challenge = b"arbitrary-origin-zk-passkey-test".to_vec();
    let mut auth_data = Vec::with_capacity(37);
    auth_data.extend_from_slice(&sha256(rp_id.as_bytes()));
    auth_data.push(0x05); // UP | UV
    auth_data.extend_from_slice(&42u32.to_be_bytes());

    let mut stmt = Statement {
        base: 1 << 20,
        rp_id: rp_id.as_bytes().to_vec(),
        challenge,
        origin: origin.to_string(),
        stored_sign_count: 10,
        require_uv: true,
        key_commitment: [0u8; 32],
        cdj_len: 0,
    };
    let mut cdj = stmt.prefix();
    cdj.extend_from_slice(br#","extra":"custom-origin"}"#);
    stmt.cdj_len = cdj.len();

    let d = U256([0x1234_5678_9abc_def1, 0x0fed_cba9_8765_4321, 0x1111_2222_3333_4444, 0x0000_0000_5555_6666]);
    let k = U256([0x7777_8888_9999_aaaa, 0xbbbb_cccc_dddd_eeee, 0x1357_2468_ace0_bdf1, 0x0000_0000_1234_5678]);
    let (qx_u, qy_u) = ProjectivePoint::GENERATOR.mul_scalar(&d).to_affine().expect("finite Q");
    let (rx_u, _) = ProjectivePoint::GENERATOR.mul_scalar(&k).to_affine().expect("finite R");
    let (_, r_u) = divrem_wide(&rx_u.mul_wide(&U256::ONE), &P256_N);

    let mut cose_key = vec![0u8; 77];
    for &(off, byte) in &COSE_CONSTANTS {
        cose_key[off] = byte;
    }
    cose_key[COSE_X..COSE_X + 32].copy_from_slice(&qx_u.to_be_bytes());
    cose_key[COSE_Y..COSE_Y + 32].copy_from_slice(&qy_u.to_be_bytes());
    let blind = [0x9du8; 32];
    let mut key_pre = cose_key.clone();
    key_pre.extend_from_slice(&blind);
    stmt.key_commitment = sha256(&key_pre);

    let cdj_hash = sha256(&cdj);
    let mut msg = auth_data.clone();
    msg.extend_from_slice(&cdj_hash);
    let e_bytes = sha256(&msg);
    let e_u = U256::from_be_bytes(&e_bytes);

    let (_, rd) = divrem_wide(&r_u.mul_wide(&d), &P256_N);
    let (sum, carry) = e_u.adc(&rd);
    let sum_mod = if carry || sum >= P256_N { sum.sbb(&P256_N).0 } else { sum };
    let k_inv = inv_mod(k, Modulus::N);
    let (_, s_u) = divrem_wide(&k_inv.mul_wide(&sum_mod), &P256_N);
    let (sig_r, sig_s) = (r_u.to_be_bytes(), s_u.to_be_bytes());
    let pk = dsig_realcrypto::p256_ecdsa::PublicKey::from_affine(qx_u, qy_u).expect("valid pk");
    assert!(verify_prehash(&pk, &e_bytes, &sig_r, &sig_s));

    (stmt, Assertion { auth_data, client_data_json: cdj, cose_key, blind, sig_r, sig_s })
}

#[test]
fn the_twin_signature_is_a_second_witness() {
    let (stmt, [lo, hi]) = twins();
    assert!(!high(&lo.sig_s) && high(&hi.sig_s));
    assert_ne!(lo.sig_s, hi.sig_s);
    let sys = ZkPasskeySystem::new(&stmt).unwrap();
    for a in [&lo, &hi] {
        let w = sys.binary_half().witness(&stmt, a).unwrap();
        assert!(sys.binary_half().holds(&stmt, &w));
        let qx = U256::from_be_bytes(a.cose_key[COSE_X..COSE_X + 32].try_into().unwrap());
        let qy = U256::from_be_bytes(a.cose_key[COSE_Y..COSE_Y + 32].try_into().unwrap());
        let pk = dsig_realcrypto::p256_ecdsa::PublicKey::from_affine(qx, qy).unwrap();
        let mut msg = a.auth_data.clone();
        msg.extend_from_slice(&sha256(&a.client_data_json));
        assert!(verify_prehash(&pk, &sha256(&msg), &a.sig_r, &a.sig_s));
    }
}

#[test]
fn unified_spine_and_circle_p256_passkey_hides_twin_and_rejects_mutations() {
    let (stmt, pair) = twins();
    let sys = ZkPasskeySystem::new(&stmt).expect("zk passkey system");

    for profile in [PasskeyProfile::Everyday80, PasskeyProfile::Standard128] {
        let mut proofs = Vec::with_capacity(2);
        for (b, a) in pair.iter().enumerate() {
            let t0 = Instant::now();
            let proof = sys
                .prove_spine_with_profile(&stmt, a, profile, [0x40 + b as u8; 32])
                .expect("spine passkey prove");
            let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

            let t1 = Instant::now();
            sys.verify_spine_with_profile(&stmt, profile, &proof)
                .expect("spine passkey verify");
            let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

            let sz = proof.size_breakdown();
            let ceiling = match profile {
                PasskeyProfile::Everyday80 => 185_000,
                PasskeyProfile::Standard128 => 280_000,
            };
            assert!(
                sz.total_bytes < ceiling,
                "unified passkey ({}) expected < {ceiling} B, got {} B",
                profile.name(),
                sz.total_bytes
            );
            eprintln!(
                "[spine-passkey profile={} twin={b} high_s={}] prove={prove_ms:.1}ms verify={verify_ms:.1}ms bin={}B p256={}B mac={}B total={}B ({:.1} KiB)",
                profile.name(),
                high(&a.sig_s),
                sz.bin_bytes,
                sz.p256_bytes,
                sz.mac_bytes,
                sz.total_bytes,
                sz.total_bytes as f64 / 1024.0
            );
            proofs.push(proof);
        }

        // Commitments & MACs are randomized across runs (zero twin distinguisher advantage).
        assert_ne!(proofs[0].bin_opening.commitment_root(), proofs[1].bin_opening.commitment_root());
        assert_ne!(circle_root(&proofs[0].p256), circle_root(&proofs[1].p256));
        assert_ne!(proofs[0].macs, proofs[1].macs);

        // Canonical wire roundtrip + truncation/trailing rejection.
        let bytes = proofs[0].to_bytes();
        assert_eq!(bytes.len(), proofs[0].size_breakdown().total_bytes);
        let dec = ZkSpinePasskeyProof::from_bytes(&bytes).expect("decode spine passkey");
        sys.verify_spine_with_profile(&stmt, profile, &dec).expect("verify decoded");
        assert!(ZkSpinePasskeyProof::from_bytes(&bytes[..bytes.len() - 1]).is_err());
        let mut trailing = bytes;
        trailing.push(0);
        assert!(ZkSpinePasskeyProof::from_bytes(&trailing).is_err());

        // Profile downgrade rejected.
        let other = match profile {
            PasskeyProfile::Everyday80 => PasskeyProfile::Standard128,
            PasskeyProfile::Standard128 => PasskeyProfile::Everyday80,
        };
        assert!(sys.verify_spine_with_profile(&stmt, other, &proofs[0]).is_err());

        // Tampered MAC rejected.
        let mut bad_mac = proofs[0].clone();
        bad_mac.macs[0] ^= 1;
        assert!(sys.verify_spine_with_profile(&stmt, profile, &bad_mac).is_err());

        // Tampered Circle-P256 PoW nonce rejected.
        let mut bad_pow = proofs[0].clone();
        match &mut bad_pow.p256 {
            CircleLinkedProof::Everyday80 { basefold, .. } => basefold.pow_nonce ^= 1,
            CircleLinkedProof::Standard128 { basefold, .. } => basefold.pow_nonce ^= 1,
        }
        assert!(sys.verify_spine_with_profile(&stmt, profile, &bad_pow).is_err());

        // Tampered Quad-GKR message rejected.
        let mut bad_gkr = proofs[0].clone();
        match &mut bad_gkr.p256 {
            CircleLinkedProof::Everyday80 { gkr, .. } => gkr.layers[0].y_u += dsig_circle_p256::Fp256::ONE,
            CircleLinkedProof::Standard128 { gkr, .. } => gkr.layers[0].y_u += dsig_circle_p256::Fp256Ext2::ONE,
        }
        assert!(sys.verify_spine_with_profile(&stmt, profile, &bad_gkr).is_err());

        // Spliced binary + Circle-P256 halves rejected.
        let mut spliced = proofs[0].clone();
        spliced.p256 = proofs[1].p256.clone();
        spliced.macs = proofs[1].macs;
        assert!(sys.verify_spine_with_profile(&stmt, profile, &spliced).is_err());

        // Tampered `run_hidden` binary coprocessor payloads and product wires rejected.
        let mut bad_rows_inner = proofs[0].clone();
        bad_rows_inner.bin_rows.tamper_for_test(|inner, _, _, _| inner.as_mut_slice_for_test()[0] ^= BinExt::ONE);
        assert!(sys.verify_spine_with_profile(&stmt, profile, &bad_rows_inner).is_err());

        let mut bad_rows_prod = proofs[0].clone();
        bad_rows_prod.bin_rows.tamper_for_test(|_, products, _, _| products[0] ^= BinExt::ONE);
        assert!(sys.verify_spine_with_profile(&stmt, profile, &bad_rows_prod).is_err());

        let mut bad_lin = proofs[0].clone();
        bad_lin.bin_linear.tamper_for_test(|inner, _, _, _| inner.as_mut_slice_for_test()[0] ^= BinExt::ONE);
        assert!(sys.verify_spine_with_profile(&stmt, profile, &bad_lin).is_err());

        // Forced `GeneralPosition` header-restart retry draws fresh uniform words + Circle-P256 coins
        // producing a new binary root and verifying cleanly.
        set_force_general_position_fails_for_test(1);
        let retried = sys
            .prove_spine_with_profile(&stmt, &pair[0], profile, [0x40; 32])
            .expect("GeneralPosition header restart succeeds");
        assert_ne!(retried.bin_opening.commitment_root(), proofs[0].bin_opening.commitment_root());
        assert_ne!(circle_root(&retried.p256), circle_root(&proofs[0].p256));
        sys.verify_spine_with_profile(&stmt, profile, &retried)
            .expect("retried proof verifies");

        // Wrong key_commitment or origin rejected.
        let mut bad_stmt = stmt.clone();
        bad_stmt.key_commitment[0] ^= 1;
        assert!(sys.verify_spine_with_profile(&bad_stmt, profile, &proofs[0]).is_err());
        let mut bad_origin = stmt.clone();
        bad_origin.origin = "https://evil.example".to_string();
        assert!(sys.verify_spine_with_profile(&bad_origin, profile, &proofs[0]).is_err());
    }

    // Arbitrary custom origin and clientDataJSON length works end-to-end.
    let (custom_stmt, custom_a) =
        custom_origin_assertion("https://custom-passkey-origin.example.org", "custom-passkey-origin.example.org");
    let custom_sys = ZkPasskeySystem::new(&custom_stmt).expect("dynamic custom origin");
    let custom_proof = custom_sys.prove_spine_everyday80(&custom_stmt, &custom_a, [0x77; 32]).expect("prove custom");
    custom_sys.verify_spine_everyday80(&custom_stmt, &custom_proof).expect("verify custom");
}
