//! Zero-knowledge hiding and soundness tests for the composed WebAuthn passkey proof
//! (`ZkPasskeySystem`: VOLE-in-the-head binary half + `p256_ecdsa_a_linked` hiding WHIR P-256 +
//! 3-repetition `GF(2^128)` interface-only MAC link).
//!
//! An ECDSA signature `(r, s)` and its twin `(r, n - s)` both verify, so an assertion and its twin
//! are two valid witnesses for one statement. The replay probes compare their randomized
//! commitments and MACs under independent prover seeds.

use std::time::Instant;

use dsig_piop::ir::ColumnKind;
use dsig_realcrypto::p256_ecdsa::{Modulus, N as P256_N, ProjectivePoint, U256, divrem_wide, inv_mod, verify_prehash};
use dsig_realcrypto::p256_link::EcdsaLinkedCircuit;
use dsig_realcrypto::sha256::sha256;
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::statement::{COSE_CONSTANTS, COSE_X, COSE_Y};
use panzk_passkey::zk_passkey::{ZkPasskeyProof, ZkPasskeySystem};

/// The order of the P-256 group, big-endian.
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

/// `n - s` for big-endian `0 < s < n`.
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

/// Whether `s > n / 2`, comparing `s` with `n - s`.
fn high(s: &[u8; 32]) -> bool {
    *s > neg_mod_n(s)
}

/// The assertion and its twin, low `s` first.
fn twins() -> (Statement, [Assertion; 2]) {
    let (stmt, a) = valid();
    let mut b = a.clone();
    b.sig_s = neg_mod_n(&a.sig_s);
    let pair = if high(&a.sig_s) { [b, a] } else { [a, b] };
    (stmt, pair)
}

/// Build a valid ES256 WebAuthn assertion for an arbitrary custom origin and `clientDataJSON` length.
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
    assert_ne!(stmt.cdj_len, 132);
    assert_ne!(stmt.cdj_len, 241);

    // Deterministic P-256 test keypair: d -> Q = d*G, k -> R = k*G, r = x_R mod n, s = k^-1 (e + r*d) mod n.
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
        let w = sys.vole().witness(&stmt, a).unwrap();
        assert!(sys.vole().holds(&stmt, &w));
        let qx = U256::from_be_bytes(a.cose_key[COSE_X..COSE_X + 32].try_into().unwrap());
        let qy = U256::from_be_bytes(a.cose_key[COSE_Y..COSE_Y + 32].try_into().unwrap());
        let pk = dsig_realcrypto::p256_ecdsa::PublicKey::from_affine(qx, qy).unwrap();
        let mut msg = a.auth_data.clone();
        msg.extend_from_slice(&sha256(&a.client_data_json));
        assert!(verify_prehash(&pk, &sha256(&msg), &a.sig_r, &a.sig_s));
    }
    // The linked P-256 descriptor exposes ZERO Phase-1 public columns (neither qx, qy, e, r, nor s).
    let desc = EcdsaLinkedCircuit::get().descriptor();
    let phase1_public: usize = desc
        .tables()
        .iter()
        .flat_map(|t| t.columns())
        .filter(|c| c.kind() == ColumnKind::Public && !c.second_phase())
        .count();
    assert_eq!(phase1_public, 0, "p256_ecdsa_a_linked must keep (qx, qy, e, r, s) completely hidden");
}

/// Replay distinguisher: given a ZK passkey proof and precomputed fresh probe proofs for both
/// candidate twins, check whether either probe reproduces any commitment (`vole_com`, P-256
/// `batch_commit`, `psi_commit`, `phase2.commit`) or revealed MAC from `proof`.
fn commitment_replay_distinguisher(
    sys: &ZkPasskeySystem,
    stmt: &Statement,
    params: &panzk_voleith::Params,
    probes: &[(panzk_voleith::ro::Digest, ZkPasskeyProof); 2],
    proof: &ZkPasskeyProof,
) -> Option<usize> {
    let target_vole = sys.vole().linked_commitment(stmt, params, &proof.vole).expect("target vole com");
    let target_p2 = proof.p256.phase2.as_ref().map(|p| &p.commit);
    let hits: Vec<usize> = (0..2)
        .filter(|&i| {
            let (probe_vole, probe) = &probes[i];
            let probe_p2 = probe.p256.phase2.as_ref().map(|p| &p.commit);
            *probe_vole == target_vole
                || probe.macs == proof.macs
                || probe.p256.batch_commit == proof.p256.batch_commit
                || probe.p256.psi_commit == proof.p256.psi_commit
                || probe_p2 == target_p2
        })
        .collect();
    match hits.as_slice() {
        [i] => Some(*i),
        _ => None,
    }
}

#[test]
fn zk_passkey_hides_whether_s_is_high_and_supports_arbitrary_origins() {
    let (stmt, pair) = twins();
    let sys = ZkPasskeySystem::new(&stmt).expect("zk passkey system");
    let params = panzk_voleith::Params::qrom_s();

    let mut proofs = Vec::with_capacity(2);
    for (b, a) in pair.iter().enumerate() {
        let t0 = Instant::now();
        let proof = sys.prove(&stmt, a, &params, [0x40 + b as u8; 32]).expect("zk passkey prove");
        let prove_s = t0.elapsed().as_secs_f64();

        let t1 = Instant::now();
        sys.verify(&stmt, &params, &proof).expect("zk passkey verify");
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

        let sz = proof.size_breakdown(&sys, &stmt, &params).expect("size");
        assert!(
            sz.total_bytes < 500_000,
            "ZK passkey proof on {} must be strictly below 500,000 B, got {} B",
            params.name,
            sz.total_bytes
        );
        eprintln!(
            "[zk-passkey twin={b} high_s={}] prove={prove_s:.2}s verify={verify_ms:.1}ms vole={}B p256={}B mac={}B total={}B ({:.1} KiB)",
            high(&a.sig_s),
            sz.vole_bytes,
            sz.p256_bytes,
            sz.mac_bytes,
            sz.total_bytes,
            sz.total_bytes as f64 / 1024.0
        );
        proofs.push(proof);
    }

    // Twin distinguisher advantage = 0 on BOTH twins (`b = 0` low-s and `b = 1` high-s): fresh
    // probe commitments, WHIR roots, and revealed MACs are completely randomized across runs.
    let probes: [(panzk_voleith::ro::Digest, ZkPasskeyProof); 2] = core::array::from_fn(|i| {
        let p = sys.prove(&stmt, &pair[i], &params, [0x90 + i as u8; 32]).expect("probe prove");
        let com = sys.vole().linked_commitment(&stmt, &params, &p.vole).expect("probe vole com");
        (com, p)
    });
    assert_eq!(
        commitment_replay_distinguisher(&sys, &stmt, &params, &probes, &proofs[0]),
        None,
        "distinguisher must not identify low-s twin"
    );
    assert_eq!(
        commitment_replay_distinguisher(&sys, &stmt, &params, &probes, &proofs[1]),
        None,
        "distinguisher must not identify high-s twin"
    );
    assert_ne!(proofs[0].vole.msg1.h_com, proofs[1].vole.msg1.h_com);
    assert_ne!(proofs[0].p256.batch_commit, proofs[1].p256.batch_commit);
    assert_ne!(proofs[0].macs, proofs[1].macs);

    // 0. Canonical full ZkPasskeyProof wire roundtrip and truncation / trailing-byte rejection.
    let full_bytes = proofs[0].to_bytes(&sys, &stmt, &params).expect("encode full ZkPasskeyProof");
    assert_eq!(full_bytes.len(), proofs[0].size_breakdown(&sys, &stmt, &params).unwrap().total_bytes);
    let roundtripped = ZkPasskeyProof::from_bytes(&full_bytes, &sys, &stmt, &params).expect("decode full ZkPasskeyProof");
    sys.verify(&stmt, &params, &roundtripped).expect("verify roundtripped ZkPasskeyProof");
    assert!(ZkPasskeyProof::from_bytes(&full_bytes[..full_bytes.len() - 1], &sys, &stmt, &params).is_err());
    assert!(ZkPasskeyProof::from_bytes(&full_bytes[..64], &sys, &stmt, &params).is_err());
    let mut trailing = full_bytes;
    trailing.push(0);
    assert!(ZkPasskeyProof::from_bytes(&trailing, &sys, &stmt, &params).is_err());

    // 1. Tampering with any revealed MAC bit fails.
    let mut bad_mac = proofs[0].clone();
    bad_mac.macs[0] ^= 1;
    assert!(sys.verify(&stmt, &params, &bad_mac).is_err(), "tampered MAC must be rejected");

    let encoded = proofs[0].p256.to_bytes();
    let mut decoded = proofs[0].clone();
    decoded.p256 = dsig_piop::ZkPiopProof::from_bytes(&encoded).expect("decode joint opening");
    sys.verify(&stmt, &params, &decoded).expect("verify decoded proof");
    let dsig_piop::zk::WhirOpenings::Ring71Tail(whir) = &mut decoded.p256.whir else {
        panic!("expected WHIR-R0 + Ring71 tail opening")
    };
    assert!(!whir.opening0[2].base.is_empty(), "authenticated phase-two queries");
    whir.opening0[2].base.clear();
    assert!(sys.verify(&stmt, &params, &decoded).is_err(), "missing phase-two opening");
    let mut bad_pow = proofs[0].clone();
    let dsig_piop::zk::WhirOpenings::Ring71Tail(w_pow) = &mut bad_pow.p256.whir else { unreachable!() };
    w_pow.pow_nonce ^= 1;
    assert!(sys.verify(&stmt, &params, &bad_pow).is_err(), "tampered PoW nonce must be rejected");
    let mut bad_tail = proofs[0].clone();
    let dsig_piop::zk::WhirOpenings::Ring71Tail(w_tail) = &mut bad_tail.p256.whir else { unreachable!() };
    w_tail.akita_proof.sumcheck_final += dsig_field::Ext5::ONE;
    assert!(sys.verify(&stmt, &params, &bad_tail).is_err(), "tampered Ring71 tail claim must be rejected");
    let mut substituted = proofs[0].clone();
    substituted.p256.phase2 = proofs[1].p256.phase2.clone();
    assert!(sys.verify(&stmt, &params, &substituted).is_err(), "substituted phase-two commitment");

    // 1b. Legacy split-batch `batch_rem_commit` dual-encoding malleability is rejected on linked P-256.
    let mut legacy_rem = proofs[0].clone();
    legacy_rem.p256.batch_rem_commit = Some(proofs[0].p256.batch_commit);
    assert!(
        matches!(
            sys.verify(&stmt, &params, &legacy_rem),
            Err(panzk_passkey::PasskeyError::Rejected { ref reason, .. }) if reason.contains("Shape")
        ),
        "split-batch remainder commitment must be rejected on linked P-256"
    );

    // 1c. Tampered evaluation-collapse claims on `ec` or `fin+key` are rejected.
    let mut bad_ec = proofs[0].clone();
    bad_ec.p256.unified.as_mut().expect("unified").ec_collapse.outer_main.factor_evals[0] += dsig_field::Ext5::ONE;
    assert!(sys.verify(&stmt, &params, &bad_ec).is_err(), "tampered ec outer collapse must be rejected");
    let mut bad_ec_inner = proofs[0].clone();
    bad_ec_inner.p256.unified.as_mut().expect("unified").ec_collapse.inner_lo.final_val += dsig_field::Ext5::ONE;
    assert!(sys.verify(&stmt, &params, &bad_ec_inner).is_err(), "tampered ec inner collapse must be rejected");
    let mut bad_fk = proofs[0].clone();
    bad_fk.p256.unified.as_mut().expect("unified").fk_collapse.total_sum += dsig_field::Ext5::ONE;
    assert!(sys.verify(&stmt, &params, &bad_fk).is_err(), "tampered fk collapse must be rejected");

    // 2. Splicing VOLE half of proof 0 with P-256 half of proof 1 fails.
    let spliced = ZkPasskeyProof {
        vole: proofs[0].vole.clone(),
        p256: proofs[1].p256.clone(),
        macs: proofs[1].macs,
    };
    assert!(sys.verify(&stmt, &params, &spliced).is_err(), "spliced proof halves must be rejected");

    // 3. Wrong statement (key_commitment or origin) fails.
    let mut bad_stmt = stmt.clone();
    bad_stmt.key_commitment[0] ^= 1;
    assert!(sys.verify(&bad_stmt, &params, &proofs[0]).is_err(), "wrong key_commitment must be rejected");
    let mut bad_origin = stmt.clone();
    bad_origin.origin = "https://evil.example".to_string();
    assert!(sys.verify(&bad_origin, &params, &proofs[0]).is_err(), "wrong origin must be rejected");

    // 4. Arbitrary WebAuthn origin and non-132/non-241 clientDataJSON length works end-to-end.
    let (custom_stmt, custom_a) = custom_origin_assertion("https://custom-passkey-origin.example.org", "custom-passkey-origin.example.org");
    let custom_sys = ZkPasskeySystem::new(&custom_stmt).expect("dynamic system for arbitrary origin");
    let custom_proof = custom_sys.prove(&custom_stmt, &custom_a, &params, [0x77; 32]).expect("prove custom origin");
    custom_sys.verify(&custom_stmt, &params, &custom_proof).expect("verify custom origin");
    let custom_sz = custom_proof.size_breakdown(&custom_sys, &custom_stmt, &params).expect("custom size");
    eprintln!(
        "[zk-passkey custom origin={} cdj_len={}] vole={}B p256={}B mac={}B total={}B ({:.1} KiB) verified cleanly!",
        custom_stmt.origin,
        custom_stmt.cdj_len,
        custom_sz.vole_bytes,
        custom_sz.p256_bytes,
        custom_sz.mac_bytes,
        custom_sz.total_bytes,
        custom_sz.total_bytes as f64 / 1024.0
    );
}
