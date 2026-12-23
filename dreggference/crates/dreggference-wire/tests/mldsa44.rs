// SPDX-License-Identifier: AGPL-3.0-or-later
//! The zero-alloc `ML-DSA-44` verifier against `dsig-mldsa` (which passes the NIST ACVP vectors), and the
//! shared known-answer file that the C++ signer in `dark-pouw/dpw-mldsa44.cpp` is checked against.

use dreggference_wire::mldsa44::{
    derive_mldsa44_seed, mldsa44_verify, Mldsa44Cursor, MLDSA44_CURSOR_LEN, MLDSA44_PK_LEN,
    MLDSA44_SIG_LEN, WORKER_MLDSA44_SEED_DOMAIN,
};
use dsig_mldsa::keccak::Shake256;
use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, ml_dsa_verify, MlDsaLevel};

const KAT: &str = include_str!("../../../../dark-pouw/qa/mldsa44-kat.txt");

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0, "odd hex length");
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn shake256_32(data: &[u8]) -> [u8; 32] {
    let mut x = Shake256::new();
    x.absorb(data);
    x.finalize(0x1f);
    let mut out = [0u8; 32];
    x.squeeze(&mut out);
    out
}

fn field<'a>(line: &'a str, key: &str) -> &'a str {
    line.split_whitespace()
        .skip(1)
        .find_map(|kv| kv.strip_prefix(key).and_then(|v| v.strip_prefix('=')))
        .unwrap_or_else(|| panic!("KAT line lacks {key}: {line}"))
}

fn keypair(xi: &[u8]) -> (Vec<u8>, dsig_mldsa::MlDsaSigningKey) {
    ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, xi.try_into().expect("32-byte xi"))
}

/// Messages and contexts of the locally generated `sign` vectors.
fn local_cases() -> Vec<([u8; 32], Vec<u8>, Vec<u8>)> {
    let attest: Vec<u8> = b"DRGCHN/SATTS/v1".iter().copied().chain(0u8..32).collect();
    vec![
        ([0x11; 32], Vec::new(), Vec::new()),
        ([0x22; 32], attest.clone(), b"dreggference/stream-receipt".to_vec()),
        ([0x33; 32], (0..=255u8).cycle().take(300).collect(), vec![0xA5; 255]),
        ([0x44; 32], attest, b"dreggference/stream-receipt".to_vec()),
    ]
}

/// Regenerate the locally generated lines of `dark-pouw/qa/mldsa44-kat.txt`:
/// `cargo test -p dreggference-wire --test mldsa44 -- --ignored --nocapture print_kat`.
#[test]
#[ignore]
fn print_kat() {
    for (xi, msg, ctx) in local_cases() {
        let (pk, sk) = keypair(&xi);
        let sig = ml_dsa_sign_deterministic(&sk, &msg, &ctx).expect("sign");
        println!(
            "sign xi={} msg={} ctx={} pk_shake256={} sig_shake256={}",
            hex(&xi),
            hex(&msg),
            hex(&ctx),
            hex(&shake256_32(&pk)),
            hex(&shake256_32(&sig))
        );
    }
    let seed: Vec<u8> = (0..57u8).collect();
    let xi = derive_mldsa44_seed(WORKER_MLDSA44_SEED_DOMAIN, &seed);
    let (pk, _) = keypair(&xi);
    println!(
        "derive domain={} seed={} xi={} pk_shake256={}",
        hex(WORKER_MLDSA44_SEED_DOMAIN),
        hex(&seed),
        hex(&xi),
        hex(&shake256_32(&pk))
    );
}

#[test]
fn kat_file_matches_dsig_mldsa_and_zero_alloc_verifier() {
    let (mut nist, mut local, mut derive) = (0, 0, 0);
    for line in KAT.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let kind = line.split_whitespace().next().unwrap();
        match kind {
            "nist-keygen" => {
                let (pk, _) = keypair(&unhex(field(line, "xi")));
                assert_eq!(hex(&shake256_32(&pk)), field(line, "pk_shake256"), "{line}");
                nist += 1;
            }
            "nist-sign" | "sign" => {
                let (pk, sk) = keypair(&unhex(field(line, "xi")));
                let (msg, ctx) = (unhex(field(line, "msg")), unhex(field(line, "ctx")));
                let sig = ml_dsa_sign_deterministic(&sk, &msg, &ctx).expect("sign");
                assert_eq!(hex(&shake256_32(&sig)), field(line, "sig_shake256"), "{line}");
                if kind == "sign" {
                    assert_eq!(hex(&shake256_32(&pk)), field(line, "pk_shake256"), "{line}");
                    local += 1;
                } else {
                    nist += 1;
                }
                assert!(mldsa44_verify(&pk, &msg, &ctx, &sig), "{line}");
            }
            "derive" => {
                let xi = derive_mldsa44_seed(&unhex(field(line, "domain")), &unhex(field(line, "seed")));
                assert_eq!(hex(&xi), field(line, "xi"));
                let (pk, _) = keypair(&xi);
                assert_eq!(hex(&shake256_32(&pk)), field(line, "pk_shake256"));
                derive += 1;
            }
            other => panic!("unknown KAT line kind {other}"),
        }
    }
    assert_eq!((nist, local, derive), (2, local_cases().len(), 1));
}

fn sample(seed: u8, msg_len: usize) -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
    let (pk, sk) = keypair(&[seed; 32]);
    let msg: Vec<u8> = (0..msg_len).map(|i| (i as u8).wrapping_mul(seed)).collect();
    let ctx = b"dreggference/stream-receipt".to_vec();
    let sig = ml_dsa_sign_deterministic(&sk, &msg, &ctx).expect("sign");
    (pk, msg, ctx, sig)
}

#[test]
fn verifier_agrees_with_dsig_mldsa_on_honest_and_tampered_inputs() {
    for seed in [1u8, 7, 200] {
        let (pk, msg, ctx, sig) = sample(seed, 47);
        assert_eq!((pk.len(), sig.len()), (MLDSA44_PK_LEN, MLDSA44_SIG_LEN));
        assert!(mldsa44_verify(&pk, &msg, &ctx, &sig));
        let check = |pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]| {
            let ours = mldsa44_verify(pk, msg, ctx, sig);
            assert_eq!(ours, ml_dsa_verify(MlDsaLevel::MlDsa44, pk, msg, ctx, sig));
            ours
        };
        // c~, every z polynomial, the hint indices and counts, and the padding.
        for at in [0, 31, 32, 600, 1200, 1800, 2335, 2336, 2400, 2415, 2416, 2419] {
            for flip in [0x01u8, 0x80] {
                let mut bad = sig.clone();
                bad[at] ^= flip;
                assert!(!check(&pk, &msg, &ctx, &bad), "sig byte {at} ^ {flip:#x} accepted");
            }
        }
        for at in [0, 31, 32, 700, 1311] {
            let mut bad = pk.clone();
            bad[at] ^= 1;
            assert!(!check(&bad, &msg, &ctx, &sig), "pk byte {at} accepted");
        }
        let mut bad_msg = msg.clone();
        bad_msg[46] ^= 1;
        assert!(!check(&pk, &bad_msg, &ctx, &sig));
        assert!(!check(&pk, &msg, b"dreggference/stream-receipT", &sig));
        assert!(!check(&pk, &msg, &ctx, &sig[..MLDSA44_SIG_LEN - 1]));
        assert!(!check(&pk[..MLDSA44_PK_LEN - 1], &msg, &ctx, &sig));
        let (other_pk, ..) = sample(seed.wrapping_add(1), 0);
        assert!(!check(&other_pk, &msg, &ctx, &sig));
    }
}

#[test]
fn cursor_resumes_from_bytes_one_row_per_step() {
    let (pk, msg, ctx, sig) = sample(9, 47);
    let mut bytes = Mldsa44Cursor::begin(&pk, &msg, &ctx, &sig).expect("begin").to_bytes();
    assert_eq!(bytes.len(), MLDSA44_CURSOR_LEN);
    for row in 0..4 {
        let mut cur = Mldsa44Cursor::from_bytes(&bytes).expect("cursor");
        assert_eq!(cur.rows_done(), row);
        assert!(!cur.finish(&sig), "finished early at row {row}");
        cur.step_rows(&pk, &sig, 1);
        bytes = cur.to_bytes();
    }
    let done = Mldsa44Cursor::from_bytes(&bytes).unwrap();
    assert!(done.finish(&sig));
    let mut forged = sig.clone();
    forged[0] ^= 1;
    assert!(!done.finish(&forged));
    let mut bad = bytes;
    bad[200] = 136;
    assert!(Mldsa44Cursor::from_bytes(&bad).is_none());
}

#[test]
fn cursor_chunking_splits_match_single_step_and_full_verify() {
    for seed in [3u8, 42, 199] {
        let (pk, msg, ctx, sig) = sample(seed, 47);
        let init = Mldsa44Cursor::begin(&pk, &msg, &ctx, &sig).expect("begin").to_bytes();

        // Single-tx 4-row step reference cursor state.
        let mut ref_cur = Mldsa44Cursor::from_bytes(&init).expect("cursor");
        ref_cur.step_rows(&pk, &sig, 4);
        assert_eq!(ref_cur.rows_done(), 4);
        assert!(ref_cur.finish(&sig));
        let ref_bytes = ref_cur.to_bytes();

        // Every valid chunking schedule (including 2+2 fallback, asymmetric splits, 0 no-ops,
        // and clamped over-steps) must produce bit-identical serialized cursor state.
        for schedule in [
            &[4usize][..],
            &[2, 2][..],
            &[3, 1][..],
            &[1, 3][..],
            &[1, 1, 1, 1][..],
            &[0, 2, 0, 2, 5][..],
        ] {
            let mut bytes = init;
            for &rows in schedule {
                let mut cur = Mldsa44Cursor::from_bytes(&bytes).expect("cursor");
                cur.step_rows(&pk, &sig, rows);
                bytes = cur.to_bytes();
            }
            assert_eq!(bytes, ref_bytes, "schedule {schedule:?} diverged for seed {seed}");
            let done = Mldsa44Cursor::from_bytes(&bytes).unwrap();
            assert_eq!(done.rows_done(), 4);
            assert!(done.finish(&sig));
        }

        // Tampered z coefficient (still within ||z||_inf < gamma1 - beta) rejects on single-step.
        let mut bad_sig = sig.clone();
        bad_sig[32] ^= 1;
        if let Some(mut bad_cur) = Mldsa44Cursor::begin(&pk, &msg, &ctx, &bad_sig) {
            bad_cur.step_rows(&pk, &bad_sig, 4);
            assert!(!bad_cur.finish(&bad_sig));
        }
    }
}
