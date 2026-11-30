//! What a passkey proof reveals beyond its statement.
//!
//! An ECDSA signature `(r, s)` and its twin `(r, n - s)` both verify, so an assertion and its twin
//! are two witnesses for one statement. A proof that hides its witness gives no way to tell which
//! of the two it was made from. Today's proof does: the spine commits the table with no
//! randomness, so its commitment is a function of the witness, and anyone holding both candidate
//! witnesses recomputes both commitments and compares. Which twin was used is whether `s` is
//! above `n / 2`, a bit of the secret signature.
//!
//! Proving runs (`#[ignore]`) belong on a build box: `cargo test --release -p panzk-passkey --test
//! hiding -- --ignored`.

use dsig_binfield::{BinCommitment, BinTarget, BinTranscript};
use dsig_spine::SpineProver;
use panzk_passkey::artifacts;
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::system::System;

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

/// The commitment the spine prover makes to the table of `a`'s honest run.
fn table_commitment(sys: &System, stmt: &Statement, a: &Assertion) -> BinCommitment {
    let run = sys.run(stmt, a).expect("a run");
    let words = sys.table(&run).expect("a table");
    let mut t = BinTranscript::new(b"distinguisher");
    SpineProver::commit(sys.layout().clone(), words, BinTarget::Qrom128, b"", &mut t).expect("commit").commitment().clone()
}

#[test]
fn the_twin_signature_is_a_second_witness() {
    let (stmt, [lo, hi]) = twins();
    assert!(!high(&lo.sig_s) && high(&hi.sig_s));
    assert_ne!(lo.sig_s, hi.sig_s);
    let sys = artifacts::system(&stmt).expect("an emitted program for this shape");
    let checks = sys.checks(&stmt).expect("checks");
    for a in [&lo, &hi] {
        let run = sys.run(&stmt, a).expect("a run");
        let words = sys.table(&run).expect("a table");
        assert!(sys.wiring_holds(&checks, &words), "both twins satisfy the wiring");
    }
    assert_ne!(table_commitment(&sys, &stmt, &lo), table_commitment(&sys, &stmt, &hi), "the twins' tables differ");
}

/// The distinguisher: given a proof and both twins, which one the proof was made from.
fn which_twin(sys: &System, stmt: &Statement, twins: &[Assertion; 2], proof: &panzk_passkey::system::PasskeyProof) -> Option<usize> {
    let c = &proof.opening.commitment;
    let hits: Vec<usize> = (0..2).filter(|&i| table_commitment(sys, stmt, &twins[i]) == *c).collect();
    match hits.as_slice() {
        [i] => Some(*i),
        _ => None,
    }
}

#[test]
#[ignore = "proving run: build box only"]
fn todays_proof_reveals_whether_s_is_high() {
    let (stmt, pair) = twins();
    let sys = artifacts::system(&stmt).expect("an emitted program for this shape");
    for (b, a) in pair.iter().enumerate() {
        let (proof, _) = sys.prove(&stmt, a, [b as u8 + 7; 32]).expect("prove");
        sys.verify(&stmt, &proof).expect("the proof verifies");
        assert_eq!(which_twin(&sys, &stmt, &pair, &proof), Some(b), "the distinguisher names the twin the proof was made from");
    }
}
