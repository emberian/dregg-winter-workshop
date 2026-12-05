//! The browser entry points, natively: real ES256 signatures over WebAuthn-shaped assertions whose
//! `clientDataJSON` runs from the size of a localhost Chrome assertion up to the 512-byte bound,
//! proved and verified through the same packed requests the page sends.

use p256::ecdsa::{Signature, SigningKey, signature::hazmat::PrehashSigner};
use panzk_passkey_wasm::{prove, register, verify};
use sha2::{Digest, Sha256};

fn pack(fields: &[&[u8]]) -> Vec<u8> {
    fields.iter().flat_map(|f| (f.len() as u32).to_le_bytes().into_iter().chain(f.iter().copied())).collect()
}

fn b64url(bytes: &[u8]) -> String {
    const A: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
    let mut out = String::new();
    for c in bytes.chunks(3) {
        let n = c.iter().enumerate().fold(0u32, |a, (i, &b)| a | ((b as u32) << (16 - 8 * i)));
        (0..=c.len()).for_each(|i| out.push(A[((n >> (18 - 6 * i)) & 63) as usize] as char));
    }
    out
}

struct Fixture {
    xy: [u8; 64],
    blind: [u8; 32],
    commitment: [u8; 32],
    challenge: [u8; 32],
    rp_id: &'static str,
    origin: String,
    auth_data: Vec<u8>,
    cdj: Vec<u8>,
    der: Vec<u8>,
}

/// An assertion whose `clientDataJSON` is exactly `cdj_len` bytes, padded by a longer origin and,
/// when `android` is set, closed with an `androidPackageName` member as real Android assertions are.
fn fixture(cdj_len: usize, android: bool) -> Fixture {
    let key = SigningKey::from_slice(&[7u8; 32]).unwrap();
    let point = key.verifying_key().to_sec1_point(false);
    let xy: [u8; 64] = point.as_bytes()[1..].try_into().unwrap();
    let blind = [9u8; 32];
    let challenge = [0x5a; 32];
    let tail = if android { ",\"androidPackageName\":\"com.example.app\"}" } else { "}" };
    let build = |origin: &str| {
        format!(
            "{{\"type\":\"webauthn.get\",\"challenge\":\"{}\",\"origin\":\"{origin}\",\"crossOrigin\":false{tail}",
            b64url(&challenge)
        )
    };
    let base = build("https://example.com").len();
    let origin = format!("https://{}example.com", "a".repeat(cdj_len - base));
    let cdj = build(&origin).into_bytes();
    assert_eq!(cdj.len(), cdj_len);
    let rp_id = "example.com";
    let mut auth_data = Sha256::digest(rp_id).to_vec();
    auth_data.extend_from_slice(&[0x05, 0, 0, 0, 1]);
    let msg = Sha256::digest([auth_data.as_slice(), &Sha256::digest(&cdj)].concat());
    let sig: Signature = key.sign_prehash(&msg).unwrap();
    let reg = register(&pack(&[&xy[..32], &xy[32..], &blind])).unwrap();
    Fixture {
        xy,
        blind,
        commitment: reg[77..].try_into().unwrap(),
        challenge,
        rp_id,
        origin,
        auth_data,
        cdj,
        der: sig.to_der().as_bytes().to_vec(),
    }
}

fn prove_req(f: &Fixture, tier: u8) -> Vec<u8> {
    pack(&[
        &[tier], f.rp_id.as_bytes(), f.origin.as_bytes(), &f.challenge, &f.xy, &f.auth_data, &f.cdj, &f.der,
        &[3u8; 32], &f.blind, &[0], &0u32.to_le_bytes(),
    ])
}

fn verify_req(f: &Fixture, tier: u8, challenge: &[u8], proof: &[u8]) -> Vec<u8> {
    pack(&[
        &[tier], f.rp_id.as_bytes(), f.origin.as_bytes(), challenge, &f.commitment, &[0], &0u32.to_le_bytes(),
        &(f.cdj.len() as u32).to_le_bytes(), proof,
    ])
}

fn round_trip(cdj_len: usize, android: bool, tier: u8) {
    let f = fixture(cdj_len, android);
    let proof = prove(&prove_req(&f, tier)).unwrap_or_else(|e| panic!("cdj {cdj_len}: {e}"));
    assert_eq!(verify(&verify_req(&f, tier, &f.challenge, &proof)).unwrap(), Ok(()), "cdj {cdj_len}");
    let mut bad = proof.clone();
    bad[proof.len() / 2] ^= 1;
    assert!(verify(&verify_req(&f, tier, &f.challenge, &bad)).unwrap().is_err(), "a flipped proof bit verifies");
    let mut other = f.challenge;
    other[0] ^= 1;
    assert!(verify(&verify_req(&f, tier, &other, &proof)).unwrap().is_err(), "a flipped challenge verifies");
}

#[test]
fn chrome_sized_assertion_everyday80() {
    round_trip(195, false, 0);
}

#[test]
fn android_sized_assertion_above_the_old_256_byte_bound() {
    round_trip(300, true, 0);
}

#[test]
fn cdj_at_the_512_byte_bound_everyday80() {
    round_trip(512, false, 0);
}

#[test]
fn cdj_450_bytes_standard128() {
    round_trip(450, true, 1);
}

#[test]
fn cdj_over_512_bytes_is_refused() {
    let f = fixture(513, false);
    assert!(prove(&prove_req(&f, 0)).is_err());
}
