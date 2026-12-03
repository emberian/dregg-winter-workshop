//! The channel signer and vault behind one `prf` output, against independent vectors.

use panzk_passkey_wasm::chan::{delegation_challenge, hkdf32, state_message, verify_state, Session};
use sha2::{Digest, Sha256};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

#[test]
fn hkdf_matches_rfc5869_case_1() {
    let ikm = [0x0bu8; 22];
    let salt = unhex("000102030405060708090a0b0c");
    let info = unhex("f0f1f2f3f4f5f6f7f8f9");
    assert_eq!(
        hkdf32(&salt, &ikm, &info).to_vec(),
        unhex("3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf")
    );
}

#[test]
fn state_signature_matches_an_independent_ed25519_implementation() {
    // Key, channel and state as in the `dreggference-node` keygate test; the signature was made
    // by Python `cryptography`, not by this crate.
    let s = Session::new(1, [0x44; 32]);
    assert_eq!(s.public().to_vec(), unhex("d759793bbc13a2819a827c76adb6fba8a49aee007f49f2d0992d99b825ad2c48"));
    let (msg, sig) = s.sign_state(&[0xC4; 32], 1, 500, &[0xAA; 32], &[0xBB; 32]);
    assert_eq!(msg.len(), 127);
    assert_eq!(&msg[..15], b"DRGCHN/STATE/v1");
    assert_eq!(
        sig.to_vec(),
        unhex("f6ba57eb361d5d5eaf28e3d883c46bf30ff29c8ce117cdcb309cceaa5ad3951620d33327df951ffc473dc2a59fb9da2b86c0f78d0a1955ca791d07a77147bf04")
    );
    assert!(verify_state(&s.public(), &msg, &sig));
    let mut bad = msg;
    bad[60] ^= 1;
    assert!(!verify_state(&s.public(), &bad, &sig));
    assert_eq!(msg, state_message(&[0xC4; 32], 1, 500, &[0xAA; 32], &[0xBB; 32]));
}

#[test]
fn delegation_challenge_is_the_documented_hash() {
    let pk = [9u8; 32];
    let mut h = Sha256::new();
    h.update(b"DRGCHN/PASSKEY-DELEGATE/v1");
    h.update(pk);
    h.update(7u64.to_le_bytes());
    assert_eq!(delegation_challenge(&pk, 7).to_vec(), h.finalize().to_vec());
    assert_ne!(delegation_challenge(&pk, 7), delegation_challenge(&pk, 8));
}

#[test]
fn one_prf_opens_the_vault_and_recovers_the_channel_key() {
    let prf = [0x5A; 32];
    let mut s = Session::new(3, [0x11; 32]);
    assert!(s.vault_seal([0; 12], b"", b"x").is_none(), "locked before the tap");
    let wrapped = s.open(&prf, [7; 12]);
    assert_eq!(wrapped.len(), 12 + 32 + 16);

    let blob = s.vault_seal([1; 12], b"episode:1", b"user prefers short answers").unwrap();
    assert_eq!(s.vault_open(b"episode:1", &blob).unwrap(), b"user prefers short answers");
    assert!(s.vault_open(b"episode:2", &blob).is_none(), "aad is authenticated");
    let mut flipped = blob.clone();
    *flipped.last_mut().unwrap() ^= 1;
    assert!(s.vault_open(b"episode:1", &flipped).is_none());

    // A later tap with the same prf recovers the same channel key and the same vault.
    let again = Session::restore(&prf, 3, &s.public(), &wrapped).unwrap();
    assert_eq!(again.public(), s.public());
    assert_eq!(again.vault_open(b"episode:1", &blob).unwrap(), b"user prefers short answers");
    // Another prf, epoch or public key does not.
    assert!(Session::restore(&[0x5B; 32], 3, &s.public(), &wrapped).is_none());
    assert!(Session::restore(&prf, 4, &s.public(), &wrapped).is_none());
    assert!(Session::restore(&prf, 3, &[0; 32], &wrapped).is_none());
}
