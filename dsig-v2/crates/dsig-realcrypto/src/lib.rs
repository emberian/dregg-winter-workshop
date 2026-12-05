//! `dsig-realcrypto`: the four deployed primitives a `dsig` statement most often has to speak
//! about, implemented from their standards with no external crates.
//!
//! * [`sha256`]: FIPS 180-4 SHA-256 (message schedule and compression), with a per-round trace.
//! * [`aes128_gcm`]: FIPS 197 AES-128 and NIST SP 800-38D GCM (GHASH over `GF(2^128)`).
//! * [`mldsa65`]: FIPS 204 ML-DSA-65 verification (SHAKE via [`dsig_field::keccak`]).
//! * [`p256_ecdsa`]: FIPS 186-5 ECDSA verification over P-256 (`secp256r1`).
//!
//! Each module exposes the computation as an explicit trace of the values a circuit has to
//! constrain, so that witness synthesis and the reference algorithm are the same code.

#![deny(warnings)]

pub mod aes128_gcm;
pub mod aes128_gcm_circuit;
pub mod mldsa65;
pub mod mldsa65_circuit;
pub mod mldsa65_residue_circuit;
pub mod p256_ecdsa;
pub mod p256_ecdsa_circuit;
pub mod p256_link;
pub mod pinned;
pub mod proof_size;
pub mod sha256;
pub mod sha256_circuit;

/// Decode a hex string (test-vector convenience). Panics on malformed input.
pub fn hex(s: &str) -> Vec<u8> {
    let s: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    assert!(s.len().is_multiple_of(2), "odd hex length");
    let nib = |c: u8| match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        b'A'..=b'F' => c - b'A' + 10,
        _ => panic!("bad hex digit"),
    };
    s.chunks(2).map(|p| (nib(p[0]) << 4) | nib(p[1])).collect()
}
