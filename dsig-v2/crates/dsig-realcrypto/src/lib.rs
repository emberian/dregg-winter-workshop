//! `dsig-realcrypto`: deployed cryptographic primitives implemented from their standards.
//!
//! * [`mlkem768`] and [`mlkem1024`]: FIPS 203 ML-KEM-768 and ML-KEM-1024 (the CNSA 2.0 KEM), two
//!   parameterisations of one constant-time core ([`mlkem`]) with a full-length, fault-hardened FO
//!   ciphertext comparison. Available without `std` for identity and transport crates. Not built
//!   for SBF (`target_os = "solana"`): no on-chain program decapsulates, and the lattice routines
//!   need stack frames above the SBF limit.
//! * [`sha256`]: FIPS 180-4 SHA-256 (message schedule and compression), with a per-round trace.
//! * [`aes128_gcm`]: FIPS 197 AES-128 and NIST SP 800-38D GCM (GHASH over `GF(2^128)`).
//! * [`mldsa65`]: FIPS 204 ML-DSA-65 verification (SHAKE via [`dsig_field::keccak`]).
//! * [`mldsa65_dovetail`]: a batch of ML-DSA-65 verifications in one `OuterLab71` bit commitment
//!   and one opening (Keccak GKR + Dovetail lift + integer linear identities).
//! * [`p256_ecdsa`]: FIPS 186-5 ECDSA verification over P-256 (`secp256r1`).
//! * [`mlkem_diversified`]: many unlinkable ML-KEM-1024 addresses of one wallet.
//! * [`pq_multikey_fmd`]: experimental split-key fuzzy payment detection (off chain, with allocation).
//! * [`sha256_circuit`], [`aes128_gcm_circuit`], [`mldsa65_circuit`], [`mldsa65_residue_circuit`]
//!   and [`p256_ecdsa_circuit`]: witnesses for the Lean-emitted descriptors of [`pinned`].
//!
//! The circuit witness modules require the default `std` feature. The KEM remains available under
//! `default-features = false, features = ["alloc"]`, with OS randomness gated on `std`.

#![cfg_attr(not(feature = "std"), no_std)]
#![deny(warnings)]

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "std")]
pub mod aes128_gcm;
#[cfg(feature = "std")]
pub mod aes128_gcm_circuit;
#[cfg(feature = "std")]
pub mod mldsa65;
#[cfg(feature = "std")]
pub mod mldsa65_circuit;
#[cfg(feature = "std")]
pub mod mldsa65_dovetail;
#[cfg(feature = "std")]
pub mod mldsa65_link;
#[cfg(feature = "std")]
pub mod mldsa65_residue_circuit;
#[cfg(not(target_os = "solana"))]
pub mod mlkem;
#[cfg(not(target_os = "solana"))]
pub mod mlkem1024;
#[cfg(not(target_os = "solana"))]
pub mod mlkem768;
#[cfg(not(target_os = "solana"))]
pub mod mlkem_diversified;
#[cfg(feature = "std")]
pub mod p256_ecdsa;
#[cfg(feature = "std")]
pub mod p256_ecdsa_circuit;
#[cfg(feature = "std")]
pub mod pinned;
#[cfg(all(feature = "alloc", not(target_os = "solana")))]
pub mod pq_multikey_fmd;
#[cfg(feature = "std")]
pub mod sha256;
#[cfg(feature = "std")]
pub mod sha256_circuit;

/// Decode a hex string (test-vector convenience). Panics on malformed input.
#[cfg(feature = "std")]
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
