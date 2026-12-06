// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Byte-level strict RFC 8032 Ed448 and RFC 7748 X448 helpers over the authoritative
//! `dregg_id::{ed448, x448}` implementations (`57 B` seeds and public keys, `114 B` signatures,
//! `56 B` X448 keys).
//!
//! Strict verification rejects `S >= L`, non-canonical point encodings, and small-order `A` / `R`.

pub use dregg_id::ed448::{
    Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SECRET_KEY_LEN,
    SIGNATURE_LEN,
};
pub use dregg_id::x448::{X448Public, X448Secret, X448_LEN};
pub use dregg_id::IdError;

/// True iff `pk` is a canonical Ed448 point encoding outside the 4-torsion subgroup.
pub fn ed448_is_valid_pk(pk: &[u8; PUBLIC_KEY_LEN]) -> bool {
    Ed448VerifyingKey::from_bytes(*pk).is_ok()
}

/// Derive the canonical 57-byte Ed448 public key of a 57-byte seed.
pub fn ed448_pubkey_from_seed(seed: &[u8; SECRET_KEY_LEN]) -> [u8; PUBLIC_KEY_LEN] {
    Ed448SigningKey::from_seed(*seed).verifying_key().0
}

/// Deterministic RFC 8032 Ed448 signature (empty context) over `msg`.
pub fn ed448_sign(seed: &[u8; SECRET_KEY_LEN], msg: &[u8]) -> [u8; SIGNATURE_LEN] {
    Ed448SigningKey::from_seed(*seed).sign(msg).0
}

/// Deterministic RFC 8032 Ed448 signature under an explicit context (`context.len() <= 255`).
pub fn ed448_sign_ctx(
    seed: &[u8; SECRET_KEY_LEN],
    context: &[u8],
    msg: &[u8],
) -> Result<[u8; SIGNATURE_LEN], IdError> {
    Ed448SigningKey::from_seed(*seed)
        .sign_ctx(context, msg)
        .map(|s| s.0)
}

/// Strict Ed448 verification (empty context).
pub fn verify_ed448_strict(
    pk: &[u8; PUBLIC_KEY_LEN],
    msg: &[u8],
    sig: &[u8; SIGNATURE_LEN],
) -> Result<(), IdError> {
    Ed448VerifyingKey(*pk).verify_strict(msg, &Ed448Signature(*sig))
}

/// Strict Ed448 verification under an explicit context.
pub fn verify_ed448_ctx_strict(
    pk: &[u8; PUBLIC_KEY_LEN],
    context: &[u8],
    msg: &[u8],
    sig: &[u8; SIGNATURE_LEN],
) -> Result<(), IdError> {
    Ed448VerifyingKey(*pk).verify_ctx_strict(context, msg, &Ed448Signature(*sig))
}

/// RFC 7748 X448 public key `X448(secret, 5)`.
pub fn x448_public_key(secret: &[u8; X448_LEN]) -> [u8; X448_LEN] {
    X448Secret::from_bytes(*secret).public_key().0
}

/// RFC 7748 X448 shared secret, `None` on the all-zero low-order output.
pub fn x448_mul(secret: &[u8; X448_LEN], u: &[u8; X448_LEN]) -> Option<[u8; X448_LEN]> {
    X448Secret::from_bytes(*secret)
        .diffie_hellman(&X448Public(*u))
        .ok()
}
