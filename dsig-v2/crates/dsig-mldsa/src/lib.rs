// SPDX-License-Identifier: AGPL-3.0-or-later
#![no_std]
#![deny(unsafe_code)]
//! FIPS 204 `ML-DSA-44`, `ML-DSA-65` and `ML-DSA-87`: key generation from a 32-byte seed,
//! deterministic signing and verification, in portable Rust with `alloc` and no other dependency
//! (it builds for `wasm32-unknown-unknown`).
//!
//! [`fips204`] is the scheme, [`keccak`] the `SHAKE` and `cSHAKE256` sponges it hashes with (public,
//! for callers that need the same XOF), [`wipe`] the guards that erase secrets on drop.
//! Signing keeps secrets out of branches and memory indices; verification handles public data.

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod ct;
pub mod fips204;
pub mod keccak;
mod ntt;
pub mod wipe;

pub use fips204::{
    MLDSA_D, MLDSA_N, MLDSA_Q, MlDsaLevel, MlDsaParams, MlDsaSigningKey, MlDsaVerifyingKey, Poly256,
    ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, ml_dsa_verify, pk_decode, pk_encode,
    sig_decode, sig_encode,
};
pub use keccak::{Shake128, Shake256};
