// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Re-exports the single authoritative `#![no_std]` + `alloc` RFC 8032 strict Ed25519 verifier
//! and X25519 primitives from `hfhss-wire`.

pub use hfhss_wire::ed25519_strict::{
    ed25519_is_on_curve, ed25519_keypair_from_seed, ed25519_pk_to_montgomery, ed25519_sign,
    scalar_is_canonical, strict_point, verify_ed25519_strict, x25519_mul, x25519_public_key,
};
