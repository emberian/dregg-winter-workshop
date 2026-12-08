// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Authoritative `#![no_std]` cryptographic wire primitives, codecs, and verifiers shared
//! across `hfhss`, `dreggference` Solana SBF programs, and `wasm32-unknown-unknown` browser
//! verifiers.
//!
//! ## Feature Ladder
//! - `default-features = false`: strictly zero-allocator (`#![no_std]`, no `alloc`), suitable for
//!   `pinocchio::no_allocator!()` Solana SBF programs (`barrett`, `keccak`, `fp61`, `col_dispute`).
//! - `alloc`: adds `ed448_strict` (over `dregg-id`), `erasure` (`N`-custodian Ed448 `ErasureReceipt`), `pouw`
//!   (`PTQ1_0` admissibility, Kronecker unfolding, `DPWT`, deterministic CBOR v2, `settle_q5_lift`),
//!   and `zc` (Zero-Custodian constant-term RLWE core & dual white-box settlement).
//! - `std` (default): adds `std::error::Error` / `std::io::Error` bridges.
//! - `wasm`: exports the compact C-ABI surface for `wasm32-unknown-unknown`.

#![cfg_attr(not(feature = "std"), no_std)]
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

#[cfg(feature = "alloc")]
extern crate alloc;

pub mod barrett;
pub mod col_dispute;
pub mod fp61;
pub mod keccak;

#[cfg(feature = "alloc")]
pub mod ed448_strict;
#[cfg(feature = "alloc")]
pub mod erasure;
#[cfg(feature = "alloc")]
pub mod pouw;
#[cfg(feature = "alloc")]
pub mod zc;

#[cfg(feature = "alloc")]
pub use dsig_field::field::invert_square_matrix;

#[cfg(feature = "wasm")]
pub mod wasm_api;
