// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `#![no_std]` cryptographic primitives, deterministic wire codecs, and zero-alloc
//! account layouts for `dreggference` -- zero Solana dependencies.
//!
//! When compiled with `default-features = false`, this crate is strictly zero-allocator
//! (`no_std`, no `extern crate alloc`), providing `fp`, `keccak`, `ring71`, and `outer_lab`
//! directly to zero-allocator Pinocchio SBF programs (`dreggference-batch-sumcheck`, etc.).
//!
//! Enabling the default `alloc` feature (or `std`) adds `codec`, `ed25519_strict`, `erasure`,
//! `pouw`, and `protocol`.

#![cfg_attr(not(feature = "std"), no_std)]
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

#[cfg(feature = "alloc")]
extern crate alloc;

pub use hfhss_wire::col_dispute;
pub mod fp;
pub mod keccak;
pub mod outer_lab;
pub mod ring71;

#[cfg(feature = "alloc")]
pub mod channel;
#[cfg(feature = "alloc")]
pub mod codec;
#[cfg(feature = "alloc")]
pub mod ed25519_strict;
#[cfg(feature = "alloc")]
pub mod erasure;
#[cfg(feature = "alloc")]
pub mod pouw;
#[cfg(feature = "alloc")]
pub mod protocol;
#[cfg(feature = "alloc")]
pub mod shielded_fba;
