//! Arithmetic, hashing, Merkle commitments, transcripts, multilinear/sumcheck engines, and
//! canonical dCBOR for `dsig-v2`: the base field `F_p` (`p = 2^61 - 2^54 + 1`), the challenge
//! field `E = F_p[X]/(X^5 - X - 5)`, `Keccak-p[1600]` with Keccak-256 and RFC 9861
//! TurboSHAKE256, 400-bit Steiner/Octopus Merkle trees, Fiat–Shamir transcripts, generic
//! multilinear/sumcheck helpers, randomness, and a persistent worker pool ([`par`]). Zero external
//! deps beyond `libc` on Linux under `std` (thread placement).
//!
//! `#![no_std]`-compatible: with `default-features = false` the crate is zero-allocator
//! (`Fp`, `Ext5`, TurboSHAKE256, [`rng::XofRng`], the fixed-buffer [`Transcript`], and the
//! [`pack`] bitstream reader run on the stack alone, suitable for `pinocchio::no_allocator!()`
//! Solana SBF programs); `alloc` adds the `Vec`-based helpers, `std` (the default) adds threads.

#![cfg_attr(not(feature = "std"), no_std)]
#![deny(warnings)]

#[cfg(feature = "alloc")]
extern crate alloc;

pub mod binmerkle;
#[cfg(feature = "alloc")]
pub mod dcbor;
pub mod drglink;
pub mod duplex;
pub mod ext5;
pub mod field;
pub mod fp;
pub mod keccak;
pub mod laps;
#[cfg(feature = "alloc")]
pub mod libra;
#[cfg(feature = "std")]
pub mod arena;
#[cfg(feature = "std")]
pub mod huge_alloc;
#[cfg(feature = "std")]
pub mod memstat;
#[cfg(feature = "alloc")]
pub mod merkle;
pub mod opcount;
pub mod pack;
pub mod par;
#[cfg(feature = "alloc")]
pub mod tile;
#[cfg(feature = "alloc")]
pub mod poly;
pub mod rng;
#[cfg(feature = "alloc")]
pub mod sumcheck;
pub mod traffic;
pub mod transcript;
pub mod watchdog;

pub use duplex::Duplex;
pub use ext5::Ext5;
pub use field::{Field, FromXof};
pub use fp::Fp;
pub use transcript::{Transcript, WordChannel};
