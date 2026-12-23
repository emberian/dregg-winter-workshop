// SPDX-License-Identifier: AGPL-3.0-or-later
//! The prover of the last proof before Solana, over a 31-bit prime field: that every row of a circuit of `GF(2^192)` gates holds.
//!
//! What is proved, the order of the transcript and the layout of the proof are Lean's: the statement and its arithmetic in
//! `Dsig.LastProof`, the opening in `SolanaLift.LastProof.Plan`, and the check in `SolanaLift.LastProof.{Verifier, Wired}`, which write
//! a circuit's program for Solana. This crate reads a plan's file and has no check of its own.

pub mod circuit;
pub mod code;
pub mod field;
pub mod hash;
pub mod hashed;
pub mod hashing;
pub mod lanes;
pub mod prover;
#[cfg(target_arch = "x86_64")]
mod sha;
pub mod wired;
