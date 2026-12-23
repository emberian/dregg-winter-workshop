// SPDX-License-Identifier: AGPL-3.0-or-later
//! The prover of the last proof before Solana, for its thin thread: a run `V[i+2] = V[i+1] V[i] + c` of products of `GF(2^192)`.
//!
//! What is proved, the order of the transcript and the layout of the proof are Lean's: the statement and its arithmetic in
//! `Dsig.LastProof.{Arith, Table}`, the opening in `SolanaLift.LastProof.Plan`, and the check in `SolanaLift.LastProof.Verifier`, which
//! writes the program that runs on Solana. This crate reads a plan's file and has no check of its own.

pub mod field;
pub mod prover;
pub mod run;
