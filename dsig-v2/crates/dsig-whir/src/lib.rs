//! Multilinear WHIR (Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586) over `F_p`,
//! `p = 2^61 - 2^54 + 1`, with challenges in `E = F_p[X]/(X^5 - X - 5)`: a polynomial
//! commitment to base-field hypercube tables, opened at points of `E^n`, TurboSHAKE256 Merkle
//! trees with 400-bit (`50 B`) digests, 16-bit proof-of-work query grinding on shipped plans,
//! and honest-verifier zero knowledge on by default ([`zk`]).
//!
//! ```text
//! let params = WhirParams::new(n, true)?;                    // schedule from the calculator
//! let (commitment, state) = commit_os(&params, &evals)?;
//! let proof = open(&params, state, &claims, &mut transcript)?;
//! verify(&params, &commitment, &claims, &proof, &mut transcript)?;
//! ```
//!
//! The security numbers come from [`schedule`]; the regime in force is in
//! `params.schedule.config.regime`.
//!
//! [`lift`] commits to a table as rows and opens it by running the rounds on one combined row:
//! the opening encodes and hashes nothing of the full size.

#![deny(warnings)]

pub mod domain;
pub mod evm;
pub mod fp_zoda;
#[cfg(feature = "vulkan")]
pub mod gpu;
mod lean_arena;
pub mod lift;
pub mod merkle;
pub mod pair;
pub mod params;
pub mod plans;
pub mod proof;
pub mod prover;
pub mod round0;
pub mod schedule;
pub mod stack;
pub mod sumcheck;
pub mod verifier;
pub mod zk;

pub use lean_arena::verify_lean;
pub use lift::{LiftCommitment, LiftParams, LiftProof, LiftState};
pub use params::{SecurityTier, WhirParams};
pub use proof::{Commitment, Opening, RoundProof, WhirError, WhirProof};
pub use merkle::{Keccak256, TurboShake400, WhirHash};
pub use prover::{ProverState, commit, commit_os, commit_owned, commit_with, open};
pub use schedule::{Config, Regime, Schedule, ScheduleError};
pub use stack::{column_vars, stack_columns, stacked_point};
pub use verifier::{
    verify, verify_claims_and_rounds_with_round0, verify_rounds_with_round0,
};
