//! Twist: a read/write memory argument (Setty and Thaler, "Twist and Shout", ePrint 2025/105)
//! over `GF(2)` bit columns with challenges in [`dsig_binfield::BinExt`].
//!
//! A trace of `T` cycles on a memory of `K` 64-bit cells reads one cell and then writes one cell
//! per cycle. The prover holds bit columns for the addresses (as `d` digits, one-hot when a
//! digit is wider than one bit), the read values, the written values and the per-cycle
//! increments; [`prove`] and [`verify`] reduce "every read returns the last value written, on
//! the given initial memory" to multilinear evaluation claims on those columns
//! ([`ColumnClaim`]), which the caller opens against its own bit commitment. [`layout`] is a
//! self-contained instantiation on [`dsig_binfield::pcs`].
//!
//! The construction and its soundness argument are in `notes/twist.md`.

#![deny(warnings)]

pub mod layout;
mod params;
mod protocol;
mod sumcheck;
mod witness;
pub mod zk;

pub use params::{ColumnClaim, ColumnId, Init, LANE_VARS, MAX_DIGIT_BITS, TwistError, TwistParams};
pub use protocol::{TwistProof, claim_holds, prove, verify};
pub use witness::{Cycle, Op, TwistWitness};
pub use zk::{ZkTwistProof, ZkWitness, mask_degrees, prove_zk, verify_zk, zk_claim_holds};

#[cfg(test)]
mod reference;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod zk_tests;
