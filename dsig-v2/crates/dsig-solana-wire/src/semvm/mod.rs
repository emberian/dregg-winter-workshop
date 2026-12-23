// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proofs of the `SemVm` checked on L1, for batches of any length.
//!
//! [`machine`] is the program's side. [`key`] makes the key of a form of batch from the verifier Lean emits for it.

#[cfg(feature = "std")]
pub mod graph;
#[cfg(feature = "std")]
pub mod key;
pub mod last_proof;
pub mod machine;
pub mod pieces;
pub mod settle;
