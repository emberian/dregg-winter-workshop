// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pairwise secret correlation generation and revocable custody for three custodians.
//!
//! - [`silent_pcg`]: replicated (CNF) direct-stream `TurboSHAKE256` expansion keyed by depth-20
//!   GGM puncturable PRFs (`O(len)` work, 256-bit security, arbitrary vector length, no dealer).
//! - [`verifiable_unlearn`]: secret-shared plastic fast-weight memory with compact rank-1 `(U_e, V_e)`
//!   episode custody, authenticated query scores, per-episode gradient receipts, and fully verified
//!   counterfactual erasure receipts.

#[cfg(feature = "bonsai")]
pub mod bonsai_keys;
pub mod dcbor;
pub mod entropy;
pub mod field;
pub mod ggm;
pub mod silent_pcg;
pub mod turboshake;
pub mod verifiable_unlearn;
pub mod wire;
