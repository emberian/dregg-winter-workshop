// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-dependency silent correlation generation and revocable custody for three custodians.
//!
//! - [`silent_pcg`]: replicated (CNF) direct-stream `TurboSHAKE256` expansion keyed by depth-20
//!   GGM puncturable PRFs (`O(len)` work, 256-bit security, arbitrary vector length, no dealer).
//! - [`revocable_custody`]: secret-shared template store with SPDZ-authenticated Beaver dot-product
//!   queries, `revoke_episode` (GGM puncture + zero-share refresh + commit-reveal live-state MAC
//!   check) and a fully transcript-bound `RevocationProof`.
//! - [`verifiable_unlearn`]: secret-shared plastic fast-weight memory with compact rank-1 `(U_e, V_e)`
//!   episode custody, authenticated query scores, per-episode gradient receipts, and fully verified
//!   counterfactual erasure receipts.

#[cfg(feature = "bonsai")]
pub mod bonsai_keys;
pub mod dcbor;
pub mod entropy;
pub mod field;
pub mod ggm;
pub mod ntt;
pub mod revocable_custody;
pub mod silent_pcg;
pub mod turboshake;
pub mod verifiable_unlearn;
pub mod wire;
