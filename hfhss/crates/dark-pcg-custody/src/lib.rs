// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pairwise secret correlation generation and revocable custody for three custodians.
//!
//! - [`ole`]: pairwise post-quantum RLWE 1-out-of-2 base OT, forward-ratcheted IKNP OT extension,
//!   `B61Ext5` COPEe authentication, and 3-of-3 `F_p61` Beaver multiplication.
//! - [`silent_pcg`]: replicated (CNF) direct-stream `TurboSHAKE256` expansion keyed by depth-20
//!   GGM puncturable PRFs (`O(len)` work, 256-bit security, arbitrary vector length, no dealer).
//! - [`verifiable_unlearn`]: 3-of-3 additive secret-shared plastic fast-weight memory with
//!   independent custodian `B61Ext5` MAC keys, compact rank-1 `(U_e, V_e)` episode custody,
//!   authenticated query scores, per-episode gradient receipts, and 2-corrupt-unrecoverable
//!   counterfactual erasure receipts.

#[cfg(feature = "bonsai")]
pub mod bonsai_keys;
pub mod dcbor;
pub mod entropy;
pub mod field;
pub mod ggm;
pub mod ole;
pub mod silent_pcg;
pub mod turboshake;
pub mod verifiable_unlearn;
pub mod wire;
