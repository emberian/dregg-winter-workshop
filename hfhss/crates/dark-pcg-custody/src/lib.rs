// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pairwise secret correlation generation and revocable custody for `N`-custodian committees.
//!
//! - [`ole`]: pairwise post-quantum RLWE 1-out-of-2 base OT, forward-ratcheted IKNP OT extension,
//!   `B61Ext5` COPEe authentication, and `N`-of-`N` `F_p61` Beaver multiplication (`2 <= N <= 64`).
//! - [`silent_pcg`]: replicated `(t, N)` CNF/PRSS direct-stream `TurboSHAKE256` expansion keyed by
//!   depth-20 GGM puncturable PRFs (`3 <= N <= 64`, `2t < N`, `O(len)` work, 256-bit security,
//!   arbitrary vector length, no dealer).
//! - [`erasure_attestation`]: `N`-of-`N` additive secret-shared plastic fast-weight memory with
//!   independent custodian `B61Ext5` MAC keys, compact rank-1 `(U_e, V_e)` episode custody,
//!   authenticated query scores, per-episode gradient receipts, and `(N - 1)`-corrupt-unrecoverable
//!   counterfactual `Ed448` erasure receipts.

#[cfg(feature = "bonsai")]
pub mod bonsai_keys;
pub use dsig_field::dcbor;
pub mod entropy;
pub mod erasure_attestation;
pub mod field;
pub mod ggm;
pub mod ole;
pub mod qasd_matrix_pcg;
pub mod silent_pcg;
pub mod turboshake;
pub mod wire;
