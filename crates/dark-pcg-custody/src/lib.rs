// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-dependency silent correlation generation and revocable custody for three custodians.
//!
//! - [`silent_pcg`]: replicated (CNF) sparse Ring-LPN expansion over `F_p61[X]/(X^16384 + 1)`
//!   keyed by GGM puncturable PRFs; three pairwise 32-byte seeds expand into `2^14`
//!   authenticated Beaver triples per batch with `B61Ext5` linear MACs, no dealer.
//! - [`revocable_custody`]: secret-shared template store with Beaver dot-product queries,
//!   `revoke_episode` (GGM puncture + zero-share refresh) and a `< 2 KiB` `B61Ext5`
//!   fingerprint proof that the revoked state equals the state enrolled without the target.
//! - [`verifiable_unlearn`]: secret-shared plastic fast-weight memory with per-episode gradient
//!   receipts and `revoke_episode` erasure receipts (counterfactual-exact unlearning).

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
