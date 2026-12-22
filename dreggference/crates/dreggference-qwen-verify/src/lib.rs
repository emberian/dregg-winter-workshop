// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verifies that Qwen3.5-0.8B (all 24 layers, the final norm and the 248,320-way argmax, in the
//! integer arithmetic of the receipt's policy) emits a given token after sixteen given tokens, and
//! turns that fact into an ERC-8551 inference claim.
//!
//! The proof system is transparent and hash-based: BabyBear's degree-10 extension, 50-byte
//! cSHAKE256 Merkle trees, LogUp-GKR, blinded sumchecks and WHIR. The prover is `qwen35audit` in
//! zkml-research; `receipt`, `whir`, `ext10` and `soundness` are its verifier half at `ab7002ba`.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod claim;
mod ext10;
mod field;
pub mod luts;
mod par;
mod receipt;
mod soundness;
#[cfg(feature = "vagent")]
pub mod vagent;
mod whir;

pub use ext10::{cshake256_50, Digest400, Ext10};
pub use receipt::{
    canonical_full_24l_soundness_summary, verify_full_24l_qwen35_receipt, Full24LayerQwen35Receipt,
    WeightModelRoot24L, FULL_24L_SEQ_LEN,
};
pub use soundness::Full24LSoundnessSummary;
