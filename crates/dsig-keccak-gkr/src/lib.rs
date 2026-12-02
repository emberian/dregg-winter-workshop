//! Batched `Keccak-p[1600]` GKR coprocessor over the 320-bit binary tower extension [`BinExt`]
//! (`GF(2^64)[Y] / (Y^5 + Y^2 + 1)`, `|E| = 2^320`) paired with packed 1-bit-per-bit
//! `TurboSHAKE256` [`BinPcs`](dsig_binfield::pcs) commitments.
//!
//! # Why characteristic 2 changes everything
//!
//! Over characteristic 2 (`GF(2) subset GF(2^64) subset GF(2^320)`):
//! * Every Keccak state bit occupies **1 bit** of committed memory (`boundary_words`), not a
//!   61-bit prime-field word.
//! * `theta` (column parity XOR), `rho` (lane rotations), and `pi` (lane permutation) are **100%
//!   `F_2`-linear**, collapsing into a single sparse 11-fan-in wiring matrix with **zero** `PAR5`
//!   or `PAR3` parity layers.
//! * `iota` (round-constant XOR) is **additive** over `E`, subtracted directly from the layer
//!   claim before sumcheck.
//! * `chi` (`a ^ (!b & c) = (a ^ c) ^ (b * c)`) is **quadratic (degree 2)**, so every round of
//!   `Keccak-f[1600]` is **one** degree-2 layer evaluated 64 permutations at a time via bitsliced
//!   `[u64; 1600]` blocks (12 layers for `TurboShake12` and `Keccak24Checkpointed`, 24 layers for
//!   direct midpoint-free `Keccak24`).

#![deny(warnings)]

mod layers;
mod layout;
mod proof;
mod prover;
mod sumcheck;
mod verifier;
pub mod zk;

pub use dsig_binfield::zk_bitpcs::{ZkBitCommitment, ZkBitError, ZkBitParams, ZkBitProof};
pub use dsig_binfield::zk_masks::{MaskBank, MaskLayout, SparseQuery};
pub use dsig_binfield::zk_pcs::{ZkCommitment, ZkPcsParams, ZkPcsProof};
pub use dsig_binfield::zk_sumcheck::{Char2Mask, MaskQueries, ZkSumcheckProof};
pub use dsig_binfield::{BinCommitment, BinExt, BinPcsError, BinPcsParams, BinPcsProof, BinTarget, BinTranscript, GF2_64};
pub use dsig_field::keccak::State;
pub use layout::{ROW_VARS, ROWS, STATE_BITS, Variant, WORDS_PER_STATE, boundary_words, stacked_boundary_words};
pub use proof::GkrProof;
pub use sumcheck::FirstLaneRound;
pub use prover::{BatchCommitProof, BoundaryStates, prove, prove_committed, prove_committed_with};
pub use verifier::{
    Boundary, BoundaryClaim, GkrError, verify, verify_committed, verify_committed_with, verify_committed_with_target,
};
pub use zk::{
    ZkBatchCommitProof, ZkExtraClaim, ZkKeccakLayerLayout, ZkKeccakLayerMasks, ZkKeccakLayerProof, ZkKeccakLayout,
    ZkKeccakMasks, ZkKeccakObligations, ZkKeccakProof, prove_zk, prove_zk_committed, prove_zk_committed_with,
    verify_zk, verify_zk_committed, verify_zk_committed_with, zk_keccak_layout, zk_main_degrees, zk_wiring_degrees,
};

#[cfg(test)]
mod tests;
