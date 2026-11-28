//! Private HVZK cross-characteristic bit-vector opening (`Fp61/Ext5 <-> GF(2^64)/BinExt`).
//!
//! Given a private bit-vector `b in {0, 1}^N` (`N = 2^L`) committed once in HVZK `dsig-whir` over
//! `Fp61`, [`prove_ring_switch`] and [`verify_ring_switch`] jointly prove:
//! 1. `b~(r_p) = v_p` over `Ext5 = Fp61[X]/(X^5 - X - 5)`, and
//! 2. `sum_{i=0}^{N-1} b_i * eq_bin(r_bin, i) = v_bin` over `BinExt = GF(2^64)[Y]/(Y^5 + Y^2 + 1)`,
//!
//! with **zero seam hashing**, statistical **HVZK** (`Libra` coupled sumcheck bridge + 1-bit
//! hypercube column blinding + HVZK `dsig-whir`), and **`O(320 * sqrt(N))` (`< 3 ms`)** verifier
//! complexity via a two-stage tensor-split parity-quotient decomposition and `lambda_s` combiner.

#![deny(warnings)]

pub mod bitz_bridge;
pub mod bitz_gkr;
mod libra;
pub mod params;
pub mod prover;
pub mod seam;
pub mod tables;
pub mod verifier;

pub use params::{
    CoupledSumcheckProof, RingSwitchClaim, RingSwitchError, RingSwitchParams, RingSwitchProof,
    WitnessCommitment, WitnessState, commit_bits, commit_bits_os,
};
pub use prover::{prove_ring_switch, prove_ring_switch_os};
pub use seam::{
    DualSeamProof, SeamError, bits_from_words, prove_dual_committed_seam, verify_dual_committed_seam,
    verify_keccak_hvzk_via_ring_switch,
};
pub use verifier::{WhirClaims, verify_ring_switch, verify_ring_switch_piop};
