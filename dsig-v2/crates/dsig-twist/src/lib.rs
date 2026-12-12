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
pub mod umem;
mod witness;
pub mod zk;

pub use params::{
    BoundaryClaim, ColumnClaim, ColumnId, Init, LANE_VARS, MAX_DIGIT_BITS, TwistError, TwistParams,
    UmemBoundary, UmemBoundaryClaims, UmemRoot,
};
pub use protocol::{TwistProof, claim_holds, prove, verify};
pub use umem::{
    UmemBaseFoldState, UmemBitPcsState, UmemError, UmemMemory, commit_umem_basefold, commit_umem_bitpcs,
    open_umem_basefold, open_umem_bitpcs, umem_bit_vars, verify_umem_basefold, verify_umem_bitpcs,
};
pub use witness::{Cycle, Op, TwistWitness};
pub use zk::{
    BOUNDARY_CHAIN_SPAN_RANK, BOUNDARY_SINGLE_SPAN_RANK, INC_SPAN_RANK, WA_SPAN_RANK, ZkBoundaryWitness,
    ZkContinuationProof, ZkSpanMode, ZkTwistProof, ZkWitness, boundary_blinding_rank, boundary_claim_holds,
    mask_degrees, prove_zk, prove_zk_continuation, prove_zk_continuation_with_mode, prove_zk_with_span_mode,
    verify_zk, verify_zk_continuation, wa_blinding_rank, wa_joint_blinding_spans, wa_lane_blinding_rank,
    zk_claim_holds,
};

#[cfg(test)]
mod reference;
#[cfg(test)]
mod kat;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod zk_tests;
