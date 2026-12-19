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
mod shared;
mod sumcheck;
pub mod umem;
mod witness;
pub mod zk;

pub use params::{
    BoundaryClaim, ColumnClaim, ColumnId, Init, LANE_VARS, MAX_DIGIT_BITS, TwistError, TwistParams,
    UmemBoundary, UmemBoundaryClaims, UmemRoot,
};
pub use protocol::{
    TwistAlgebra, TwistContinuationProof, TwistHeader, TwistProof, TwistTx, bind_continuation_header, bind_header,
    claim_holds, continuation_hidden_products, continuation_hidden_sends, hidden_products, hidden_sends, prove,
    prove_continuation_with_channel, prove_with_channel, verify, verify_continuation_with_algebra, verify_with_algebra,
};
pub use shared::{
    Segment, SharedProof, bind_shared_header, prove_shared, prove_shared_with_channel, reduction_degree, shared_hidden_products,
    shared_hidden_sends, verify_shared, verify_shared_with_algebra,
};
pub use umem::{
    UmemError, UmemMemory, UmemOpening, UmemUniformLayout, UmemUniformState, commit_umem_uniform, open_umem_uniform,
    umem_bit_vars, umem_uniform_plan, verify_umem_uniform,
};
pub use witness::{Cycle, Op, PortOp, TwistWitness};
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
mod shared_tests;
#[cfg(test)]
mod zk_tests;
