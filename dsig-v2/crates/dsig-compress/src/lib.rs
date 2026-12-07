//! `dsig-compress`: an outer `Akita` / `LaBRADOR` wrap for proofs whose bulk is the opening of
//! one committed bit table.
//!
//! The wired `Keccak-GKR` proofs of `dsig-agg` (the leanXMSS aggregate) commit their
//! `Input || Output` bit table in `BinPcs` and end in a `BinPcs` opening, which is most of the
//! proof. [`wrap`] commits the same table as an `Akita` bit column instead and replaces the
//! opening by three steps on one transcript:
//!
//! * [`batch`]: the `GF(2^320)` claims on the table (two GKR boundaries and the wiring claim, or
//!   arbitrary `dsig-spine` coprocessor claims via [`SpineAkitaProof`]) become one claim at a fresh
//!   point, by a degree-2 sumcheck;
//! * [`bridge`]: that claim crosses to `Fp61` as integer counts whose parities are checked in
//!   `GF(2^320)` and whose values are bound by one linear form on the committed bits;
//! * the linear form is opened on the `Akita` commitment by
//!   [`dsig_lattice_pcs::prover::prove_open_linear_with_mask`], which also proves the column is
//!   boolean.
//!
//! [`leanxmss`] is the leanXMSS aggregate over this wrap.
//!
//! # What this is and is not
//!
//! The inner `Keccak-GKR`, coprocessor, and wiring transcripts are shipped as they are: the wrap
//! replaces the table's polynomial commitment and opening, and does not verify the inner
//! transcript inside another proof. It is not zero knowledge (see [`wrap`]).

#![deny(warnings)]

pub mod batch;
pub mod bridge;
pub mod labinius71;
pub mod leanxmss;
pub mod wrap;

pub use batch::{BatchError, BatchProof, BinClaim, prove_batch, verify_batch};
pub use bridge::{
    BridgeClaim, BridgeError, BridgeProof, prove_bridge, prove_bridge_with_masks,
    sample_bridge_masks, verify_bridge,
};
pub use labinius71::{
    AGG_SMUDGE_HALF_BOUND, AggregatedClientCommitState, AggregatedLaBinius71Bytes,
    AggregatedLaBinius71Params, AggregatedLaBinius71Proof, AggregatedLaBinius71Shape,
    BLINDED_PARITY_BITS, BinExtChar2Mask, Gf162, Gf162Char2Mask, Gf162MaskedProver,
    LABINIUS71_AGG_CRS_SEED, LABINIUS71_CRS_SEED, LABINIUS71_ZK_CRS_SEED, LaBinius71Error,
    MAX_AGG_BATCH_SIZE, R243_CHAL_WEIGHT, R243_DEG, R243_IDX, R243_LEAF_BITS, R243_NUM_PRIMES,
    R243_PRIMES, R243_Q, RingSwitchProof, SPINE_LABINIUS71_AGG_MAGIC, SPINE_LABINIUS71_MAGIC,
    SPINE_LABINIUS71_ZK_MAGIC, SpineLaBinius71Bytes, SpineLaBinius71CommitState,
    SpineLaBinius71Params, SpineLaBinius71Proof, SpineLaBinius71Prover, SpineLaBinius71Shape,
    SpineLaBinius71Verifier, SpineLaBinius71ZkBytes, SpineLaBinius71ZkCommitState,
    SpineLaBinius71ZkParams, SpineLaBinius71ZkProof, SpineLaBinius71ZkProver,
    SpineLaBinius71ZkShape, SpineLaBinius71ZkVerifier, Tier0ClientTranscript,
    Tier0FoldedSubmission, ZK_BLINDED_PARITY_BITS, ZK_PARITY_MASK_MAX, ZkBinaryCoins, ZkBinaryView,
    aggregate_labinius71_into_single_outer_lab, bind_spine_labinius71, bind_spine_labinius71_zk,
    bind_tier0_for_aggregation, commit_raw_r243_leaves, commit_raw_r243_leaves_zk,
    commit_spine_labinius71, commit_spine_labinius71_os, commit_spine_labinius71_zk,
    commit_spine_labinius71_zk_os, commit_tier0_for_aggregation, commit_tier0_for_aggregation_os,
    gf162_mask_value, prove_spine_labinius71, prove_spine_labinius71_raw_leaves,
    prove_spine_labinius71_zk, prove_spine_labinius71_zk_raw_leaves, root_hermite_delta0_ring243,
    simulate_zk_binary_view, sis_rank_ring243_for_tier, submit_tier0_folded_opening,
    verify_aggregated_labinius71, verify_spine_labinius71, verify_spine_labinius71_zk,
};
pub use wrap::{
    DEFAULT_SPINE_BRIDGE_L2, SPINE_AKITA_MAGIC, SpineAkitaBytes, SpineAkitaCommitState,
    SpineAkitaParams, SpineAkitaProof, SpineAkitaProver, SpineAkitaVerifier, WrapError,
    WrapParams, WrappedBytes, WrappedProof, bind_spine_akita, commit_spine_akita,
    commit_spine_akita_os, prove_spine_akita, prove_wrapped, prove_wrapped_with_rng,
    verify_spine_akita, verify_wrapped,
};
