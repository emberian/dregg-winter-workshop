//! `dsig-compress`: an outer `OuterLab71` / `LaBRADOR` wrap for proofs whose bulk is the opening of
//! one committed bit table.
//!
//! The wired `Keccak-GKR` proofs of `dsig-agg` (the leanXMSS aggregate) commit their
//! `Input || Output` bit table in `BinPcs` and end in a `BinPcs` opening, which is most of the
//! proof. [`wrap`] commits the same table as an `OuterLab71` bit column instead and replaces the
//! opening by three steps on one transcript:
//!
//! * [`dsig_slab::claim_batch`]: the `GF(2^320)` claims on the table (two GKR boundaries and the wiring claim, or
//!   arbitrary `dsig-slab` coprocessor claims via [`SlabOuterLabProof`]) become one claim at a fresh
//!   point, by a degree-2 sumcheck;
//! * [`bridge`]: that claim crosses to `Fp61` as integer counts whose parities are checked in
//!   `GF(2^320)` and whose values are bound by one linear form on the committed bits;
//! * the linear form is opened on the `OuterLab71` commitment by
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

pub mod bridge;
pub mod labinius71;
pub mod leanxmss;
pub mod qrom_agg;
pub mod slab_circuit_slbz;
pub mod wrap;

pub use dsig_slab::claim_batch::{BinClaim, ClaimBatchError, ClaimBatchProof, prove_claim_batch, verify_claim_batch};
pub use bridge::{
    BridgeClaim, BridgeError, BridgeProof, prove_bridge, prove_bridge_with_masks,
    sample_bridge_masks, verify_bridge,
};
pub use labinius71::{
    AggregatedClientCommitState, AggregatedLaBinius71Bytes,
    AggregatedLaBinius71Params, AggregatedLaBinius71Proof, AggregatedLaBinius71Shape,
    BLINDED_PARITY_BITS, BinExtChar2Mask, Gf162, Gf162Char2Mask, Gf162MaskedProver,
    LABINIUS71_AGG_CRS_SEED, LABINIUS71_CRS_SEED, LABINIUS71_ZK_CRS_SEED, LaBinius71Error,
    MAX_AGG_BATCH_SIZE, R243_CHAL_WEIGHT, R243_DEG, R243_IDX, R243_LEAF_BITS, R243_NUM_PRIMES,
    R243_PRIMES, R243_Q, RingSwitchProof, SLAB_LABINIUS71_AGG_MAGIC, SLAB_LABINIUS71_MAGIC,
    SLAB_LABINIUS71_ZK_MAGIC, SlabLaBinius71Bytes, SlabLaBinius71CommitState,
    SlabLaBinius71Params, SlabLaBinius71Proof, SlabLaBinius71Prover, SlabLaBinius71Shape,
    SlabLaBinius71Verifier, SlabLaBinius71ZkBytes, SlabLaBinius71ZkCommitState,
    SlabLaBinius71ZkParams, SlabLaBinius71ZkProof, SlabLaBinius71ZkProver,
    SlabLaBinius71ZkShape, SlabLaBinius71ZkVerifier, Tier0ClientTranscript,
    Tier0FoldedSubmission, ZK_PARITY_ABORT_LOG2, ZkBinaryCoins, ZkBinaryView,
    ZkSlabLaBinius71Error, ZkSlabLaBinius71Prover, ZkSlabLaBinius71Verifier,
    aggregate_labinius71_into_single_outer_lab, aggregate_valid_subset, bind_slab_labinius71, bind_slab_labinius71_zk,
    bind_tier0_for_aggregation, commit_raw_r243_leaves, commit_raw_r243_leaves_zk,
    commit_slab_labinius71, commit_slab_labinius71_os, commit_slab_labinius71_zk,
    commit_slab_labinius71_zk_os, commit_tier0_for_aggregation,
    gf162_mask_value, prove_slab_labinius71, prove_slab_labinius71_raw_leaves,
    prove_slab_labinius71_zk, prove_slab_labinius71_zk_raw_leaves, root_hermite_delta0_ring243,
    simulate_zk_binary_view, sis_rank_ring243_for_tier, slbz_cop_bits_len, slbz_cop_mask_slots,
    submit_tier0_folded_opening, verify_aggregated_labinius71, verify_aggregated_labinius71_subset,
    verify_slab_labinius71, verify_slab_labinius71_zk,
};
pub use dsig_lattice_pcs::ring71::SecurityTier;
pub use qrom_agg::{
    CompactQuorumSlbzProof, JORTS_SINGLE_WRAP_MAX_SIGS, QromLaBinius71BatchProof,
    QromStandard128ShardedProof, QromStandard128WrapProof, QromWrapBytes, QromWrapError,
    STANDARD128_BRIDGE_L2, compact_quorum_slbz_standard128_params, jorts_standard128_params_for,
    leanxmss_standard128_params_for, prove_compact_quorum_slbz_standard128,
    prove_jorts_labinius71_standard128, prove_jorts_standard128_batch,
    prove_jorts_standard128_wrapped, prove_jorts_standard128_wrapped_traced,
    verify_compact_quorum_slbz_standard128, verify_jorts_labinius71_standard128,
    verify_jorts_standard128_batch, verify_jorts_standard128_wrapped,
};
pub use slab_circuit_slbz::{
    SLAB_CIRCUIT_SLBZ_MAGIC, SlabCircuitSlbzBytes, SlabCircuitSlbzError, SlabCircuitSlbzProof,
    prove_slab_circuit_slbz_v2, slab_circuit_slbz_params, verify_slab_circuit_slbz_v2,
};
pub use wrap::{
    DEFAULT_SLAB_BRIDGE_L2, SLAB_OUTERLAB_MAGIC, SlabOuterLabBytes, SlabOuterLabCommitState,
    SlabOuterLabParams, SlabOuterLabProof, SlabOuterLabProver, SlabOuterLabVerifier, WrapError,
    WrapParams, WrappedBytes, WrappedProof, bind_slab_outerlab, commit_slab_outerlab,
    commit_slab_outerlab_os, prove_slab_outerlab, prove_wrapped, prove_wrapped_with_rng,
    tier_for_target, verify_slab_outerlab, verify_wrapped,
};
