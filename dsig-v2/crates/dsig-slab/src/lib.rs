//! `dsig-slab`: one committed bit table shared by any number of provers.
//!
//! A proof commits a single table `m : {0,1}^n -> F_2` with [`dsig_binfield::pcs`] (one committed
//! bit per bit). The table is cut into [`layout::Segment`]s, aligned sub-cubes. A *coprocessor* is
//! a proof system for one relation on some segments: it runs on the shared Fiat-Shamir transcript
//! after the table's root has been absorbed, writes its own messages, and returns multilinear
//! [`Claim`]s `m~(z) = v` over `GF(2^320)`. All claims of all coprocessors are proved by one
//! [`dsig_binfield::pcs::open`], after the claim batch ([`claim_batch`]) reduces them to one.
//!
//! * [`layout`]: segments, lifting a claim on a segment to a claim on the table, and the tiling
//!   that commits only a segment's live entries and one padding instance.
//! * [`slab`]: [`SlabProver`] / [`SlabVerifier`], the traits [`CoProver`] / [`CoVerifier`].
//! * [`wiring`]: public copy and constant constraints between table positions.
//! * [`pointer_link`], [`adjacent_link`], [`aligned_link`]: the three ways a port of a lane is
//!   connected to a record elsewhere: a lookup through a committed pointer, the record of the next
//!   lane (a shift check), and entry `u` of a companion table in lane `u` (two evaluation claims).
//! * [`word_ops`]: contiguous CSR [`WordSystem`] (`WPRG` binary codec), [`WordAndCo`],
//!   rank-1 lane-collapsed [`SimdWordAndCo`], and ragged multi-region [`RaggedSimdWordAndCo`].
//! * [`intmul`]: integer multiplication rows over committed words, in place, argued in the
//!   exponent of `GF(2^320)^*` ([`IntMulCo`]).
//! * [`channel`]: zero-extra-column char-2 UFD multiplicative multiset channels ([`ChannelCo`]).
//! * [`hotwire_link`]: unordered rows reading a single chronological state table,
//!   and contiguous memory ports addressed by one set of one-hot digits.
//! * [`piop`]: a `dsig-piop` descriptor whose committed columns are bit columns of a segment,
//!   its `Ext5` evaluation claims bridged by [`dsig_ring_switch::bitz_bridge`].
//! * [`circuit`]: a boolean gate circuit, as the Lean-emitted table of `GF(2)` rows.
//! * [`slab_circuit`]: the interpreter of Lean-emitted `SLBC` v1 circuits (`Dsig.Compiler.SlabCircuit`):
//!   loader, witness check, and one hiding prover / verifier over word, integer-multiplication,
//!   lookup and wiring coprocessors.
//! * [`deferred`]: a block of slab circuits whose arx call instances are proved once, in a table
//!   proof of their own, linked to each circuit's port words (`Dsig.Compiler.SlabCallDefer`).
//! * [`twist`]: the read/write memory argument of `dsig-twist` on columns of the table, and
//!   "at most one bit of a field is set" from two evaluations ([`twist::one_hot`]).
//! * [`binary_router`]: 64-bit shifts, rotations and sub-word stores as bit routings between words of a lane,
//!   with nothing committed for them ([`BinaryRouterCo`]).
//! * [`keccak`], [`ext5`]: the Keccak-GKR and a bare `Ext5` evaluation claim as coprocessors;
//!   together they are `dsig_ring_switch::seam::prove_keccak_bitz`.
//!
//! **Contract of a coprocessor.** If every claim its verifier returns is true of the committed
//! table, then its relation holds on its segments except with the coprocessor's own soundness
//! error. The spine adds the batching error of the opening. Lean `Dsig.Spine.Batch` proves that
//! bound for an abstract table and abstract contracts; it does not model `BinPcs`, the
//! transcript or any coprocessor's own error.
//!
//! **Zero knowledge.** None on [`SlabProver`]; use [`ZkSlabProver`] ([`zk`]) for hiding proofs.

#![deny(warnings)]

pub mod adjacent_link;
pub mod arx;
pub mod aligned_link;
pub mod binary_router;
pub mod binext_mul;
mod bit_stream;
pub mod blinded_port;
pub mod carried_public;
mod cfg_slab;
pub mod channel;
pub mod claim_batch;
mod claim_batch_lean;
pub mod circuit;
pub mod deferred;
pub mod ext5;
mod flat_lean;
#[cfg(feature = "vulkan")]
pub mod gpu;
pub mod hidden;
pub mod high_arity_ring_fold;
pub mod hotwire_link;
pub mod intmul;
mod intmul_lean;
pub mod keccak;
pub mod keccak_in_place;
pub mod layout;
pub mod linear_bits;
mod lean_arena;
mod native;
mod seal_lean;
pub mod micro_voleith;
pub mod mosaic_vk;
pub mod piop;
pub mod quad;
pub mod pointer_link;
pub mod rv_cfg;
pub mod sbpf_cfg;
pub mod skip;
pub mod skew_mosaic;
pub mod slab;
pub mod slab_circuit;
pub mod streaming_vole;
pub mod turboshake_block;
pub mod twist;
pub mod virtual_mosaic;
pub mod window;
pub mod wiring;
mod wiring_lean;
pub mod witness_proof;
pub mod word_ops;
mod word_rows_lean;
pub mod zk;
#[cfg(test)]
mod zk_shipped_privacy_tests;

pub use adjacent_link::{AdjacentHost, AdjacentLinkCo, AdjacentLinkError, AdjacentLinkProof};
pub use arx::{ArxCo, ArxError, ArxOp, ArxProgram, ArxProof};
pub use aligned_link::{AlignedHost, AlignedLinkCo, AlignedLinkError, AlignedLinkProof, AlignedPort};
pub use binary_router::{BinaryRouterCo, BinaryRouterProof, RouterError, Routing, Selector, ShiftKind};
pub use binext_mul::{
    BinExtLin, BinExtMulCo, BinExtMulError, BinExtMulProof, BinExtSystem, PackedBinExtTerm,
    SLOT_BIT_VARS, SLOT_WORD_STRIDE, SimdBinExtMulCo, SimdBinExtMulProof, apply_frob,
    tilde_beta_frob,
};
pub use carried_public::{
    CarriedMatrixAccumulator, CarriedMatrixError, ClaimBatchTilingOracle, DeferredPublicEval, DenseMatrixOracle,
    KeccakIotaOracle, KeccakThetaRhoPiOracle, PendingMatrixClaims, PublicMatrixClaim, PublicMatrixFoldProof,
    PublicMatrixKind,
    PublicMatrixOracle, WordSystemConstOracle, WordSystemWiringOracle, claim_batch_tiling_matrix_id,
    custom_matrix_id, decide_public_matrix_claim, defer_keccak_obligations, fold_public_matrix_claims,
    keccak_iota_matrix_id, keccak_theta_rho_pi_matrix_id, prove_fold_public_matrix_claims,
    word_system_const_matrix_id, word_system_wiring_matrix_id,
};
pub use channel::{
    ChannelCo, ChannelError, ChannelPort, ChannelProof, RaggedChannelCo, RaggedGpLayer,
    RaggedGrandProductProof, prove_ragged_grand_product, verify_ragged_grand_product,
};
pub use intmul::{IntMulCo, IntMulProof, MulShape, mul_u64_to_u128};
pub use keccak::{KeccakCo, KeccakSponge1BlockCo, KeccakSpongeIoCo, SpongeError, SpongeIoProof, SpongeProof};
pub use layout::{Axis, Layout, LayoutError, Pad, PaddingError, SegId, Segment};
pub use micro_voleith::{
    MicroVoleithError, MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver,
};
pub use pointer_link::{LinkHost, LinkPort, LinkTarget, PointerLinkCo, PointerLinkError, PointerLinkProof, TargetPart};
pub use slab_circuit::{
    LoadedSlabCircuit, SLAB_CIRCUIT_TRANSCRIPT_TAG, SlabCircuitError,
    SlabCircuitPlan, SlabCircuitProof, decode_coprocessor_proofs, encode_coprocessor_proofs,
    prove_slab_circuit, verify_slab_circuit,
};
pub use slab::{Bits, Claim, CoProver, CoVerifier, Deferred, OpeningError, SlabError, SlabOpening, SlabProver, SlabVerifier};
pub use streaming_vole::{
    BitWireId, BitmapError, FrozenCheckpointProof, OrderPolicy, PipelineWindowReceipt,
    PipelinedWindowOpening, ReactionBitmapCheckpoint, RingBufferStats, Rmfe96CircuitOps,
    Rmfe96ProverFrame, Rmfe96VerifierFrame, RmfeTickPacket, RmfeWireId, SilentVoleConfig,
    SlidingReactionBitmap512, StreamingVoleError, StreamingVoleProver, StreamingVoleSession,
    StreamingVoleVerifier, TickDisputeOpening, TickVerifyOutcome, VerifyMode, WordTickPacket,
    check_signed_range, checked_const_int_vec_signed, verify_frozen_checkpoint,
};
pub use wiring::{Wiring, WiringError, WiringPart, WiringProof, WordWiring, WordWiringProof};
pub use wiring_lean::WiringWeight;
pub use word_ops::{
    MaskCode, PackedWordTerm, RaggedRegionSpec, RaggedSimdWordAndCo, RaggedSimdWordAndProof, SimdWordAndCo,
    SimdWordAndProof, UniformWordBlock, WordAndCo, WordAndProof, WordBlockRef, WordSystem,
    WordSystemComposer,
};
pub use zk::{
    ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening,
};
