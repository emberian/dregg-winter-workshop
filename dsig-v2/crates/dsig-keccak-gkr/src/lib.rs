//! Batched `Keccak-p[1600]` GKR coprocessor over the 320-bit binary tower extension [`BinExt`]
//! (`GF(2^64)[Y] / (Y^5 + Y^2 + 1)`, `|E| = 2^320`) paired with packed 1-bit-per-bit
//! `TurboSHAKE256` [`BinPcs`](dsig_binfield::pcs) commitments. The transparent protocol
//! ([`prove_in`], [`verify_in`]) also runs over `GF(2^192)` ([`GkrField`]).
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
//!   `Keccak-f[1600]` is **one** GKR layer (12 layers for `TurboShake12` and
//!   `Keccak24Checkpointed`, 24 layers for direct midpoint-free `Keccak24`).
//!
//! # The layers ([`layer`])
//!
//! Sixteen instances form a pack, embedded by a reverse multiplication-friendly embedding
//! ([`rmfe`], after Hashcaster 2) so that one carry-less product of two 24-bit polynomials carries
//! `chi`'s AND for all sixteen. A layer's prover sends the claim's weighted sum of those products
//! (47 coefficients), the verifier evaluates it at a random `s`, and two sum-checks bind the packs
//! and the bit positions; the linear map is a transpose on the claim's position weights, with no
//! sum-check of its own. The hiding variant ([`zk`]) keeps its own layer protocol.
//!
//! For small checkpointed batches, [`prove_paired_compact_with_r0`] (tag 4) and
//! [`prove_quarter_with_r0`] (tag 5) use the identity embedding on single bits.
//! The latter runs four six-round segments in parallel and reduces to eight
//! boundary claims. The two highest instance variables select the segment in
//! increasing round-constant order. Both modes use [`Variant::Keccak24Checkpointed`]
//! and separate tagged transcripts. Use [`GkrProof::rounds`] for the layer count.

#![deny(warnings)]

pub mod accel;
mod field;
mod layer;
mod layers;
mod layout;
mod mixed;
mod power;
mod profile;
mod proof;
mod prover;
pub mod rmfe;
#[cfg(target_arch = "x86_64")]
mod gf2p8;
#[cfg(target_arch = "x86_64")]
mod products_gfni;
#[cfg(target_arch = "x86_64")]
mod skip_gfni;
#[cfg(target_arch = "x86_64")]
mod table_gfni;
mod tail;
mod sumcheck;
mod verifier;
pub mod wiring;
pub mod zk;

pub use dsig_binfield::zk_bitpcs::{ZkBitCommitment, ZkBitError, ZkBitParams, ZkBitProof};
pub use dsig_binfield::zk_masks::{MaskBank, MaskLayout, SparseQuery};
pub use dsig_binfield::zk_pcs::{ZkCommitment, ZkPcsParams, ZkPcsProof};
pub use dsig_binfield::zk_sumcheck::{Char2Mask, MaskQueries, ZkSumcheckProof};
pub use dsig_binfield::{BinCommitment, BinExt, BinPcsError, BinPcsParams, BinPcsProof, BinTarget, BinTranscript, GF2_64};
pub use dsig_field::keccak::State;
pub use accel::{DeviceTrace, DeviceTraces, KeccakGkrAccelerator, replace_keccak_gkr_accelerator, with_keccak_gkr_accelerator};
pub use field::GkrField;
/// The layer-level verifier, for circuits that verify a proof one layer at a time.
pub use layer::{Claim, GkrAlgebra, GkrChannel, LayerProof, Shape, iota_shift, verify_layer};
pub use layers::{forward_linear_chi, wiring_vector_sides};
pub use layout::{
    ROW_VARS, ROWS, STATE_BITS, Variant, WORDS_PER_STATE, boundary_words, stacked_boundary_words, table_instances,
};
pub use proof::{COMPACT_TAG, QUARTER_TAG, GkrProof, compact_gkr_element_count, gkr_element_count, quarter_gkr_element_count};
pub use power::generates;
pub use prover::{
    BatchCommitProof, BoundaryStates, first_claim, layer_rcs, prove, prove_committed, prove_in, prove_committed_with, prove_padded,
    prove_paired_compact_with_r0, prove_paired_with_r0, prove_quarter_with_r0, prove_with_r0,
};
pub use verifier::{
    Boundary, BoundaryClaim, GkrError, KeccakDeferredAdvice, KeccakDeferredObligations, bind_and_draw_r0,
    collect_deferred_advice, verify, verify_committed, verify_committed_with, verify_committed_with_target,
    bind_and_draw_compact_r0, bind_and_draw_quarter_r0, verify_quarter_with_r0, verify_compact_with_r0, verify_deferred, verify_in, verify_with_r0,
};
pub use zk::{
    ZkBatchCommitProof, ZkExtraClaim, ZkKeccakLayerLayout, ZkKeccakLayerMasks, ZkKeccakLayerProof, ZkKeccakLayout,
    ZkKeccakMasks, ZkKeccakObligations, ZkKeccakProof, prove_zk, prove_zk_committed, prove_zk_committed_with,
    verify_zk, verify_zk_committed, verify_zk_committed_with, zk_keccak_layout, zk_main_degrees, zk_wiring_degrees,
};

#[cfg(test)]
mod tests;
