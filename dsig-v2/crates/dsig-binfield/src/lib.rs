//! Binary-characteristic fields and packed bit-table commitments for `dsig-v2`:
//!
//! * Carryless polynomial multiplication [`clmul::clmul_u64`] (`PCLMULQDQ` on `x86_64`, `PMULL`
//!   on `aarch64`, and a branch-free portable fallback).
//! * `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)` ([`GF2_64`]), its 320-bit degree-5
//!   extension `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)` ([`BinExt`], `|E| = 2^320`), and the full
//!   recursive Wiedemann binary tower `GF(2) -> ... -> GF(2^256)` ([`tower`]) with an explicit
//!   verified isomorphism `Wiedemann64 <-> GF2_64`.
//! * Binary multilinear helpers ([`poly`]), Fiat–Shamir transcript ([`BinTranscript`]),
//!   50-byte `TurboSHAKE256` Octopus-deduplicated Merkle trees ([`merkle`]), and a packed
//!   1-bit-per-bit Lin–Chung–Han Additive-Subspace Reed–Solomon + Ring-Switching BaseFold
//!   polynomial commitment scheme ([`pcs`]).

#![deny(warnings)]
#![allow(clippy::suspicious_arithmetic_impl, clippy::suspicious_op_assign_impl)]

pub mod accounting;
pub mod clmul;
pub mod ext;
pub mod gf64;
pub mod merkle;
pub mod pcs;
pub mod pcs_plan;
pub mod poly;
pub mod tower;
pub mod transcript;
pub mod wire;
pub mod zk_basefold;
pub mod zk_bitpcs;
pub mod zk_ligero;
pub mod zk_masks;
pub mod zk_pcs;
pub mod zk_sumcheck;
mod zk_wire;

pub use ext::{BIN_EXT_BYTES, BinExt};
pub use gf64::GF2_64;
pub use merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleTree};
pub use pcs::{BinCommitment, BinPcsError, BinPcsParams, BinPcsProof, BinProverState, BinTarget};
pub use tower::{Wiedemann8, Wiedemann16, Wiedemann32, Wiedemann64, Wiedemann128, Wiedemann256};
pub use transcript::BinTranscript;
pub use zk_basefold::{
    CosetDomain, HvzkCoins, ZkBaseFoldCommitment, ZkBaseFoldError, ZkBaseFoldInnerOpening,
    ZkBaseFoldParams, ZkBaseFoldProof, ZkBaseFoldProverState, ZkBaseFoldStage0Opening,
    ZkBaseFoldTraceParams, ZkBaseFoldTraceState, commit_zk_basefold, commit_zk_basefold_trace,
    open_zk_basefold, open_zk_basefold_interactive, open_zk_basefold_trace,
    simulate_zk_basefold_transcript, verify_zk_basefold, verify_zk_basefold_interactive,
    verify_zk_basefold_trace,
};
pub use zk_ligero::BinZkProfile;
