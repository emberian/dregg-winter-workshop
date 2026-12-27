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
pub mod cosnark_zoda;
pub mod rss_pcg;
pub mod ext;
pub mod geometric;
pub mod gf256_rank;
pub mod gf64;
mod lean_arena;
mod lean_bytes;
pub mod merkle;
pub mod mosaic_gbf2;
pub mod multiplier;
pub mod pcs;
pub mod pcs_plan;
pub mod poly;
pub mod rmfe;
pub mod robp;
pub mod tower;
pub mod trace192;
pub mod transcript;
pub mod wire;
pub mod zk_bitpcs;
pub mod zk_masks;
pub mod zk_pcs;
pub mod zk_sumcheck;
mod zk_wire;
pub mod zoda;

pub use accounting::BinZkProfile;
pub use cosnark_zoda::{
    CoPrefixCommitment, CoPrefixProof, CoPrefixStatement, CoProverConfig, CoQuadBlock,
    CoSnarkError, CoZodaCommitment, CoZodaHidingShape, CoZodaMaskLimbOpening, CoZodaProof,
    CoZodaStatement, LinearWordConstraint, prove_co_prefix_binpcs, prove_co_zoda,
    split_additive_binary_shares, verify_co_prefix_binpcs, verify_co_zoda,
};
pub use ext::{BIN_EXT_BYTES, BIN_EXT192_BYTES, BinExt, BinExt192, ChallengeField};
pub use gf64::GF2_64;
pub use merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleTree};
pub use pcs::prefix as pcs_prefix;
pub use pcs::{BinCommitment, BinPcsError, BinPcsParams, BinPcsProof, BinProverState, BinTarget};
pub use pcs_plan::Destination;
pub use rmfe::{Rmfe3_5, Rmfe4_8, Rmfe16_64, Rmfe96_320};
pub use robp::{ExactIntervalTilingOracle, IntervalRobpW2, PrefixRobpW2, WeightedIntervalSegment};
pub use tower::{Wiedemann8, Wiedemann16, Wiedemann32, Wiedemann64, Wiedemann128, Wiedemann256};
pub use transcript::BinTranscript;
pub use zoda::{TensorZodaPlan, ZodaCommitment, ZodaError, ZodaSampleProof, ZodaSecurityTarget};
