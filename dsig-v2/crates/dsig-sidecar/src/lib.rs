//! The prime-field sidecar prover: curve relations proved in the curve's own base field, where a
//! field multiplication is one native operation, and tied to the binary-field prover's words.
//!
//! One prover, generic over the base field ([`field::PrimeField`], [`field::Scalar`]):
//! * a zero-knowledge layered quadratic GKR ([`quad_gkr`]) over circuits compiled to
//!   [`template::Template`]s, either emitted by Rust (the NIST P-256 ECDSA circuit, [`ecdsa`]) or
//!   authored and proved in Lean and loaded from `QCR1` bytes ([`qcir`], `n` copies per proof:
//!   [`sidecar`]);
//! * a hiding BaseFold opening of the committed input ([`basefold`]), one round for a single
//!   signature and multi-round for batches, over a folding domain ([`domain::FoldDomain`]):
//!   the circle group for `p_256` (`2^96` divides `p_256 + 1`, [`circle`], Haböck–Levit–Papini
//!   2024/278) and elliptic-curve FFT trees for primes without two-adic structure ([`ecfft`],
//!   [`fields`]: `2^255 - 19`, secp256k1's prime, BLS12-381's base field). Every layer's code is
//!   a (generalized) Reed–Solomon code, so one schedule algebra covers both
//!   (`lean/Dsig/Crypto/CircleP256.lean`, `EcfftSchedules.lean`);
//! * the link to the binary side: a 3-repetition `GF(2^128)` MAC over 768 shared bits and masks
//!   ([`mac_link`], Frigo–shelat 2024/2010, used by the passkey's P-256 half; [`linked`] runs it
//!   for any Lean circuit that declares a `linkRange`), or, when the shared
//!   values are public, both verifiers reading the same bytes ([`ed25519::verify_batch`]).
//!
//! Instances: P-256 ECDSA standalone and passkey-linked ([`ecdsa`]); Ed25519 batches
//! ([`ed25519`], `Dsig.Sidecar.Ed25519`, concluding the same `Core` predicate as the binary
//! circuit); secp256k1 ECDSA and key recovery ([`secp256k1`], `Dsig.Sidecar.Secp256k1`);
//! BLS12-381 aggregate verification, a chained key batch and one pairing check
//! ([`bls12381`], `Dsig.Sidecar.Bls`).
//! Two profiles: [`CircleP256Profile::Everyday80`] (at least 80-bit QROM, 128-bit classical) and
//! [`CircleP256Profile::Standard128`] (128-bit QROM at `t = 2^64`, 400-bit Merkle digests,
//! challenges in the quadratic extension).

#![deny(warnings)]

pub mod basefold;
pub mod bls12381;
pub mod circle;
pub mod domain;
pub mod ecdsa;
pub mod ed25519;
pub mod ecfft;
pub mod field;
pub mod fields;
pub mod fp256;
pub mod linear_form;
pub mod linked;
pub mod mac_link;
pub mod op_count;
pub mod p256;
pub mod qcir;
pub mod quad_gkr;
pub mod secp256k1;
pub mod sidecar;
pub mod template;

pub use basefold::{
    BaseFoldError, CircleBaseFoldParams, CircleBaseFoldProof, CircleCommitment, CircleFoldRound,
    CircleP256Profile,
};
pub use ecdsa::{
    CircleEcdsaError, CircleEcdsaLinked, CircleEcdsaProof, CircleLinkedCommitted,
    CircleLinkedPhase2, CircleLinkedProof, prove_ecdsa, prove_ecdsa_with_profile, verify_ecdsa,
    verify_ecdsa_with_profile,
};
pub use field::{PrimeField, Scalar};
pub use fp256::{Fp256, Fp256Ext2};
