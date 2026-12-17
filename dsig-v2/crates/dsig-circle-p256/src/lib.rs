//! Native `Circle-P256` coprocessor over `C(F_{p_256})`:
//!
//! Exploits `p_256 + 1 = 2^96 * (2^160 - 2^128 + 2^96 + 1)` (`v_2(p_256 + 1) = 96`) to run:
//! * CIOS Montgomery `F_{p_256}` and Karatsuba `F_{p_256^2} = F[i]/(i^2 + 1)` arithmetic ([`fp256`]),
//! * Twin-coset DIF Circle-FFT & lockstep fiber folding ([`circle`], Haböck–Levit–Papini 2024/278),
//! * Interleaved Hiding BaseFold ([`basefold`]), one-round for single signatures and multi-round
//!   for batches, shipping [`CircleP256Profile::Everyday80`]
//!   (default: `>= 80`-bit QROM / `>= 128`-bit classical) and [`CircleP256Profile::Standard128`]
//!   (`128`-bit `[CDHZ25]` QROM at `t = 2^64`, 400-bit TurboSHAKE256 Merkle, refereed `[BCIKS20]`
//!   Thm 1.5 Johnson bound),
//! * Zero-Knowledge Layered Quad-GKR ([`quad_gkr`]) + 3-rep `GF(2^128)` `MacLink` ([`mac_link`]),
//! * Standalone and Passkey-Linked NIST P-256 ECDSA (`e*G + r*Q - s*R = O`, [`ecdsa`]).

#![deny(warnings)]

pub mod basefold;
pub mod circle;
pub mod domain;
pub mod ecdsa;
pub mod ed25519;
pub mod ecfft;
pub mod field;
pub mod fields;
pub mod fp256;
pub mod mac_link;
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
