//! Arithmetic, hashing, Merkle commitments, transcripts, multilinear/sumcheck engines, and
//! canonical dCBOR for `dsig-v2`: the base field `F_p` (`p = 2^61 - 2^54 + 1`), the challenge
//! field `E = F_p[X]/(X^5 - X - 5)`, `Keccak-p[1600]` with Keccak-256 and RFC 9861
//! TurboSHAKE256, 400-bit Steiner/Octopus Merkle trees, Fiat–Shamir transcripts, generic
//! multilinear/sumcheck helpers, randomness, and scoped-thread parallelism. Zero external deps.

#![deny(warnings)]

pub mod dcbor;
pub mod ext5;
pub mod field;
pub mod fp;
pub mod keccak;
pub mod libra;
pub mod memstat;
pub mod merkle;
pub mod opcount;
pub mod pack;
pub mod par;
pub mod poly;
pub mod poseidon2;
pub mod rng;
pub mod sumcheck;
pub mod transcript;

pub use ext5::Ext5;
pub use field::{Field, FromXof};
pub use fp::Fp;
pub use transcript::Transcript;
