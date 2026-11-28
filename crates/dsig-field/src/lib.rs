//! Arithmetic and hashing for `dsig-v2`: the base field `F_p` (`p = 2^61 - 2^54 + 1`), the
//! challenge field `E = F_p[X]/(X^5 - X - 5)`, `Keccak-p[1600]` with Keccak-256 and RFC 9861
//! TurboSHAKE256, the 400-bit Merkle digest, the Fiat-Shamir transcript, multilinear helpers,
//! randomness and scoped-thread parallelism. No dependencies beyond `std`.

#![deny(warnings)]

pub mod ext5;
pub mod fp;
pub mod keccak;
pub mod par;
pub mod poly;
pub mod rng;
pub mod transcript;

pub use ext5::Ext5;
pub use fp::Fp;
pub use transcript::Transcript;
