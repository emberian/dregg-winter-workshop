//! Zero-alloc `#![no_std]` `SolanaKeccakSlab` post-quantum zero-knowledge verifier core,
//! 32-peak Keccak-256 MMR accumulator, wire layouts, and host prover (`feature = "std"`).

#![no_std]

pub mod field;
pub mod keccak;
pub mod mmr;
pub mod pcs;
#[cfg(feature = "std")]
pub mod prover;
pub mod slab;
pub mod transcript;
pub mod wire;
pub mod wprg;
