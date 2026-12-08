//! Zero-alloc `#![no_std]` `SolanaKeccakSlab` post-quantum zero-knowledge verifier core,
//! 32-peak Keccak-256 MMR accumulator, wire layouts, and host prover (`feature = "std"`) for
//! Lean `WPRG` v1 and `SLBC` v1/v2 circuits ([`slbc`]).

#![no_std]

pub mod field;
pub mod keccak;
pub mod mmr;
pub mod pcs;
#[cfg(feature = "std")]
pub mod prover;
pub mod slab;
pub mod slbc;
pub mod transcript;
pub mod wire;
pub mod wprg;
