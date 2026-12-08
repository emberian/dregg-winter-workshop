//! Zero-alloc Solana `SBPFv3` post-quantum zero-knowledge verifier (`SolanaKeccakSlab`) for
//! Lean-emitted 36-byte `WPRG` v1 word circuits and `ShoutRead` public table lookups over
//! native `sol_keccak256` and `GF(2^64) ⊂ GF(2^192)` (`Everyday80`: `>= 81b` QROM / `>= 113b` classical).

#![no_std]

#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
#[cfg(target_os = "solana")]
pinocchio::program_entrypoint!(program::process, 4);

pub use dsig_solana_wire::*;

#[cfg(target_os = "solana")]
pub mod program;
