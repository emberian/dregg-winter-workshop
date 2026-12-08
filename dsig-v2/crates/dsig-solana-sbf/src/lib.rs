//! Zero-alloc Solana `SBPFv3` post-quantum zero-knowledge verifier (`SolanaKeccakSlab`) for
//! Lean-emitted 36-byte `WPRG` v1 word circuits with `ShoutRead` public table lookups and Lean
//! `SLBC` v1/v2 circuits (`UniformRowBlock`, `ShoutRead`, `IntMul`, lowered to `SLIR`) over
//! native `sol_keccak256` and `GF(2^64) ⊂ GF(2^192)` (`Everyday80`: `>= 81.29` QROM bits at
//! `2^40` queries / `>= 109.99` classical ROM bits at `2^64` queries).

#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
#[cfg(target_os = "solana")]
pinocchio::program_entrypoint!(program::process, 4);

pub use dsig_solana_wire::*;

#[cfg(target_os = "solana")]
pub mod program;
