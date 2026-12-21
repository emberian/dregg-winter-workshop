//! Zero-alloc Solana `SBPFv3` post-quantum zero-knowledge verifier (`SolanaKeccakSlab`) for
//! Lean-emitted 36-byte `WPRG` v1 word circuits with `ShoutRead` public table lookups and Lean
//! `SLBC` v1/v2 circuits (`UniformRowBlock`, `ShoutRead`, `IntMul`, lowered to `SLIR`) over
//! native `sol_keccak256` and the Wiedemann binary tower:
//! * `Everyday80` (`TIER_EVERYDAY80 = 1`): `Ext3 = GF(2^192)`, `32 B` digests (QROM error
//!   `<= 2^-80` at `2^40` queries, classical `<= 2^-104` at `2^64`).
//! * `Standard128` (`TIER_STANDARD128 = 2`): `Ext5 = GF(2^320)`, `48 B` domain-separated
//!   double-Keccak-256 digests (QROM error `<= 2^-128` and classical `<= 2^-210`, both at `2^64`
//!   queries).
//!
//! Rates, queries and grinding: `dsig_solana_wire::pcs`.

#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
#[cfg(all(target_os = "solana",not(feature="row-verifier")))]
pinocchio::program_entrypoint!(program::process, 4);
#[cfg(all(target_os = "solana",feature="row-verifier"))]
pinocchio::program_entrypoint!(program::process, 12);

pub use dsig_solana_wire::*;

#[cfg(target_os = "solana")]
pub mod program;
