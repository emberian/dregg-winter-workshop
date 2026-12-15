//! Zero-alloc Solana `SBPFv3` post-quantum zero-knowledge verifier (`SolanaKeccakSlab`) for
//! Lean-emitted 36-byte `WPRG` v1 word circuits with `ShoutRead` public table lookups and Lean
//! `SLBC` v1/v2 circuits (`UniformRowBlock`, `ShoutRead`, `IntMul`, lowered to `SLIR`) over
//! native `sol_keccak256` and the Wiedemann binary tower:
//! * `Everyday80` (`TIER_EVERYDAY80 = 1`): `Ext3 = GF(2^192)`, `32 B` digests, `190` queries, `24`
//!   PoW bits (`>= 81.22` QROM bits at `2^40` / `>= 108.99` classical ROM bits at `2^64`).
//! * `Standard128` (`TIER_STANDARD128 = 2`): `Ext5 = GF(2^320)`, `48 B` domain-separated
//!   double-Keccak-256 digests, `307` queries, `20` PoW bits (`>= 128.48` QROM bits at `2^64` /
//!   `>= 210.83` classical ROM bits at `2^64`).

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
