//! Zero-alloc `#![no_std]` `SolanaKeccakSlab` post-quantum verifier core, 32-peak Keccak-256 MMR
//! accumulator, wire layouts, and host prover (`feature = "std"`) for Lean `WPRG` v1 and `SLBC`
//! v1/v2 circuits ([`slbc`]). Proofs are honest-verifier zero-knowledge exactly when
//! [`wprg::VkView::hvzk`] holds (every `SLBC` VK, and every `WPRG` VK without `ShoutRead` reads)
//! and the prover's 32-byte entropy is secret: privacy is bounded by that entropy.

#![no_std]

#[cfg(feature = "std")]
extern crate alloc;

pub mod bridge_vault;
pub mod claim_run;
pub mod field;
pub mod keccak;
pub mod lattice;
pub mod ledger_run;
pub mod meter;
pub mod mmr;
pub mod pcs;
#[cfg(feature = "std")]
pub mod prover;
pub mod row_tree;
pub mod semvm;
pub mod slab;
pub mod slbc;
pub mod transcript;
pub mod vault_floor;
pub mod wire;
pub mod wprg;

pub mod wind_out;

pub mod row_order;
pub mod row_service;
pub mod row_stage;
#[cfg(feature = "row-verifier")]
pub mod row_bank;
#[cfg(feature = "row-verifier")]
pub mod row_prefix;
#[cfg(feature = "row-verifier")]
pub mod row_scalar;

pub mod row_vault;

#[cfg(feature = "std")]
pub mod packets;

pub mod public_policy;
