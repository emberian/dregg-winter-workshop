//! Zero-alloc `#![no_std]` `SolanaKeccakSlab` post-quantum verifier core, wire layouts, and host
//! prover (`feature = "std"`) for Lean `WPRG` v1 and `SLBC` v1/v2 circuits ([`slbc`]). Proofs are
//! honest-verifier zero-knowledge exactly when [`wprg::VkView::hvzk`] holds (every `SLBC` VK, and
//! every `WPRG` VK without `ShoutRead` reads) and the prover's 32-byte entropy is secret: privacy is
//! bounded by that entropy.

#![no_std]

#[cfg(feature = "std")]
extern crate alloc;

pub mod blake3;
pub mod bridge_vault;
pub mod claim_run;
pub mod crossing;
pub mod field;
pub mod finality;
pub mod keccak;
pub mod ledger_name;
pub mod ledger_run;
pub mod meter;
pub mod note_out;
pub mod pcs;
#[cfg(feature = "std")]
pub mod prover;
pub mod samasika;
pub mod sealed;
pub mod semvm;
pub mod slab;
pub mod slbc;
pub mod transcript;
pub mod vault_floor;
pub mod vault_order;
pub mod wire;
pub mod wprg;

pub mod wind_out;

#[cfg(feature = "std")]
pub mod packets;
