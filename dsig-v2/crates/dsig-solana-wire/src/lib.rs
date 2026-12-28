//! Zero-alloc `#![no_std]` `SolanaKeccakSlab` post-quantum verifier core, wire layouts, and host
//! prover (`feature = "std"`) for Lean `WPRG` v1 and `SLBC` v1/v2 circuits ([`slbc`]). Proofs are
//! honest-verifier zero-knowledge exactly when [`wprg::VkView::hvzk`] holds (every `SLBC` VK, and
//! every `WPRG` VK without `ShoutRead` reads) and the prover's 32-byte entropy is secret: privacy is
//! bounded by that entropy.

#![no_std]

#[cfg(any(test, feature = "std", not(any(target_arch = "wasm32", target_os = "solana"))))]
extern crate alloc;

pub mod blake3;
pub mod bridge_vault;
pub mod claim_run;
pub mod crossing;
pub mod deployed;
pub mod escape_item;
pub mod field;
pub mod finality;
pub mod keccak;
pub mod kept;
pub mod ledger_name;
pub mod ledger_run;
pub mod meter;
pub mod note_out;
pub mod pcs;
pub mod places;
#[cfg(feature = "std")]
pub mod prover;
pub mod samasika;
pub mod sealed;
pub mod semvm;
pub mod slab;
pub mod slbc;
#[cfg(feature = "std")]
pub mod ssqbdec1;
// Native hosts already enable dsig-field/std. Keep allocation opt-in for wasm and Solana.
#[cfg(any(feature = "std", not(any(target_arch = "wasm32", target_os = "solana"))))]
pub mod ssqbdec2;
pub mod transcript;
pub mod vault_floor;
pub mod vault_order;
pub mod wire;
pub mod wprg;

pub mod wind_out;

#[cfg(feature = "std")]
pub mod packets;

include!(concat!(env!("OUT_DIR"), "/sources.rs"));

/// The digest of the sources that a program was built from, where its bytes have it: a mark of 16 bytes, and the digest. Both programs have [`SOURCES`] in them. A program and a client of the same
/// sources know the same kinds of batch; of others nobody can say.
pub fn sources_in(program: &[u8]) -> Option<&[u8]> {
    let at = program.windows(16).position(|w| w == &SOURCES[..16])?;
    program.get(at + 16..at + 32)
}
