// SPDX-License-Identifier: AGPL-3.0-or-later
//! SolanaSquared's program on Solana: the bridge vault ([`bridge_vault`]), the check of a batch's proof ([`semvm`]) and of the claims
//! it leaves ([`claim_run`]), and the sealed keys and programs these read.
#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
// As many accounts as a transaction names: a certificate has one for each signer.
#[cfg(target_os = "solana")]
pinocchio::program_entrypoint!(program::process, 64);

pub use dsig_solana_wire::*;

#[cfg(target_os = "solana")]
pub mod program;
