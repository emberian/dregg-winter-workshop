// SPDX-License-Identifier: AGPL-3.0-or-later
//! `BinPcs` provers with their codes, Merkle trees and grinding on the browser's GPU ([`device`]), and the module `bench.mjs`
//! measures and checks them with.

#[cfg(target_arch = "wasm32")]
pub use solana2_prover::device;
#[cfg(target_arch = "wasm32")]
mod exports;
pub mod workload;
