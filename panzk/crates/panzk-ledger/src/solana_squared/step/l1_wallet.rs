// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wallets' book as L1 checks it: the proof that an account under it leaves a frozen vault with, or goes on with in one that settles by proofs alone (Lean `PanZk.Bushel.PqQuorumWallet`).
//!
//! An account's key is of the sealed key of the book's proofs (`dsig_solana_wire::claim_run::book_vk`), and a sealed key is of one room. So the room has to have place for every step that a wallet under it will ever
//! want to make: a wallet that asks for more than [`SIGNATURES`] devices, or that has a formula or guardians without a place here, belongs under the key of a larger one.

use super::StepError;
use super::l1::{L1Proof, Opening1, shape_files_of_run};
use crate::sem_vm::SemTileCounts;
use crate::solana_squared::pq_wallet::DeviceKeys;
use crate::solana_squared::wallet_book::{Shown, wallet_book};

/// The room's name: where its shape and its programs are, beside the batches'.
pub const ROOM: &str = "wallet";

/// How many devices may sign one step.
pub const SIGNATURES: usize = 3;

/// How many lanes each region has, in the order of Lean `walletBook`. Those that check signatures have as many as [`SIGNATURES`] take, where `SampleInBall` reads all it may; the others as many as 16 devices, 16 posters and
/// 16 guardians need whose schedules have 2^16 events, with a formula of 64 nodes.
pub fn room() -> SemTileCounts {
    let n = SIGNATURES;
    let signature = [205 * n + 16 * 18, 255, 18_432 * n, 18 * n, 160 * n, 128 * n, 24 * n, 768 * n, 30 * n, 180 * n, 10_080 * n, 264 * n, 768 * n, 6 * n, 9_216 * n, n];
    let wallet = [32, 16, 16, 16, 16 * 17, 64, 64, 1, 1, 1];
    let activations = [1].into_iter().chain(signature).chain(wallet).collect();
    SemTileCounts { activations, arena_words: 1 << 18, hash_ops: 512 }
}

/// Prove a step of a wallet for L1.
pub fn prove(shown: &Shown, keys: &DeviceKeys, opening: Opening1, entropy: [u8; 32]) -> Result<L1Proof, String> {
    let book = wallet_book();
    L1Proof::of(book, shown.run(book, keys)?, opening, &room(), entropy).map_err(|e| format!("{e:?}"))
}

/// What `ssq-l1-emit` reads of the room, from any step in it.
pub fn shape_files(shown: &Shown, keys: &DeviceKeys) -> Result<Vec<(&'static str, String)>, StepError> {
    let book = wallet_book();
    shape_files_of_run(book, shown.run(book, keys).map_err(|_| StepError::Refused)?, &room())
}
