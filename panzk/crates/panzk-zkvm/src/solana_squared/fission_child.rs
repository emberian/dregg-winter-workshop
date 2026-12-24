// SPDX-License-Identifier: AGPL-3.0-or-later
//! A pool's orders proved for the one verifier of transparent proofs ([`crate::verifier_machine`]), which another proof runs inside
//! itself: the run of [`super::fission::book`] over `GF(2^192)`, padded to one room, so that one key is of every run of at most
//! [`ORDERS`] orders.

use super::fission::{Ask, Outcome, Pool, PoolKey, Rate, Terms, book, run};
use super::step::LIMIT;
use super::step::last_wire::{LastOpening, LastWireProof};
use crate::sem_vm::{SemTileCounts, SemVmError};

/// The most orders of a run in the room.
pub const ORDERS: usize = 8;

/// The counts every run is padded to: those of [`ORDERS`] orders.
pub fn room() -> SemTileCounts {
    SemTileCounts { activations: vec![1, ORDERS, 1], arena_words: 92, hash_ops: ORDERS + 2 }
}

/// Prove that `asks` take `pool` where [`run`] does, for the one verifier. The proof hides nothing.
pub fn prove(key: &PoolKey, pool: &Pool, asks: &[Ask], entropy: [u8; 32]) -> Result<(Outcome, LastWireProof), SemVmError> {
    let (outcome, exec) = run(key, pool, asks)?;
    Ok((outcome, LastWireProof::of(book(), exec, LastOpening::ROOM, &room(), entropy)?))
}

/// What Lean reads of the shape of these proofs, `(name, text)`: the same of every run.
pub fn shape_files() -> Result<Vec<(&'static str, String)>, SemVmError> {
    let none = Rate { parts: 0, cap: LIMIT };
    let key = PoolKey { terms: Terms { fee: none, transfer: none }, asset: 1 };
    let pool = Pool { lamports: 1_000_000, tokens: 1_000_000, fees: 0, withheld: 0 };
    let asks = [Ask { sell: false, amount: 1_000, least: 1 }; ORDERS];
    prove(&key, &pool, &asks, [0; 32])?.1.files()
}

#[cfg(test)]
#[path = "fission_child_tests.rs"]
mod tests;
