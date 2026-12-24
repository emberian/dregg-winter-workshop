// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the engine makes a credential of, in hashes: `panzk_zkvm::uniform_blind_vc` without its circuit and an issuer's eras.

/// What the parts that are not here may refuse.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlabCircuitError {}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClockWheelError {}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatelessGapError {}

#[path = "../../../../../panzk/crates/panzk-zkvm/src/uniform_blind_vc/holder.rs"]
#[allow(dead_code)]
mod holder;
pub use holder::*;
