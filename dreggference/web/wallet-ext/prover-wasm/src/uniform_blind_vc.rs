// SPDX-License-Identifier: AGPL-3.0-or-later
//! The engine's credential circuit, its witness, prover and verifier: `panzk_zkvm::uniform_blind_vc` without an issuer's eras.

use dsig_slab::slab_circuit::SlabCircuitError;

/// What the engine's revocation wheel may refuse. A holder has no wheel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClockWheelError {}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatelessGapError {}

#[path = "../../../../../panzk/crates/panzk-zkvm/src/uniform_blind_vc/holder.rs"]
#[allow(dead_code)]
mod holder;
#[cfg(feature = "spends")]
#[path = "../../../../../panzk/crates/panzk-zkvm/src/uniform_blind_vc/presentation.rs"]
#[allow(dead_code)]
mod presentation;
pub use holder::*;
#[cfg(feature = "spends")]
pub use presentation::*;
