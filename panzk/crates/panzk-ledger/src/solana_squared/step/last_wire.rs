// SPDX-License-Identifier: AGPL-3.0-or-later
//! Last-wire adapters for batches and L1 rooms.
pub use panzk_orders::solana_squared::step::last_wire::*;
use super::l1::Room;
use super::{Batch, Ledger, StepError, step_book};
use crate::sem_vm::{SemField, SemTileCounts};

pub mod hiding;
impl Batch {
    /// Close the batch with a proof for the last proof in a room of the counts `room`, and the ledger after it.
    pub fn prove_last_wire(self, opening: LastOpening, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(LastWireProof, Ledger), StepError> {
        Ok((LastWireProof::of(step_book(), self.run()?, opening, room, entropy)?, self.ledger))
    }
}

impl Room {
    /// What the Lean emitter reads of the room's proofs under `opening`, `(name, text)`: the files of [`Room::shape_files`], of a proof
    /// with this opening, and in `shape.txt` the opening's own numbers ([`LastWireProof::files`]).
    pub fn last_wire_files(&self, opening: LastOpening) -> Result<Vec<(&'static str, String)>, StepError> {
        Ok(self.last_wire_proof::<E>(opening)?.files()?)
    }

    /// The proof over `F` of the room's fullest batch, whose files these are.
    pub fn last_wire_proof<F: SemField>(&self, opening: LastOpening) -> Result<LastWireProof<F>, StepError> {
        let exec = self.full()?.run()?;
        // Recursive children use the same split allowance as direct proofs in this room.
        let counts = super::l1::counts_with_splits(&exec, self.shared)?;
        Ok(LastWireProof::over(step_book(), exec, opening, &counts, [0; 32])?)
    }
}

#[cfg(test)]
#[path = "last_wire_tests.rs"]
pub(crate) mod tests;
