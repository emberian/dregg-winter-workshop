// SPDX-License-Identifier: AGPL-3.0-or-later
//! A closing that Solana checks itself.
//!
//! The program is the closing's with its keys in it (Lean `Closing.closingBookOf (some keys)`), so its statement is a batch's, word for word but for where the run
//! starts, and a vault settles by it as by a batch's proof. The batch whose last claims it takes in needs no root over it. It is no child of anything. A batch
//! that closes in more than one step has the ordinary closings under it, and only its last is of this kind.

use super::super::fold::{Child, Keys, any_batch};
use super::super::l1::{L1Proof, Opening1, Programs, shape_files_of_run};
use super::super::{Root, StepError};
use super::{ClosingBook, Shown};
use crate::sem_vm::{SemExecution, SemTileCounts, SemVmProgram, StateAbi};

/// The room of L1 whose proofs these are ([`ClosingBook::prove_l1`]).
pub const ROOT: &str = "closing";
pub const ROOT_BOOK: &str = "solana_squared_closing_root.semstate";

/// The counts of these proofs: a batch of the room `open` with the proofs of its orders and of their market, or with one of anything smaller. The table has `2^31` bits,
/// a root's, where an ordinary closing ([`super::room`]) has twice that for three batches or two folds. What does not fit is closed there and has a root.
pub fn room() -> SemTileCounts {
    let mut activations = vec![3, 21_584, 3_096, 3_060, 40, 32_544, 131_400, 2_944, 9];
    activations.extend([1, 256, 1, 1, 96, 3, 1, 1, 1, 3, 1, 1, 1]);
    SemTileCounts { activations, arena_words: 1_776_640, hash_ops: 256 }
}

impl ClosingBook {
    /// The closing that Lean emitted for `keys` (`artifacts/sem_vm/solana_squared_closing_root.semstate`). A run of it under others is refused.
    /// Proofs refer to their program, so it is kept until the process ends.
    pub fn read_root(sem_vm: &std::path::Path, keys: &Keys) -> Result<&'static Self, String> {
        let path = sem_vm.join(ROOT_BOOK);
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e} (scripts/emit-all panzk/solana-squared-closing-root)", path.display()))?;
        let program = SemVmProgram::from_lean_state_book_bytes(&bytes).map_err(|e| format!("{e:?}"))?;
        if program.state_abi() != Some(StateAbi { nargs: 4, nouts: 13 }) || program.regions().len() != room().activations.len() {
            return Err(format!("{}: not a closing with its keys", path.display()));
        }
        Ok(Box::leak(Box::new(ClosingBook { program, fixed: Some(keys.digest()) })))
    }

    /// Prove for L1 what the proof of a batch says of the instance `inst`, with those of its claims that `shown` shows: a proof in the room [`ROOT`].
    pub fn prove_l1(&'static self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>], opening: Opening1, entropy: [u8; 32]) -> Result<L1Proof, StepError> {
        self.prove_l1_if_it_fits(inst, keys, batch, shown, opening, entropy)?.ok_or(StepError::Shape("more than one proof for L1 takes in"))
    }

    /// [`Self::prove_l1`], or nothing where the proofs need more than one has room for. That is known from the run, before anything is proved.
    pub fn prove_l1_if_it_fits(&'static self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>], opening: Opening1, entropy: [u8; 32]) -> Result<Option<L1Proof>, StepError> {
        let Some(exec) = self.fitting(inst, keys, batch, shown)? else { return Ok(None) };
        Ok(Some(L1Proof::of(&self.program, exec, opening, &room(), entropy)?))
    }

    /// The run of [`Self::prove_l1`], or nothing when it needs more than [`room`] has. This proves nothing and takes a fraction of a second.
    pub fn fitting(&self, inst: &Root, keys: &Keys, batch: &Child, shown: &[Shown<'_>]) -> Result<Option<SemExecution>, StepError> {
        if self.fixed != Some(keys.digest()) {
            return Err(StepError::Shape("no closing with these keys"));
        }
        let exec = self.run(inst, keys, batch, shown)?;
        Ok(SemTileCounts::of(&exec).fits(&room()).then_some(exec))
    }

    /// What `ssq-l1-emit` reads of the room [`ROOT`]. The shape is of the room's counts, so a batch that leaves no claim has it.
    pub fn root_shape_files(&'static self, keys: &Keys) -> Result<Vec<(&'static str, String)>, StepError> {
        let (inst, child) = any_batch()?;
        Ok(shape_files_of_run(&self.program, self.run(&inst, keys, &child, &[])?, &room())?)
    }

    /// The key under which L1 checks these, given the room's programs: read off a proof, at the target that a root's proofs have ([`super::super::fold::FoldBook::root_key`]).
    pub fn root_key(&'static self, keys: &Keys, programs: &Programs) -> Result<Vec<u64>, StepError> {
        let (inst, child) = any_batch()?;
        Ok(self.prove_l1(&inst, keys, &child, &[], Opening1::EVERYDAY, [4; 32])?.key(programs)?)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::last_wire::tests::descriptor;
    use super::super::{FixedDemand, closing_book};
    use super::*;

    /// The room is of a table of `2^31` bits, and has what the proofs of a batch, of its orders and of a market need together, or of a batch and a note box.
    #[test]
    fn half_a_closing_holds_a_batch_and_its_market() {
        let (program, room) = (closing_book().program(), room());
        assert_eq!(program.build_plain_layout(&program.shape_in_room(&room)).unwrap().committed_vars(), 31);
        for parts in [&["open", "orders", "cpmm"][..], &["open", "note_box"]] {
            let all: Vec<FixedDemand> = parts.iter().map(|n| FixedDemand::of(&descriptor(n)).unwrap()).collect();
            let lanes: Vec<usize> = (0..9).map(|i| all.iter().map(|d| d.lanes[i]).sum()).collect();
            let words: usize = all.iter().map(|d| d.arena_words).sum();
            assert!(lanes.iter().zip(&room.activations).all(|(n, m)| n <= m) && words + 4_096 <= room.arena_words, "{parts:?}: {lanes:?}, {words} words");
        }
    }
}
