// SPDX-License-Identifier: AGPL-3.0-or-later
//! Close the executions of a batch that has other claims too. Consecutive
//! executions go into one proof as long as they fit its room, and each such
//! proof is taken in by a closing of its own. The other claims keep their order.

use super::super::{
    Ledger, Root, StepError, ZERO,
    claims::Claim,
    closing::{Shown, closing_book},
    fold::{Child, Keys},
    h,
    last_wire::{LastOpening, LastWireProof},
    sbpf_evidence_book::{PostedRun, Stretch},
};
use super::{Engine, Executed, MAX_TRANSACTIONS, supports};
use crate::{
    sem_vm::{SemExecution, SemTileCounts, SemVmProgram},
    solana_squared::evidence::Chain,
};

/// The book that proves executions, with the room its registered key is of.
#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub chain: &'a Chain,
    /// The ledger that the closed proof begins with, a fold's by its first batch: where a program is found that was deployed after the chain's name was made.
    pub first: &'a Ledger,
    pub program: &'static SemVmProgram,
    pub room: &'a SemTileCounts,
}

impl Evidence<'_> {
    /// The book's run on these executions if it fits the room. `None` where
    /// it is too large for one proof, and an error where the book refuses it.
    fn run(&self, before: Root, runs: &[PostedRun], claims: &[Claim]) -> Result<Option<SemExecution>, StepError> {
        let exec = Stretch::new(self.chain, self.first, before, runs, claims)?.execute(self.program)?;
        Ok(SemTileCounts::of(&exec).fits(self.room).then_some(exec))
    }

    /// Whether this one execution has a proof under the registered key. It is
    /// asked before a message is in a batch: afterwards the batch has to settle.
    pub fn provable(&self, run: &PostedRun, slot: u64) -> Result<(), StepError> {
        let one = std::slice::from_ref(run);
        self.run(ZERO, one, &[run.claim(slot)])?.map(drop).ok_or(StepError::Shape("an execution larger than the room of its proof"))
    }
}

/// The accumulator over the claims `of`, as the batch's proof has it.
fn chained(inst: &Root, claims: &[Claim], of: &[usize]) -> Result<Root, StepError> {
    of.iter().try_fold(ZERO, |acc, &i| Ok(h(acc, claims[i].digest(inst).ok_or(StepError::Shape("a claim without a digest"))?)))
}

/// How many of the executions from `runs[0]` on follow one another among the claims `left`, from the place `at` on.
fn together(left: &[usize], at: usize, runs: &[(usize, PostedRun)]) -> usize {
    if runs[0].1.failed_call() {
        return 1;
    }
    left[at..].iter().zip(runs).take(MAX_TRANSACTIONS).take_while(|(claim, run)| **claim == run.0 && !run.1.failed_call()).count()
}

/// Close `runs`, each with the place of its claim among `claims`, over the proof `child` of the batch.
/// Returns the closed proof and the places of the claims that it still has.
pub fn close_runs(
    keys: &Keys,
    evidence: &Evidence<'_>,
    inst: &Root,
    claims: &[Claim],
    child: Child,
    runs: &[(usize, PostedRun)],
    entropy: impl FnMut() -> [u8; 32],
) -> Result<(Child, Vec<usize>), StepError> {
    close_with(keys, evidence.program, evidence.room, |b, r, c| evidence.run(b, r, c), inst, claims, child, runs, entropy)
}

/// The same closing over the stateless worker's checked batch input.
#[cfg(feature = "sbpf-loader")]
pub fn close_checked(
    keys: &Keys,
    first: &super::super::program_witness::Programs,
    inst: &Root,
    claims: &[Claim],
    child: Child,
    runs: &[(usize, PostedRun)],
    entropy: impl FnMut() -> [u8; 32],
) -> Result<(Child, Vec<usize>), StepError> {
    use super::super::sbpf_evidence_book::{room, sbpf_evidence_book};
    let (program, room) = (sbpf_evidence_book(), room());
    close_with(keys, program, &room, |before, r, c| {
        let exec = Stretch::from_programs(first, before, r, c)?.execute(program)?;
        Ok(SemTileCounts::of(&exec).fits(&room).then_some(exec))
    }, inst, claims, child, runs, entropy)
}

fn close_with(
    keys: &Keys,
    program: &'static SemVmProgram,
    room: &SemTileCounts,
    run: impl Fn(Root, &[PostedRun], &[Claim]) -> Result<Option<SemExecution>, StepError>,
    inst: &Root,
    claims: &[Claim],
    mut child: Child,
    runs: &[(usize, PostedRun)],
    mut entropy: impl FnMut() -> [u8; 32],
) -> Result<(Child, Vec<usize>), StepError> {
    if !supports(keys, Engine::Sparse) {
        return Err(StepError::Shape("no registered key of execution proofs"));
    }
    if child.claims.len() != claims.len() || runs.windows(2).any(|w| w[0].0 >= w[1].0) {
        return Err(StepError::Shape("executions out of the order of the batch's claims"));
    }
    let mut left: Vec<usize> = (0..claims.len()).collect();
    let mut rest = runs;
    while let Some((first, _)) = rest.first() {
        let at = left.binary_search(first).map_err(|_| StepError::Shape("an execution of no claim"))?;
        let before = chained(inst, claims, &left[..at])?;
        let mut n = together(&left, at, rest);
        let (exec, of) = loop {
            let some: Vec<PostedRun> = rest[..n].iter().map(|r| r.1.clone()).collect();
            let of = &claims[*first..first + n];
            match run(before, &some, of)? {
                Some(exec) => break (exec, of),
                None if n == 1 => return Err(StepError::Shape("an execution larger than the room of its proof")),
                None => n = n.div_ceil(2),
            }
        };
        let proof = LastWireProof::of(program, exec, LastOpening::ROOM, room, entropy())?;
        let by = Executed::new(Engine::Sparse, *inst, before, of, proof)?;
        let mut shown = vec![Shown::Left; left.len() + 1 - n];
        shown[at] = Shown::Executed(&by);
        child = closing_book().prove_child(inst, keys, &child, &shown, entropy())?;
        left.drain(at..at + n);
        rest = &rest[n..];
    }
    Ok((child, left))
}
