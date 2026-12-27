// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compose an ordered batch with the execution book. Each proof receives the
//! accumulator at the start of its own stretch, even after earlier closings.

use super::super::{
    Batch, Ledger, StepError, ZERO,
    closing::{Shown, closing_book},
    fold::{Child, Keys},
    sbpf_evidence_book::{PostedRun, Stretch},
};
use super::{Engine, Executed, MAX_TRANSACTIONS, supports};
use crate::{
    sem_vm::{SemTileCounts, SemVmProgram},
    solana_squared::evidence::Chain,
};

/// This producer accepts a batch of posted executions only. After each
/// closing the remaining claims are again hashed from zero. A nonempty
/// residual digest is never handed to settlement.
pub fn close_posts(
    keys: &Keys,
    chain: &Chain,
    program: &'static SemVmProgram,
    room: &SemTileCounts,
    batch_room: &str,
    batch: Batch,
    runs: &[PostedRun],
    mut entropy: impl FnMut() -> [u8; 32],
) -> Result<(Child, Ledger), StepError> {
    if runs.is_empty() || runs.len() != batch.claims().len() || !supports(keys, Engine::Sparse) {
        return Err(StepError::Shape("expected one posted run per execution and a sparse descriptor"));
    }
    let inst = *batch.instance();
    let tape = batch.proving_tape();
    let mut child = tape.prove_child(batch_room, entropy())?;
    for (group, claims) in runs.chunks(MAX_TRANSACTIONS).zip(batch.claims().chunks(MAX_TRANSACTIONS)) {
        let proof = Stretch::new(chain, ZERO, group, claims)?.prove(program, room, entropy())?;
        let by = Executed::new(Engine::Sparse, inst, ZERO, claims, proof)?;
        let left = child
            .claims
            .len()
            .checked_sub(group.len())
            .ok_or(StepError::Shape("short claim chain"))?;
        let mut shown = vec![Shown::Left; left + 1];
        shown[0] = Shown::Executed(&by);
        child = closing_book().prove_child(&inst, keys, &child, &shown, entropy())?;
    }
    if !child.claims.is_empty() || child.statement().outs.get(1..5) != Some(ZERO.as_slice()) {
        return Err(StepError::Shape("execution claims remain"));
    }
    Ok((child, batch.ledger().clone()))
}
