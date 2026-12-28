// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches as leaves of the cycle, and the join of two spans of them.
//!
//! A leaf's rows check a batch's proof over `GF(2^320)` (`PanZk.Zkvm.CycleLeafWires`) and state its span ([`span`]). The Join
//! program is Lean's `PanZk.Zkvm.CycleSpan.joinSpan`; [`join_trace`] is its witness, which has the blocks of the right span's three lists.
use dsig_binfield::BinExt;

use super::last_wire::{LastOpening, LastWireProof};
use super::{Batch, Ledger, Root, StepError, ZERO, h, step_book};
use crate::sem_vm::{SemTileCounts, SemVmStatement};

/// Words of a span: the instance, the roots before and after, the actions, and the digests of the claims, the entries and the exits.
pub const WIDTH: usize = 25;
/// Blocks of each list that a join takes in (Lean `most`).
pub const MOST: usize = 6;

/// The span that a batch's statement says.
pub fn span(s: &SemVmStatement) -> Vec<u64> {
    [&s.args[..], &s.pre_root, &s.settled_root, &s.outs].concat()
}

/// A batch's proof for a leaf, with the blocks that its claims, entries and exits are hashed from.
#[derive(Clone, Debug)]
pub struct SpanProof {
    pub proof: LastWireProof<BinExt>,
    pub lists: [Vec<Root>; 3],
}

impl Batch {
    /// Close the batch with a proof for a leaf of the cycle in a room of the counts `room`, and the ledger after it.
    pub fn prove_span(self, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(SpanProof, Ledger), StepError> {
        let claims = self.claims.iter().map(|c| c.digest(&self.inst)).collect::<Option<_>>().ok_or(StepError::Shape("a claim without a digest"))?;
        let lists = [
            claims,
            self.deposits.iter().flat_map(|x| x.blocks(1)).collect(),
            self.exits.iter().flat_map(|x| x.blocks(2)).collect(),
        ];
        let proof = LastWireProof::over(step_book(), self.run()?, LastOpening::CYCLE, room, entropy)?;
        Ok((SpanProof { proof, lists }, self.ledger))
    }
}

/// The trace of `joinSpan` for the span `left` and then `right`, whose lists have the blocks `lists`.
pub fn join_trace(left: &[u64], right: &[u64], lists: &[Vec<Root>; 3]) -> Result<Vec<u64>, StepError> {
    if left.len() != WIDTH || right.len() != WIDTH || lists.iter().any(|l| l.len() > MOST) {
        return Err(StepError::Shape("two spans, and lists that a join has room for"));
    }
    let four = |s: &[u64], i: usize| -> Root { s[i..i + 4].try_into().expect("four words") };
    let mut slots = Vec::new();
    let mut joined = [&left[..8], &right[8..12], &[left[12].wrapping_add(right[12])]].concat();
    for (l, blocks) in lists.iter().enumerate() {
        let (mut zero, mut on) = (ZERO, four(left, 13 + 4 * l));
        for i in 0..MOST {
            let (there, block) = blocks.get(i).map_or((0, ZERO), |b| (1 << 63, *b));
            let hashed = [h(zero, block), h(on, block)];
            if there != 0 {
                [zero, on] = hashed;
            }
            slots.extend(block.into_iter().chain([there]).chain(hashed.into_iter().flatten()).chain(zero).chain(on));
        }
        joined.extend(on);
    }
    Ok([left, right, &joined, &ZERO, &slots].concat())
}
