// SPDX-License-Identifier: AGPL-3.0-or-later
//! Measure the room a growing batch needs by running only its new items.

use super::{Arc, Batch, FUEL, Ledger, OnceLock, ProvingTape, StepError, step_book};
use crate::sem_vm::SemTileCounts;

/// The last successful measurement. A batch only appends, and try_append
/// restores this cursor along with the ledger and advice on a refusal.
pub(super) struct Prefix {
    ledger: Ledger,
    tape: usize,
    far: usize,
    refs: usize,
    far_refs: usize,
    counts: SemTileCounts,
}

fn fuel(counts: &SemTileCounts) -> u64 {
    counts.activations.iter().zip(step_book().regions()).map(|(&n, r)| n as u64 * r.cost).sum()
}

impl Batch {
    /// Measure the batch as one run. Between complete actions the next item
    /// depends only on the ledger and instance (BatchSpan.lean, Run.same).
    /// The output chains are accumulated without branching on their values.
    /// Each item uses whole four-word blocks. Digest allocations are aligned
    /// to a block, including the first allocation of the halt region.
    pub fn tile_counts(&mut self) -> Result<SemTileCounts, StepError> {
        let counts = if let Some(p) = self.measured.as_deref() {
            if p.tape == self.tape.len() {
                return Ok(p.counts.clone());
            }
            // Undo the same relocation as ProvingTape::push, including
            // pointers between levels of a nested account path.
            let mut next = Batch::new(self.inst, &p.ledger);
            next.tape.extend_from_slice(&self.tape[p.tape..]);
            next.far.extend_from_slice(&self.far[p.far..]);
            for &at in &self.refs[p.refs..] {
                let i = at - p.tape + ProvingTape::HEADER;
                next.tape[i] -= p.far as u64;
                next.refs.push(i);
            }
            for &at in &self.far_refs[p.far_refs..] {
                let i = at - 4 * p.far;
                next.far.as_flattened_mut()[i] -= p.far as u64;
                next.far_refs.push(i);
            }
            next.ledger = self.ledger.clone();
            let mut counts = next.measure()?;
            // One entry, header, end tag and halt for the combined run.
            // Measure that fixed cost from the loaded book itself.
            static EMPTY: OnceLock<Result<SemTileCounts, StepError>> = OnceLock::new();
            let empty = EMPTY.get_or_init(|| Batch::new([0; 4], &Ledger::default()).measure()).as_ref().map_err(Clone::clone)?;
            for ((n, before), fixed) in counts.activations.iter_mut().zip(&p.counts.activations).zip(&empty.activations) {
                *n += before - fixed;
            }
            counts.arena_words += p.counts.arena_words - empty.arena_words;
            counts.hash_ops += p.counts.hash_ops - empty.hash_ops;
            // The suffix ran with fresh fuel. The whole batch gets one budget.
            if fuel(&counts) > FUEL {
                return Err(StepError::Refused);
            }
            counts
        } else {
            self.measure()?
        };
        self.measured = Some(Arc::new(Prefix {
            ledger: self.ledger.clone(),
            tape: self.tape.len(),
            far: self.far.len(),
            refs: self.refs.len(),
            far_refs: self.far_refs.len(),
            counts: counts.clone(),
        }));
        Ok(counts)
    }

    fn measure(&self) -> Result<SemTileCounts, StepError> {
        #[cfg(test)]
        ITEM_WORDS.set(ITEM_WORDS.get() + self.tape.len() - ProvingTape::HEADER + 4 * self.far.len());
        Ok(SemTileCounts::of(&self.run()?))
    }
}

#[cfg(test)]
thread_local! {
    static ITEM_WORDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[test]
fn prefix_room_matches_whole_runs_and_rewinds_on_refusal() {
    use super::{Auth, Moves, StepLeg, Transaction, l1::SHARING};
    let mut b = Batch::new([1; 4], &Ledger::default());
    let check = |b: &mut Batch| {
        let exec = b.proving_tape().run().unwrap();
        let full = SemTileCounts::of(&exec);
        assert_eq!(fuel(&full), FUEL - exec.statement.fuel_out);
        let words = |tape, far| tape - ProvingTape::HEADER + 4 * far;
        let prior = b.measured.as_ref().map_or(0, |p| words(p.tape, p.far));
        let start = ITEM_WORDS.get();
        assert_eq!(b.tile_counts().unwrap(), full);
        assert_eq!(b.tile_counts().unwrap(), full);
        assert_eq!(ITEM_WORDS.get() - start, words(b.tape.len(), b.far.len()) - prior);
    };
    ITEM_WORDS.set(0);
    check(&mut b);
    let mut old = 0;
    for _ in 0..64 {
        b.tick();
        check(&mut b);
        old += b.tape.len() - ProvingTape::HEADER;
    }
    assert_eq!((old, ITEM_WORDS.get()), (8320, 256));

    b.deposit(SHARING.0, 5).unwrap();
    check(&mut b);
    let prefix = b.proving_tape();
    assert_eq!(b.try_append(|trial| {
        trial.deposit(SHARING.1, 7).unwrap();
        check(trial);
        Err("no room")
    }), Err("no room"));
    assert_eq!(b.proving_tape(), prefix);
    check(&mut b);
    b.deposit(SHARING.1, 8).unwrap();
    check(&mut b);
    let vk = [23; 4];
    b.register(vk).unwrap();
    let key = b.create(vk, None, [11; 4], 0).unwrap();
    check(&mut b);
    for i in 1..=3 {
        let leg = StepLeg { key, commitment: [i; 4], moves: Moves::lamports(0), auth: Auth::Claimed };
        b.transaction(&Transaction { salt: [i; 4], legs: vec![leg], ..Transaction::default() }).unwrap();
        check(&mut b);
    }
}
