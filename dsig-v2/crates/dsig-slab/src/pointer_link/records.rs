// SPDX-License-Identifier: AGPL-3.0-or-later
//! The records of a target found by their values, for the prover that fills a link's pointers.
//!
//! Open addressing over the records where they lie in the table: a slot has a record's place among all records and some bits of its
//! hash, and what it stands for is read from the table's words, so a record costs two slots of eight bytes and no allocation. All
//! threads enter records at once. A slot, once taken, keeps its record's values for good and only passes to an earlier record of the same
//! values, so each value ends at the first record that has it, whichever thread came first and whatever the hash's seed is.

use core::hash::{BuildHasher, Hasher};
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use dsig_field::par;

use super::{LinkTarget, TargetPart};
use crate::layout::SegId;

/// Bits of a slot that say the record, counted from one: a target has at most `2^32` entries. The others are of its hash.
const PLACE: u32 = 33;

struct Part<'a> {
    of: &'a TargetPart,
    words: &'a [u64],
    /// The place of its first record among all, the parts in the target's order.
    from: usize,
    /// Its first entry, as pointers count them.
    entry: usize,
}

impl Part<'_> {
    #[inline]
    fn values(&self, j: usize) -> impl Iterator<Item = u64> + '_ {
        (0..self.of.columns.len()).map(move |c| self.words[self.of.word_of(c, j)])
    }
}

pub(super) struct Records<'a> {
    parts: Vec<Part<'a>>,
    slots: Vec<AtomicU64>,
    seed: [u64; 2],
}

/// Both halves of a product, as one word.
#[inline]
fn folded(a: u64, b: u64) -> u64 {
    let p = u128::from(a) * u128::from(b);
    p as u64 ^ (p >> 64) as u64
}

impl<'a> Records<'a> {
    /// Every record of `t`, whose segments' words `read` gives.
    pub(super) fn new(t: &'a LinkTarget, read: impl Fn(SegId) -> &'a [u64]) -> Self {
        let (_, first) = t.placement();
        let mut count = 0usize;
        let parts: Vec<Part> = t
            .parts
            .iter()
            .zip(first)
            .map(|(of, entry)| {
                let from = count;
                count += 1 << of.entry_vars;
                Part { of, words: read(of.seg), from, entry }
            })
            .collect();
        // The values of a table may be somebody else's choice: with a seed they cannot know, they choose no long chains.
        let random = std::collections::hash_map::RandomState::new();
        let seed = [0u64, 1].map(|i| {
            let mut h = random.build_hasher();
            h.write_u64(i);
            h.finish() | 1
        });
        let slots = par::map_range((2 * count).next_power_of_two(), 1 << 14, |_| AtomicU64::new(0));
        let of = Self { parts, slots, seed };
        for part in &of.parts {
            par::fold_range(1 << part.of.entry_vars, 1 << 11, || (), |(), j| of.enter(part, j), |(), ()| ());
        }
        of
    }

    #[inline]
    fn hash(&self, values: impl Iterator<Item = u64>) -> u64 {
        values.fold(self.seed[0], |h, v| folded(h ^ v, self.seed[1]).rotate_left(23))
    }

    /// The part of the record at `place`, and which of its records it is.
    #[inline]
    fn at(&self, place: usize) -> (&Part<'a>, usize) {
        let part = self.parts.iter().rev().find(|p| p.from <= place).expect("the first part starts at 0");
        (part, place - part.from)
    }

    /// Whether `slot`, which is taken, has a record of these values, whose hash is `h`.
    #[inline]
    fn has(&self, slot: u64, h: u64, values: impl Iterator<Item = u64>) -> bool {
        slot >> PLACE == h >> PLACE && {
            let (part, j) = self.at((slot & ((1 << PLACE) - 1)) as usize - 1);
            part.values(j).eq(values)
        }
    }

    fn enter(&self, part: &Part, j: usize) {
        let h = self.hash(part.values(j));
        let mine = (h >> PLACE << PLACE) | (part.from + j + 1) as u64;
        let mut at = h as usize & (self.slots.len() - 1);
        loop {
            let mut slot = self.slots[at].load(Relaxed);
            if slot == 0 {
                match self.slots[at].compare_exchange(0, mine, Relaxed, Relaxed) {
                    Ok(_) => return,
                    Err(taken) => slot = taken,
                }
            }
            if self.has(slot, h, part.values(j)) {
                // Equal but for the place, so the least is the first record's.
                if mine < slot {
                    self.slots[at].fetch_min(mine, Relaxed);
                }
                return;
            }
            at = (at + 1) & (self.slots.len() - 1);
        }
    }

    /// The entry of the first record of these values.
    pub(super) fn find(&self, values: impl Iterator<Item = u64> + Clone) -> Option<usize> {
        let h = self.hash(values.clone());
        let mut at = h as usize & (self.slots.len() - 1);
        loop {
            let slot = self.slots[at].load(Relaxed);
            if slot == 0 {
                return None;
            }
            if self.has(slot, h, values.clone()) {
                let (part, j) = self.at((slot & ((1 << PLACE) - 1)) as usize - 1);
                return Some(part.entry + j);
            }
            at = (at + 1) & (self.slots.len() - 1);
        }
    }
}
