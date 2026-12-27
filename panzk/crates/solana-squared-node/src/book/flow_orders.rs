// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a draft keeps of the orders of the flow curve, so that one more order costs it what an order is and not what all the orders before it are.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Index;

use panzk_zkvm::solana_squared::flow_keeper::KeeperFillCap;
use panzk_zkvm::solana_squared::shielded_amm::Hash;

/// Things that spend two notes each, in the order in which they came. One that is taken out leaves its place empty: the others keep theirs, none is moved, and the
/// first that spends a note is found by the note. [`Self::close`] puts those that are left next to one another, which is the list that removing each of the others
/// at once had made.
pub(super) struct Orders<T> {
    all: Vec<Option<([Hash; 2], T)>>,
    live: usize,
    /// Each note that one of them spends, with its place.
    spends: BTreeSet<(Hash, usize)>,
}

impl<T> Orders<T> {
    pub(super) fn new() -> Self {
        Orders { all: vec![], live: 0, spends: BTreeSet::new() }
    }

    /// How many are in.
    pub(super) fn len(&self) -> usize {
        self.live
    }

    pub(super) fn is_empty(&self) -> bool {
        self.live == 0
    }

    /// Those that are in, the first that came first.
    pub(super) fn iter(&self) -> impl Iterator<Item = &T> {
        self.all.iter().flatten().map(|x| &x.1)
    }

    /// Their places, in that order.
    pub(super) fn places(&self) -> impl Iterator<Item = usize> + '_ {
        self.all.iter().enumerate().filter_map(|(i, x)| x.is_some().then_some(i))
    }

    /// One more, after the others, that spends `notes`.
    pub(super) fn push(&mut self, notes: [Hash; 2], x: T) {
        let at = self.all.len();
        self.spends.extend(notes.map(|n| (n, at)));
        self.all.push(Some((notes, x)));
        self.live += 1;
    }

    /// The place of the first that spends one of `notes`.
    pub(super) fn spending(&self, notes: &[Hash]) -> Option<usize> {
        notes.iter().filter_map(|n| self.spends.range((*n, 0)..=(*n, usize::MAX)).next()).map(|x| x.1).min()
    }

    /// Take out the one at `at`.
    pub(super) fn take(&mut self, at: usize) -> T {
        let (notes, x) = self.all[at].take().expect("an order that is in");
        for n in notes {
            self.spends.remove(&(n, at));
        }
        self.live -= 1;
        x
    }

    /// Put those that are in next to one another: from here on the place of each is its number among them.
    pub(super) fn close(&mut self) {
        if self.live == self.all.len() {
            return;
        }
        self.all.retain(Option::is_some);
        self.spends = self.all.iter().enumerate().flat_map(|(at, x)| x.as_ref().expect("an order that is in").0.map(|n| (n, at))).collect();
    }
}

impl<T> Index<usize> for Orders<T> {
    type Output = T;

    fn index(&self, at: usize) -> &T {
        &self.all[at].as_ref().expect("an order that is in").1
    }
}

/// What a node was given to pay orders of the flow curve by, each by its escrow note and until the order's last slot.
#[derive(Default)]
pub(crate) struct Caps {
    of: BTreeMap<Hash, (KeeperFillCap, u64)>,
    /// The same by the slot each ends in, so that those which are over are found without looking at the others.
    ends: BTreeSet<(u64, Hash)>,
}

impl Caps {
    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool {
        self.of.is_empty()
    }

    pub(crate) fn get(&self, note: &Hash) -> Option<&(KeeperFillCap, u64)> {
        self.of.get(note)
    }

    pub(crate) fn contains_key(&self, note: &Hash) -> bool {
        self.of.contains_key(note)
    }

    /// Keep `cap` for the order of `note` until the slot `until`, and none that ended before `slot`.
    pub(crate) fn keep(&mut self, slot: u64, note: Hash, cap: KeeperFillCap, until: u64) {
        while let Some(&(end, over)) = self.ends.first()
            && end < slot
        {
            self.ends.pop_first();
            self.of.remove(&over);
        }
        if let Some((_, was)) = self.of.insert(note, (cap, until)) {
            self.ends.remove(&(was, note));
        }
        self.ends.insert((until, note));
    }
}
