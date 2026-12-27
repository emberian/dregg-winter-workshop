// SPDX-License-Identifier: AGPL-3.0-or-later
//! Horizon-routed nullifiers on a power-of-two epoch ladder (Lean `PanZk.Pool.RoutedNullifiers`).
//!
//! A note has one nullifier per ladder block: block `(l, j)`, `l <= L`, covers the epochs
//! `[j 2^l, (j + 1) 2^l)`, and the note's value there is [`routed_nullifier`]`(nk, l, j)`. A spend
//! mined in epoch `e` is routed into the block `(l, e >> l)` of every level. A block's values form a
//! sorted-gap tree ([`SortedGapTree`]); when the block's last epoch ends the validator keeps only its
//! root.
//!
//! A spend built at horizon `h` shows that its note was unspent in `[born, h)` by one interval
//! opening `lo < nf < hi` per block of [`cover`]`(L, born, h)` against the closed roots, at most
//! `2 m` openings for an age below `2^m`, `m <= L` (Lean `cover_length_le`), and one more for each `2^L` epochs of an age past that
//! (`cover_length_any`). The epochs `[h, c]`, `c <= h + 1`,
//! are checked against the level-0 value sets of the two active epochs, which the validator holds
//! ([`RoutedVerifier`]). The block of level 0 of an epoch holds the same values as its set, so whoever has that block's root asks it
//! instead ([`RoutedVerifier::accept_opened`]): the state's digest is of the sets' digests, not of the sets. The open block of every level `0..=L` is held as a root and a next free slot,
//! advanced by insertion witnesses ([`verify_insert`], the Rust form of Lean
//! `SortedGapNft.verifyBatchInsert`) that whoever keeps the full trees ([`RoutedArchive`]) supplies.
//! A closed block is a value in a [`Trie`] keyed by the block, so a part of the state that answers
//! for the blocks one leg touches is enough to check it ([`RoutedVerifier::prune`]).
//!
//! The validator is Lean `PanZk.Pool.RoutedNullifiers.Step.VState`: [`RoutedVerifier::accept`] is
//! `acceptsB`, [`RoutedVerifier::commit`] is `recordSpend` behind `levelOk`, and
//! [`RoutedVerifier::end_epoch`] is `stepAdvance`. `honestView_insert_preserved` and `honestView_rollover_preserved` show that these keep
//! the state the honest one for the history of accepted spends, and `honestView_trace_sound` that
//! along any sequence of them no note is spent twice without a hash collision.
//!
//! Here the note key and its openings are in the clear ([`SpendTx`]): this is the ladder of a nullifier that is public already, as
//! the one a `DRGPOOL5` spend publishes is (`shielded_amm`). Its `born` is the account's first epoch in every spend
//! ([`RoutedVerifier::accept`]), so the blocks it opens are the same for all spends of an epoch and say nothing of the note. A
//! wallet that wants to know whether its own nullifiers were spent takes whole epochs ([`ObliviousSync`]) and names none. A note whose key, birth epoch, slot and openings stay with its owner is
//! spent by one hiding proof of all the above ([`hiding`], Lean `PanZk.Pool.RoutedNullifiersSlab`).

#[cfg(feature = "full")]
pub mod hiding;

use std::collections::HashMap;
use std::sync::Arc;

use dsig_field::keccak::{cmp_digest50, turboshake256};
use dsig_sheetpan::sorted_gap_nft::{
    BatchInsertStatement, BatchInsertWitness, Digest50, GapLeaf, GapRun, SlotUpdateWitness, SortedGapTree, merkle_root_from_path,
};

use super::tree::{Trie, value_hash};
use crate::bushel_host::digest50;

use core::cmp::Ordering;

/// Ladder block `(level, run)`: the epochs `[run 2^level, (run + 1) 2^level)` (Lean `Block`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Block {
    pub level: u32,
    pub run: u64,
}

impl Block {
    pub fn start(&self) -> u64 {
        self.run << self.level
    }
    pub fn stop(&self) -> u64 {
        (self.run + 1) << self.level
    }
    pub fn contains(&self, e: u64) -> bool {
        e >> self.level == self.run
    }

    /// The block's key in the map of closed roots.
    pub fn key(&self) -> [u8; 50] {
        let mut k = [0u8; 50];
        k[..8].copy_from_slice(b"DRG-RNB1");
        k[8..12].copy_from_slice(&self.level.to_le_bytes());
        k[12..20].copy_from_slice(&self.run.to_le_bytes());
        k
    }
}

/// The blocks that ending the epochs `from..to` closes, in order (Lean `closing` of each).
pub fn closing(levels: u32, from: u64, to: u64) -> Vec<Block> {
    (from..to)
        .flat_map(|c| (0..=levels).filter(move |l| (c + 1) % (1u64 << l) == 0).map(move |l| Block { level: l, run: c >> l }))
        .collect()
}

/// At each boundary take the largest aligned block that fits in the remaining interval.
/// This walks the ascending and descending parts of Lean's cover without building a list.
fn cover_blocks(levels: u32, mut at: u64, h: u64) -> impl Iterator<Item = Block> {
    assert!(at <= h, "cover of a reversed interval");
    std::iter::from_fn(move || {
        if at == h {
            return None;
        }
        let level = levels.min(at.trailing_zeros()).min((h - at).ilog2());
        let run = at >> level;
        at += 1u64 << level;
        Some(Block { level, run })
    })
}

/// Lean `cover L born h`: the blocks whose openings show a note born at `born` unspent in
/// `[born, h)`, left to right.
pub fn cover(levels: u32, born: u64, h: u64) -> Vec<Block> {
    cover_blocks(levels, born, h).collect()
}

/// The note's nullifier in block `(level, run)`:
/// `TurboSHAKE256("DRG-RNF/v1" || nk || level || run, 0x1F)` as a 50-byte key, its top byte moved
/// into `1..=254` so the value lies strictly inside `(KEY_MIN, KEY_MAX)`.
pub fn routed_nullifier(nk: &[u8; 32], level: u32, run: u64) -> Digest50 {
    let mut msg = [0u8; 54];
    msg[..10].copy_from_slice(b"DRG-RNF/v1");
    msg[10..42].copy_from_slice(nk);
    msg[42..46].copy_from_slice(&level.to_le_bytes());
    msg[46..].copy_from_slice(&run.to_le_bytes());
    let mut out = [0u8; 50];
    turboshake256(&msg, 0x1F, &mut out);
    out[49] = 1 + out[49] % 254;
    out
}

/// One interval opening (Lean `Opening`): a gap leaf, its slot and its bottom-up sibling path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub idx: u64,
    pub leaf: GapLeaf,
    pub siblings: Vec<Digest50>,
}

impl Opening {
    /// Bytes of the opening as a witness: slot, leaf and path.
    pub fn witness_bytes(&self) -> usize {
        8 + 100 + 50 * self.siblings.len()
    }

    /// Lean `Opening.check`.
    pub fn check(&self, depth: usize, root: &Digest50, x: &Digest50) -> bool {
        self.idx < (1u64 << depth)
            && self.siblings.len() == depth
            && cmp_digest50(&self.leaf.lo, x) == Ordering::Less
            && cmp_digest50(x, &self.leaf.hi) == Ordering::Less
            && merkle_root_from_path(self.leaf.hash(), self.idx, &self.siblings) == *root
    }
}

fn open_in(tree: &SortedGapTree, x: &Digest50) -> Option<Opening> {
    let (idx, leaf) = tree.find_containing_gap(x)?;
    Some(Opening { idx, leaf, siblings: tree.merkle_path(idx) })
}

/// Lean `SortedGapNft.verifyBatchInsert` over a [`BatchInsertWitness`]: from `(root, next)` the
/// witness inserts exactly `nfs` (strictly ascending) by run-grouped splits and tail appends.
/// Returns the new `(root, next)`.
pub fn verify_insert(
    depth: usize,
    root: &Digest50,
    next: u64,
    nfs: &[Digest50],
    w: &BatchInsertWitness,
) -> Option<(Digest50, u64)> {
    if w.runs.is_empty() || w.pre_root != *root || w.pre_next_free_idx != next {
        return None;
    }
    let flat: Vec<Digest50> = w.runs.iter().flat_map(|r| r.nullifiers.iter().copied()).collect();
    if flat != nfs {
        return None;
    }
    let mut updates = w.updates.iter();
    let (mut cur_root, mut cur_next) = (*root, next);
    let mut prev_hi = [0u8; 50];
    for run in &w.runs {
        let pre = run.pre_leaf;
        let nfs = &run.nullifiers;
        if nfs.is_empty() || run.slot >= next || cmp_digest50(&prev_hi, &pre.lo) == Ordering::Greater {
            return None;
        }
        // lo < nf_0 < ... < nf_{m-1} < hi
        let mut lo = pre.lo;
        for nf in nfs {
            if cmp_digest50(&lo, nf) != Ordering::Less {
                return None;
            }
            lo = *nf;
        }
        if cmp_digest50(&lo, &pre.hi) != Ordering::Less {
            return None;
        }
        let head = updates.next()?;
        let new_head = GapLeaf { lo: pre.lo, hi: nfs[0] };
        if head.idx != run.slot
            || head.old_leaf != pre
            || head.new_leaf != new_head
            || head.siblings.len() != depth
            || merkle_root_from_path(pre.hash(), run.slot, &head.siblings) != cur_root
        {
            return None;
        }
        cur_root = merkle_root_from_path(new_head.hash(), run.slot, &head.siblings);
        for k in 0..nfs.len() {
            let app = updates.next()?;
            let hi = if k + 1 < nfs.len() { nfs[k + 1] } else { pre.hi };
            let leaf = GapLeaf { lo: nfs[k], hi };
            if app.idx != cur_next
                || cur_next >= 1u64 << depth
                || app.old_leaf != GapLeaf::EMPTY
                || app.new_leaf != leaf
                || app.siblings.len() != depth
                || merkle_root_from_path(GapLeaf::EMPTY.hash(), cur_next, &app.siblings) != cur_root
            {
                return None;
            }
            cur_root = merkle_root_from_path(leaf.hash(), cur_next, &app.siblings);
            cur_next += 1;
        }
        prev_hi = pre.hi;
    }
    if updates.next().is_some() || cur_root != w.post_root || cur_next != w.post_next_free_idx {
        return None;
    }
    Some((cur_root, cur_next))
}

/// Ladder parameters: the top level `L` (runs of up to `2^L` epochs; a spend publishes `L + 1`
/// values) and the depth of every block's tree.
#[derive(Clone, Copy, Debug)]
pub struct RoutedParams {
    pub levels: u32,
    pub depth: usize,
}

/// A spend. `nk` is the note's; `born` is at most the epoch the note was born in (Lean `bornOk`:
/// the note commitment fixes it, or an account names one lower bound for all its notes);
/// `openings` and `roots` one per block of `cover(L, born, horizon)`, each opening against that
/// block's closed root. The history proof attests [`RoutedVerifier::accept`]'s checks of them and
/// that `published(e)` are the note's routed values. They are checked here in the clear.
#[derive(Clone, Debug)]
pub struct SpendTx {
    pub nk: [u8; 32],
    pub born: u64,
    pub horizon: u64,
    pub openings: Vec<Opening>,
    pub roots: Vec<Digest50>,
}

impl SpendTx {
    /// The values a spend mined in epoch `e` routes, levels `0..=L`.
    pub fn published(&self, p: &RoutedParams, e: u64) -> Vec<Digest50> {
        (0..=p.levels).map(|l| routed_nullifier(&self.nk, l, e >> l)).collect()
    }

    /// Bytes of the history witness (the openings and their roots).
    pub fn witness_bytes(&self) -> usize {
        self.openings.iter().map(Opening::witness_bytes).sum::<usize>() + 50 * self.roots.len()
    }
}

/// Why a spend was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    Horizon,
    ActiveWindow(u64),
    OpeningCount,
    MissingRoot(Block),
    Opening(Block),
    Insert(u32),
    /// A closed root this part of the state does not reach.
    Unreached(Block),
    /// A birth epoch other than the validator's first epoch (see [`RoutedVerifier::accept`]).
    Born,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct OpenRun {
    run: u64,
    root: Digest50,
    next: u64,
}

/// What a validator holds (Lean `VState`): the sorted level-0 values of the active epochs `cur - 1`
/// and `cur`, the root and next free slot of the open block of each level `0..=L`, and the roots
/// of closed blocks in a [`Trie`].
#[derive(Clone, Debug)]
pub struct RoutedVerifier {
    params: RoutedParams,
    /// The first epoch: no block closed before it.
    start: u64,
    cur: u64,
    // A note-only leg leaves both active windows untouched.
    prev: Arc<Vec<Digest50>>,
    current: Arc<Vec<Digest50>>,
    open: Vec<OpenRun>,
    closed: Trie,
    genesis_root: Digest50,
}

/// Sizes of a validator's state.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VerifierFootprint {
    /// Values of the two active level-0 sets.
    pub active_values: usize,
    /// Closed block roots (Lean `closedCount`).
    pub closed_roots: usize,
    /// Open blocks of levels `0..=L` (a root and a slot counter each).
    pub open_runs: usize,
}

impl VerifierFootprint {
    /// Bytes: 50 per active value, 50 + 32 per closed root (the root and its value in the map),
    /// 66 per open block (its run, root and slot counter).
    pub fn bytes(&self) -> usize {
        self.active_values * 50 + self.closed_roots * 82 + self.open_runs * 66
    }
}

fn contains(set: &[Digest50], x: &Digest50) -> bool {
    set.binary_search_by(|y| cmp_digest50(y, x)).is_ok()
}

impl RoutedVerifier {
    pub fn new(params: RoutedParams) -> Self {
        Self::starting(params, 0)
    }

    /// A validator whose first epoch is `epoch` (Lean `genesisState` there).
    pub fn starting(params: RoutedParams, epoch: u64) -> Self {
        assert!(params.levels < 62 && params.depth < 63, "a ladder whose blocks and trees fit in 64-bit indices");
        let genesis_root = SortedGapTree::new(params.depth).expect("tree depth").root();
        let open = (0..=params.levels).map(|l| OpenRun { run: epoch >> l, root: genesis_root, next: 1 }).collect();
        Self { params, start: epoch, cur: epoch, prev: Arc::default(), current: Arc::default(), open, closed: Trie::default(), genesis_root }
    }

    pub fn params(&self) -> RoutedParams {
        self.params
    }

    pub fn epoch(&self) -> u64 {
        self.cur
    }

    /// The first epoch. No note this validator records was born before it.
    pub fn start(&self) -> u64 {
        self.start
    }

    /// The value the map holds for a closed block's root.
    pub fn closed_value(&self, b: &Block) -> Option<Option<[u8; 32]>> {
        self.closed.get(&b.key())
    }

    pub fn footprint(&self) -> VerifierFootprint {
        let closed: u64 = (0..=self.params.levels).map(|l| (self.cur >> l) - (self.start >> l)).sum();
        VerifierFootprint {
            active_values: self.prev.len() + self.current.len(),
            closed_roots: closed as usize,
            open_runs: self.open.len(),
        }
    }

    /// What [`Self::commitment`] is of, in order: the ladder and the epochs, the digests of the two active epochs' values, the open block of
    /// each level (its number, root and next free slot), and the root of the map of closed blocks. A reader that asks the blocks
    /// ([`Self::accept_opened`]) needs no more of the state than these.
    pub fn committed(&self) -> [Vec<u8>; 5] {
        let head = [self.params.levels as u64, self.params.depth as u64, self.start, self.cur].iter().flat_map(|w| w.to_le_bytes()).collect();
        let open = self.open.iter().flat_map(|o| [&o.run.to_le_bytes()[..], &o.root, &o.next.to_le_bytes()].concat()).collect();
        let active = |v: &[Digest50]| digest50(b"solana-squared.routed-active/v1", &[&(v.len() as u64).to_le_bytes(), v.as_flattened()]).to_vec();
        [head, active(&self.prev), active(&self.current), open, self.closed.root().to_vec()]
    }

    /// One digest of the whole state; a pruned part has the same.
    pub fn commitment(&self) -> Digest50 {
        let parts = self.committed();
        digest50(b"solana-squared.routed-nullifiers/v2", &parts.each_ref().map(|p| &p[..]))
    }

    /// The root of the open block of level 0: the tree of the current epoch's values.
    pub fn open_root(&self) -> &Digest50 {
        &self.open[0].root
    }

    /// What shows a closed block's root in the map: the other side of each branch above its leaf, from the leaf up ([`Trie::path`]).
    pub fn closed_path(&self, b: &Block) -> Option<Vec<[u8; 32]>> {
        self.closed.path(&b.key())
    }

    /// The part of the state that answers for `blocks`: their closed roots, or where a rollover will
    /// put them.
    pub fn prune<'a>(&self, blocks: impl IntoIterator<Item = &'a Block>) -> Self {
        let keys: Vec<[u8; 50]> = blocks.into_iter().map(Block::key).collect();
        Self { closed: self.closed.prune(keys.iter()), ..self.clone() }
    }

    /// Lean `bornOk` with one lower bound for every note, then `acceptsB`: the spend names the first
    /// epoch as its note's birth. Every note this validator records was born at or after it, so the
    /// cover reaches every block an earlier spend of the note can be in (`honestView_trace_sound`).
    /// A spend that could name a later epoch would skip that block (Lean `late_born_double_spend`).
    pub fn accept(&self, tx: &SpendTx) -> Result<(), Refusal> {
        if tx.born != self.start {
            return Err(Refusal::Born);
        }
        self.accept_born_attested(tx)
    }

    /// Lean `acceptsB` alone: horizon, active window, and one opening per block of the cover against
    /// the root the map holds for it. Only for a caller whose spend proof shows that `tx.born` is at
    /// most the birth epoch the note commitment fixes, and that the note exists (Lean `bornOk`).
    pub fn accept_born_attested(&self, tx: &SpendTx) -> Result<(), Refusal> {
        let (c, h) = (self.cur, tx.horizon);
        if !(tx.born <= h && h <= c && c <= h + 1) {
            return Err(Refusal::Horizon);
        }
        for a in h..=c {
            let set = if a == c { &self.current } else { &self.prev };
            if contains(set, &routed_nullifier(&tx.nk, 0, a)) {
                return Err(Refusal::ActiveWindow(a));
            }
        }
        self.covered(tx)
    }

    /// [`Self::accept`] at the horizon of the current epoch, asked of blocks alone: `now` opens the open block of level 0 where the
    /// current epoch's set would be searched. A vault that has no more than [`Self::committed`] asks this
    /// (`dsig_solana_wire::note_out`).
    pub fn accept_opened(&self, tx: &SpendTx, now: &Opening) -> Result<(), Refusal> {
        if tx.born != self.start {
            return Err(Refusal::Born);
        }
        if tx.horizon != self.cur {
            return Err(Refusal::Horizon);
        }
        if !now.check(self.params.depth, &self.open[0].root, &routed_nullifier(&tx.nk, 0, self.cur)) {
            return Err(Refusal::ActiveWindow(self.cur));
        }
        self.covered(tx)
    }

    /// One opening per block of the cover of `[tx.born, tx.horizon)`, against the root the map holds for it.
    fn covered(&self, tx: &SpendTx) -> Result<(), Refusal> {
        let h = tx.horizon;
        let blocks = cover(self.params.levels, tx.born, h);
        if blocks.len() != tx.openings.len() || blocks.len() != tx.roots.len() {
            return Err(Refusal::OpeningCount);
        }
        for ((b, o), root) in blocks.iter().zip(&tx.openings).zip(&tx.roots) {
            match self.closed.get(&b.key()) {
                None => return Err(Refusal::Unreached(*b)),
                Some(Some(v)) if v == value_hash(root) => {}
                Some(_) => return Err(Refusal::MissingRoot(*b)),
            }
            if !o.check(self.params.depth, root, &routed_nullifier(&tx.nk, b.level, b.run)) {
                return Err(Refusal::Opening(*b));
            }
        }
        Ok(())
    }

    /// Record an accepted spend mined now (Lean `recordSpend` behind `levelOk`): every level's open
    /// block takes the spend's value through the archive's witness (`inserts[l]` for level `l`), and
    /// the current set its level-0 value.
    pub fn commit(&mut self, tx: &SpendTx, inserts: &[BatchInsertWitness]) -> Result<(), Refusal> {
        let vals = tx.published(&self.params, self.cur);
        if inserts.len() != self.open.len() {
            return Err(Refusal::Insert(0));
        }
        let mut next_open = self.open.clone();
        for (l, (run, w)) in next_open.iter_mut().zip(inserts).enumerate() {
            let (root, next) = verify_insert(self.params.depth, &run.root, run.next, &vals[l..l + 1], w)
                .ok_or(Refusal::Insert(l as u32))?;
            run.root = root;
            run.next = next;
        }
        let at = self.current.binary_search_by(|y| cmp_digest50(y, &vals[0])).err().ok_or(Refusal::ActiveWindow(self.cur))?;
        Arc::make_mut(&mut self.current).insert(at, vals[0]);
        self.open = next_open;
        Ok(())
    }

    /// End the current epoch (Lean `stepAdvance`): close every open block whose last epoch it was
    /// into the map, start fresh ones, and make the current set the previous one.
    pub fn end_epoch(&mut self) -> Result<(), Refusal> {
        let c = self.cur;
        let mut closed = self.closed.clone();
        let mut open = self.open.clone();
        for (l, run) in open.iter_mut().enumerate() {
            if (c + 1) % (1u64 << l) == 0 {
                let b = Block { level: l as u32, run: run.run };
                debug_assert_eq!(b.run, c >> l);
                closed.put(&b.key(), value_hash(&run.root)).ok_or(Refusal::Unreached(b))?;
                *run = OpenRun { run: (c + 1) >> l, root: self.genesis_root, next: 1 };
            }
        }
        self.closed = closed;
        self.open = open;
        self.prev = core::mem::take(&mut self.current);
        self.cur = c + 1;
        Ok(())
    }

    /// The state as the vault's program has it (`claim_run::shielded::View`, from its first epoch on), and the values of its two active epochs.
    pub(super) fn l1_image(&self) -> (Vec<u8>, Vec<u8>) {
        let mut v = [self.start.to_le_bytes(), self.cur.to_le_bytes()].concat();
        v.extend(self.closed.root());
        for o in &self.open {
            v.extend(o.run.to_le_bytes());
            v.extend(o.root);
            v.extend([0; 6]);
            v.extend(o.next.to_le_bytes());
        }
        v.extend([self.prev.len() as u64, self.current.len() as u64].iter().flat_map(|n| n.to_le_bytes()));
        (v, [self.prev.as_flattened(), self.current.as_flattened()].concat())
    }

    /// [`Self::advance_to`], and what shows that program each block it closes on the way.
    pub(super) fn l1_advance(&mut self, epoch: u64, out: &mut Vec<u8>) -> Result<(), Refusal> {
        while self.cur < epoch {
            let mut closed = self.closed.clone();
            for (l, run) in self.open.iter().enumerate().take_while(|(l, _)| (self.cur + 1) % (1u64 << l) == 0) {
                let b = Block { level: l as u32, run: run.run };
                let (beside, end) = closed.way(&b.key()).ok_or(Refusal::Unreached(b))?;
                l1_beside(&beside, out);
                out.push(end.is_some() as u8);
                end.iter().for_each(|(q, v)| out.extend([&q[..], v].concat()));
                closed.put(&b.key(), value_hash(&run.root)).ok_or(Refusal::Unreached(b))?;
            }
            self.end_epoch()?;
        }
        Ok(())
    }

    /// [`Self::accept`] and [`Self::commit`], and what shows that program the same: the horizon, an opening for each block of the cover, and at each level the gap that
    /// is cut and the leaf after it.
    pub(super) fn l1_spend(&mut self, tx: &SpendTx, inserts: &[BatchInsertWitness], out: &mut Vec<u8>) -> Result<(), Refusal> {
        self.accept(tx)?;
        out.extend(tx.horizon.to_le_bytes());
        for ((b, o), root) in cover(self.params.levels, tx.born, tx.horizon).iter().zip(&tx.openings).zip(&tx.roots) {
            out.extend(root);
            l1_beside(&self.closed.way(&b.key()).ok_or(Refusal::Unreached(*b))?.0, out);
            out.extend(o.idx.to_le_bytes());
            [&o.leaf.lo, &o.leaf.hi].into_iter().chain(&o.siblings).for_each(|d| out.extend(d));
        }
        for (l, w) in inserts.iter().enumerate() {
            let ([run], [cut, next]) = (&w.runs[..], &w.updates[..]) else { return Err(Refusal::Insert(l as u32)) };
            out.extend(run.slot.to_le_bytes());
            [&run.pre_leaf.lo, &run.pre_leaf.hi].into_iter().chain(&cut.siblings).chain(&next.siblings).for_each(|d| out.extend(d));
        }
        self.commit(tx, inserts)
    }

    /// Bytes that [`Self::l1_spend`] writes for one nullifier that is recorded in the epoch that this is in, and shown unspent up to it.
    pub(super) fn l1_spend_bytes(&self) -> usize {
        let path = 50 * self.params.depth;
        // A block that is not here is reckoned with the longest path that there is.
        let beside = |b: &Block| self.closed.way(&b.key()).map_or(255, |w| w.0.len());
        let history: usize = cover(self.params.levels, self.start, self.cur).iter().map(|b| 50 + 1 + 32 * beside(b) + 8 + 100 + path).sum();
        8 + history + (self.params.levels as usize + 1) * (8 + 100 + 2 * path)
    }

    /// End every epoch before `epoch`.
    pub fn advance_to(&mut self, epoch: u64) -> Result<(), Refusal> {
        while self.cur < epoch {
            self.end_epoch()?;
        }
        Ok(())
    }
}

/// What is beside a path in the map of closed blocks, for the vault's program.
fn l1_beside(beside: &[[u8; 32]], out: &mut Vec<u8>) {
    out.push(u8::try_from(beside.len()).expect("a map of fewer than 2^255 blocks"));
    out.extend(beside.as_flattened());
}

/// Whoever keeps every block's full tree (a block producer or a sync service): it answers openings
/// and writes the insertion witnesses of the open runs.
#[derive(Clone, Debug)]
pub struct RoutedArchive {
    params: RoutedParams,
    cur: u64,
    start: u64,
    // Share even the directory until a spend needs a mutable block.
    trees: Arc<HashMap<Block, Arc<SortedGapTree>>>,
}

impl RoutedArchive {
    pub fn new(params: RoutedParams) -> Self {
        Self::starting(params, 0)
    }

    pub fn starting(params: RoutedParams, epoch: u64) -> Self {
        assert!(params.levels < 62 && params.depth < 63, "a ladder whose blocks and trees fit in 64-bit indices");
        Self { params, cur: epoch, start: epoch, trees: Arc::default() }
    }

    fn tree(&mut self, b: Block) -> &mut Arc<SortedGapTree> {
        let depth = self.params.depth;
        Arc::make_mut(&mut self.trees).entry(b).or_insert_with(|| Arc::new(SortedGapTree::new(depth).expect("tree depth")))
    }

    /// Insert a spend mined now into its open blocks; the witnesses of levels `0..=L`. Nothing changes
    /// when a block already holds the spend's value or is full (`Insert` names the first such level).
    pub fn insert(&mut self, tx: &SpendTx) -> Result<Vec<BatchInsertWitness>, Refusal> {
        let vals = tx.published(&self.params, self.cur);
        let (c, cap) = (self.cur, 1usize << self.params.depth);
        let blocks: Vec<Block> = (0..vals.len()).map(|l| Block { level: l as u32, run: c >> l }).collect();
        for (l, (b, v)) in blocks.iter().zip(&vals).enumerate() {
            let t = self.tree(*b);
            if t.contains_nullifier(v) || t.live_leaves().len() >= cap {
                return Err(Refusal::Insert(l as u32));
            }
        }
        Ok(blocks
            .iter()
            .zip(&vals)
            .map(|(b, v)| Arc::make_mut(self.tree(*b)).apply_batch(core::slice::from_ref(v)).expect("a fresh value in a block with room"))
            .collect())
    }

    pub fn epoch(&self) -> u64 {
        self.cur
    }

    /// The opening of the current epoch's block of level 0 that shows `nk` is not in it; `None` when it is.
    pub fn open_now(&mut self, nk: &[u8; 32]) -> Option<Opening> {
        let b = Block { level: 0, run: self.cur };
        open_in(self.tree(b), &routed_nullifier(nk, 0, b.run))
    }

    pub fn end_epoch(&mut self) {
        self.cur += 1;
    }

    pub fn advance_to(&mut self, epoch: u64) {
        self.cur = self.cur.max(epoch);
    }

    /// The spend of note `(nk, born)` at horizon `h`: one opening per block of the cover, or `None`
    /// if a block already holds the note's value (it was spent) or is not closed.
    pub fn spend(&mut self, nk: &[u8; 32], born: u64, h: u64) -> Option<SpendTx> {
        if born > h {
            return None;
        }
        let (mut openings, mut roots) = (Vec::new(), Vec::new());
        for b in cover_blocks(self.params.levels, born, h) {
            if b.stop() > self.cur {
                return None;
            }
            let x = routed_nullifier(nk, b.level, b.run);
            let tree = self.tree(b);
            openings.push(open_in(tree, &x)?);
            roots.push(tree.root());
        }
        Some(SpendTx { nk: *nk, born, horizon: h, openings, roots })
    }

    /// Check a note from the archive's first epoch through the active epoch without opening paths.
    pub fn has_history_for_key(&self, nk: &[u8; 32]) -> bool {
        let active = Block { level: 0, run: self.cur };
        cover_blocks(self.params.levels, self.start, self.cur).chain([active]).all(|b| {
            // An absent tree has only the genesis gap, which contains every routed value.
            self.trees.get(&b).is_none_or(|t| t.find_containing_gap(&routed_nullifier(nk, b.level, b.run)).is_some())
        })
    }

    /// Bytes of the full trees (100 per live leaf).
    pub fn leaf_bytes(&self) -> usize {
        self.trees.values().map(|t| t.live_leaves().len() * 100).sum()
    }
}

// --- A wallet's copy, from what everybody is sent ---

/// The nullifiers spent in one epoch, in the order they were spent: what whoever keeps the history hands out, whole, to anybody.
pub type Bucket = Vec<[u8; 32]>;

/// Every block of a ladder as a wallet keeps it, made from the [`Bucket`]s of its epochs alone.
///
/// What a wallet asks for is the epochs from [`Self::from`] on. That is a function of when it last asked and of nothing it owns, so
/// whoever answers learns neither which notes it has nor which nullifier it is about to publish. It puts the nullifiers into the blocks
/// of every level itself, as the validator did, and takes an answer only when that gives the validator's state
/// ([`RoutedVerifier::commitment`]). Then it has the openings of any nullifier ([`Self::history`]) and asks nobody for them.
#[derive(Clone, Debug)]
pub struct ObliviousSync {
    /// At the first moment of an epoch: all before it are closed, and in here.
    closed: (RoutedVerifier, RoutedArchive),
    /// The same with what the last answer had of the epoch under way.
    now: (RoutedVerifier, RoutedArchive),
}

impl ObliviousSync {
    /// A wallet that has nothing yet of a ladder whose first epoch is `epoch`.
    pub fn starting(params: RoutedParams, epoch: u64) -> Self {
        let new = (RoutedVerifier::starting(params, epoch), RoutedArchive::starting(params, epoch));
        ObliviousSync { closed: new.clone(), now: new }
    }

    /// The epoch to ask from.
    pub fn from(&self) -> u64 {
        self.closed.0.epoch()
    }

    /// The epoch of the state it has.
    pub fn epoch(&self) -> u64 {
        self.now.0.epoch()
    }

    /// Take the buckets of the epochs from [`Self::from`] to the validator's, one an epoch, the last of them the epoch under way, when they
    /// make the state that `commitment` is of. Otherwise nothing changes.
    pub fn absorb(&mut self, buckets: &[Bucket], commitment: &Digest50) -> Result<(), String> {
        let (last, before) = buckets.split_last().ok_or("no epoch")?;
        let put = |(v, a): &mut (RoutedVerifier, RoutedArchive), nfs: &Bucket| {
            nfs.iter().try_for_each(|nf| {
                // Recording a nullifier reads nothing of its history.
                let tx = SpendTx { nk: *nf, born: v.start(), horizon: v.epoch(), openings: vec![], roots: vec![] };
                a.insert(&tx).and_then(|w| v.commit(&tx, &w)).map_err(|e| format!("a nullifier no validator recorded: {e:?}"))
            })
        };
        let mut now = self.closed.clone();
        for nfs in before {
            put(&mut now, nfs)?;
            now.0.end_epoch().map_err(|e| format!("an epoch's end: {e:?}"))?;
            now.1.end_epoch();
        }
        // Only a rollover needs a new checkpoint. Publish neither snapshot until verified.
        let closed = (!before.is_empty()).then(|| now.clone());
        put(&mut now, last)?;
        if now.0.commitment() != *commitment {
            return Err("not the nullifiers of the validator's state".into());
        }
        if let Some(closed) = closed {
            self.closed = closed;
        }
        self.now = now;
        Ok(())
    }

    /// Equivalent to `history(nk).is_some()` without allocating openings or sibling paths.
    pub fn has_history_for_key(&self, nk: &[u8; 32]) -> bool {
        self.now.1.has_history_for_key(nk)
    }

    /// What shows `nf` unspent in the state it has ([`RoutedVerifier::accept_opened`]): `None` when it was spent.
    pub fn history(&mut self, nf: &[u8; 32]) -> Option<(SpendTx, Opening)> {
        let (v, a) = &mut self.now;
        Some((a.spend(nf, v.start(), v.epoch())?, a.open_now(nf)?))
    }
}

// --- Bytes ---

/// The most levels, siblings, openings or values of one kind that bytes from a peer may name.
const MOST_LEVELS: u32 = 32;
const MOST_PATH: usize = 63;
const MOST_ITEMS: usize = 1 << 16;

fn put_list<T>(out: &mut Vec<u8>, l: &[T], mut one: impl FnMut(&mut Vec<u8>, &T)) {
    out.extend((l.len() as u32).to_le_bytes());
    l.iter().for_each(|x| one(out, x));
}

fn put_digests(out: &mut Vec<u8>, l: &[Digest50]) {
    put_list(out, l, |out, d| out.extend(d));
}

fn put_leaf(out: &mut Vec<u8>, l: &GapLeaf) {
    out.extend(l.lo);
    out.extend(l.hi);
}

struct Bytes<'a>(&'a [u8]);

impl Bytes<'_> {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (a, rest) = self.0.split_first_chunk::<N>()?;
        self.0 = rest;
        Some(*a)
    }

    fn u32(&mut self) -> Option<u32> {
        self.take().map(u32::from_le_bytes)
    }

    fn u64(&mut self) -> Option<u64> {
        self.take().map(u64::from_le_bytes)
    }

    /// Items of at least one byte each, at most `most`: a count is believed only as far as there are bytes for it.
    fn list<T>(&mut self, most: usize, mut one: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.u32()? as usize;
        if n > most || n > self.0.len() {
            return None;
        }
        (0..n).map(|_| one(self)).collect()
    }

    fn digests(&mut self, most: usize) -> Option<Vec<Digest50>> {
        self.list(most, |b| b.take())
    }

    fn leaf(&mut self) -> Option<GapLeaf> {
        Some(GapLeaf { lo: self.take()?, hi: self.take()? })
    }

    fn insert(&mut self) -> Option<BatchInsertWitness> {
        let statement = BatchInsertStatement {
            depth: self.u32()? as usize,
            pre_state_digest: self.take()?,
            post_state_digest: self.take()?,
            nullifiers: self.digests(MOST_ITEMS)?,
        };
        Some(BatchInsertWitness {
            statement,
            pre_root: self.take()?,
            post_root: self.take()?,
            pre_next_free_idx: self.u64()?,
            post_next_free_idx: self.u64()?,
            runs: self.list(MOST_ITEMS, |b| Some(GapRun { slot: b.u64()?, pre_leaf: b.leaf()?, nullifiers: b.digests(MOST_ITEMS)? }))?,
            updates: self.list(MOST_ITEMS, |b| {
                Some(SlotUpdateWitness {
                    idx: b.u64()?,
                    old_leaf: b.leaf()?,
                    new_leaf: b.leaf()?,
                    siblings: b.digests(MOST_PATH)?,
                    old_root: b.take()?,
                    new_root: b.take()?,
                })
            })?,
        })
    }
}

/// A spend and its insertions, as an operator sends them to whoever checks the leg.
pub fn spend_to_bytes(tx: &SpendTx, inserts: &[BatchInsertWitness]) -> Vec<u8> {
    let mut out = tx.nk.to_vec();
    out.extend(tx.born.to_le_bytes());
    out.extend(tx.horizon.to_le_bytes());
    put_list(&mut out, &tx.openings, |out, o| {
        out.extend(o.idx.to_le_bytes());
        put_leaf(out, &o.leaf);
        put_digests(out, &o.siblings);
    });
    put_digests(&mut out, &tx.roots);
    put_list(&mut out, inserts, |out, w| {
        out.extend((w.statement.depth as u32).to_le_bytes());
        out.extend(w.statement.pre_state_digest);
        out.extend(w.statement.post_state_digest);
        put_digests(out, &w.statement.nullifiers);
        out.extend(w.pre_root);
        out.extend(w.post_root);
        out.extend(w.pre_next_free_idx.to_le_bytes());
        out.extend(w.post_next_free_idx.to_le_bytes());
        put_list(out, &w.runs, |out, r| {
            out.extend(r.slot.to_le_bytes());
            put_leaf(out, &r.pre_leaf);
            put_digests(out, &r.nullifiers);
        });
        put_list(out, &w.updates, |out, u| {
            out.extend(u.idx.to_le_bytes());
            put_leaf(out, &u.old_leaf);
            put_leaf(out, &u.new_leaf);
            put_digests(out, &u.siblings);
            out.extend(u.old_root);
            out.extend(u.new_root);
        });
    });
    out
}

/// Read [`spend_to_bytes`]. Nothing is checked but the form.
pub fn spend_from_bytes(b: &[u8]) -> Option<(SpendTx, Vec<BatchInsertWitness>)> {
    let mut b = Bytes(b);
    let tx = SpendTx {
        nk: b.take()?,
        born: b.u64()?,
        horizon: b.u64()?,
        openings: b.list(MOST_ITEMS, |b| Some(Opening { idx: b.u64()?, leaf: b.leaf()?, siblings: b.digests(MOST_PATH)? }))?,
        roots: b.digests(MOST_ITEMS)?,
    };
    let inserts = b.list(MOST_LEVELS as usize + 1, Bytes::insert)?;
    b.0.is_empty().then_some((tx, inserts))
}

impl RoutedVerifier {
    /// The state, or the part of it that [`Self::prune`] left.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.params.levels.to_le_bytes().to_vec();
        out.extend((self.params.depth as u32).to_le_bytes());
        out.extend(self.start.to_le_bytes());
        out.extend(self.cur.to_le_bytes());
        put_digests(&mut out, &self.prev);
        put_digests(&mut out, &self.current);
        put_list(&mut out, &self.open, |out, o| {
            out.extend(o.run.to_le_bytes());
            out.extend(o.root);
            out.extend(o.next.to_le_bytes());
        });
        out.extend(self.closed.to_bytes());
        out
    }

    /// Read [`Self::to_bytes`]. That it is the state of a history is for [`Self::commitment`] to show.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut b = Bytes(b);
        let params = RoutedParams { levels: b.u32()?, depth: b.u32()? as usize };
        let (start, cur) = (b.u64()?, b.u64()?);
        if params.levels > MOST_LEVELS || params.depth >= MOST_PATH || start > cur {
            return None;
        }
        let (prev, current) = (b.digests(MOST_ITEMS)?, b.digests(MOST_ITEMS)?);
        let open = b.list(MOST_LEVELS as usize + 1, |b| Some(OpenRun { run: b.u64()?, root: b.take()?, next: b.u64()? }))?;
        if open.len() != params.levels as usize + 1 {
            return None;
        }
        let genesis_root = SortedGapTree::new(params.depth).ok()?.root();
        Some(Self { params, start, cur, prev: Arc::new(prev), current: Arc::new(current), open, closed: Trie::from_bytes(b.0)?, genesis_root })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tile_ok(levels: u32, born: u64, h: u64) {
        let bs = cover(levels, born, h);
        let mut at = born;
        for b in &bs {
            assert_eq!(b.start(), at, "chain broken in cover({levels}, {born}, {h})");
            assert!(b.level <= levels);
            at = b.stop();
        }
        assert_eq!(at, h);
        let age = h - born;
        if age > 0 && levels >= 64 - age.leading_zeros() {
            let m = 64 - age.leading_zeros(); // age < 2^m
            assert!(bs.len() as u32 <= 2 * m, "cover({levels}, {born}, {h}) has {} blocks", bs.len());
        }
    }

    #[test]
    fn covers_tile_and_stay_logarithmic() {
        for levels in [0u32, 1, 3, 7, 12] {
            for born in 0u64..80 {
                for h in born..born + 140 {
                    tile_ok(levels, born, h);
                }
            }
        }
        // a 50-year-old note on a 20-level ladder
        tile_ok(20, 12_345, 12_345 + 5_200);
        assert!(cover(20, 12_345, 12_345 + 5_200).len() <= 2 * 13);
    }

    fn nk(i: u64) -> [u8; 32] {
        let mut k = [0u8; 32];
        k[..8].copy_from_slice(&i.to_le_bytes());
        k[31] = 0xA5;
        k
    }

    struct Ledger {
        v: RoutedVerifier,
        a: RoutedArchive,
    }

    impl Ledger {
        fn new(levels: u32, depth: usize) -> Self {
            let p = RoutedParams { levels, depth };
            Self { v: RoutedVerifier::new(p), a: RoutedArchive::new(p) }
        }
        /// The tests know each note's birth epoch, which a spend proof would attest.
        fn try_spend(&mut self, tx: &SpendTx) -> Result<(), Refusal> {
            self.v.accept_born_attested(tx)?;
            let ws = self.a.insert(tx)?;
            self.v.commit(tx, &ws)
        }
        fn end_epoch(&mut self) {
            self.v.end_epoch().unwrap();
            self.a.end_epoch();
        }
    }

    #[test]
    fn archive_write_detaches_only_the_open_runs() {
        let mut archive = RoutedArchive::new(RoutedParams { levels: 8, depth: 8 });
        for epoch in 0..64 {
            archive.advance_to(epoch);
            let tx = archive.spend(&nk(epoch), 0, epoch).unwrap();
            archive.insert(&tx).unwrap();
        }
        let key = nk(64);
        let opening = archive.open_now(&key).unwrap();
        let mut next = archive.clone();
        assert!(Arc::ptr_eq(&archive.trees, &next.trees));
        let tx = next.spend(&key, 0, next.epoch()).unwrap();
        next.insert(&tx).unwrap();
        assert_eq!(archive.open_now(&key), Some(opening));
        assert!(next.open_now(&key).is_none());
        for (b, old) in archive.trees.iter() {
            let new = &next.trees[b];
            assert_eq!(Arc::ptr_eq(old, new), b.stop() <= archive.epoch(), "{b:?}");
            assert_eq!(old.root() == new.root(), b.stop() <= archive.epoch(), "{b:?}");
        }
    }

    #[test]
    fn history_queries_and_shared_snapshots_follow_epoch_refreshes() {
        let params = RoutedParams { levels: 4, depth: 7 };
        let mut sync = ObliviousSync::starting(params, 3);
        let mut ledger = Ledger { v: RoutedVerifier::starting(params, 3), a: RoutedArchive::starting(params, 3) };
        assert!(sync.has_history_for_key(&nk(3)) && sync.now.1.trees.is_empty());
        let first = Block { level: 0, run: 3 };
        for epoch in 3..43 {
            let mut bucket = vec![];
            if epoch % 4 != 0 {
                let tx = ledger.a.spend(&nk(epoch), 3, epoch).unwrap();
                ledger.try_spend(&tx).unwrap();
                bucket.push(nk(epoch));
            }
            let root = ledger.v.commitment();
            sync.absorb(std::slice::from_ref(&bucket), &root).unwrap();
            if epoch > 3 {
                assert!(Arc::ptr_eq(&sync.closed.1.trees[&first], &sync.now.1.trees[&first]));
                assert!(!sync.has_history_for_key(&nk(3)));
            }
            for key in [nk(3), nk(epoch), nk(epoch + 1), nk(epoch / 2)] {
                assert_eq!(sync.has_history_for_key(&key), sync.history(&key).is_some());
            }
            let snapshot = sync.now.1.trees[&first].clone();
            let mut wrong = root;
            wrong[0] ^= 1;
            assert!(sync.absorb(&[bucket.clone(), vec![]], &wrong).is_err());
            assert_eq!(sync.epoch(), epoch);
            assert!(Arc::ptr_eq(&snapshot, &sync.now.1.trees[&first]));
            ledger.end_epoch();
            sync.absorb(&[bucket, vec![]], &ledger.v.commitment()).unwrap();
            if epoch > 3 {
                assert!(Arc::ptr_eq(&snapshot, &sync.now.1.trees[&first]));
            }
        }
    }

    /// 64 epochs on a 6-level ladder: 24 notes are born each epoch, and 16 older notes of spread
    /// ages are spent. Every spend is accepted with at most `2 m` openings for its age `< 2^m`;
    /// every second spend of a spent note is refused, in the active window and in the closed past;
    /// the validator's state stays at two active trees, `L` open runs and the closed roots.
    #[test]
    fn sixty_four_epochs_active_state_and_witness_length() {
        let mut lg = Ledger::new(6, 12);
        let mut born_at: Vec<(u64, u64)> = Vec::new(); // (note id, born)
        let mut spent: Vec<(u64, u64)> = Vec::new(); // (note id, born)
        let mut spent_at: Vec<(u64, u64, u64)> = Vec::new(); // (note id, born, epoch spent)
        let mut next_id = 0u64;
        let mut max_fp = VerifierFootprint::default();
        let mut by_age: Vec<(u64, usize, usize)> = Vec::new(); // (age, openings, bytes)
        for c in 0u64..64 {
            assert_eq!(lg.v.epoch(), c);
            for _ in 0..24 {
                born_at.push((next_id, c));
                next_id += 1;
            }
            // spend 16 notes born before `c`, spread over ages
            let older: Vec<(u64, u64)> = born_at.iter().copied().filter(|&(_, b)| b < c).collect();
            for s in 0..16usize.min(older.len()) {
                let pick = older[(s * 7919 + c as usize * 104_729) % older.len()];
                if spent.contains(&pick) {
                    continue;
                }
                let (id, born) = pick;
                let h = if s % 3 == 0 && c > born { c - 1 } else { c };
                let tx = lg.a.spend(&nk(id), born, h).expect("history of an unspent note");
                assert_eq!(lg.try_spend(&tx), Ok(()), "spend of note {id} born {born} at {c}");
                let age = h - born;
                if age > 0 {
                    let m = 64 - age.leading_zeros();
                    assert!(tx.openings.len() as u32 <= 2 * m);
                }
                by_age.push((age, tx.openings.len(), tx.witness_bytes()));
                // the same note again in the same epoch: the active window refuses it
                let again = lg.a.spend(&nk(id), born, c);
                if let Some(again) = again {
                    assert!(matches!(lg.v.accept_born_attested(&again), Err(Refusal::ActiveWindow(_))));
                }
                spent.push(pick);
                spent_at.push((id, born, c));
            }
            // a note spent two or more epochs ago: the archive has no opening for it, and the
            // openings of another key are refused at the block that holds the earlier spend
            if let Some(&(id, born, _)) = spent_at.iter().find(|&&(_, _, e)| e + 2 <= c) {
                assert!(lg.a.spend(&nk(id), born, c).is_none());
                let mut forged = lg.a.spend(&nk(id ^ (1 << 40)), born, c).expect("a fresh key");
                forged.nk = nk(id);
                assert!(matches!(lg.v.accept_born_attested(&forged), Err(Refusal::Opening(_)) | Err(Refusal::ActiveWindow(_))));
            }
            let fp = lg.v.footprint();
            assert_eq!(fp.open_runs, 7);
            if fp.bytes() > max_fp.bytes() {
                max_fp = fp;
            }
            lg.end_epoch();
        }
        let fp = lg.v.footprint();
        // 64 level-0 roots, 32 + 16 + 8 + 4 + 2 + 1 higher ones
        assert_eq!(fp.closed_roots, 64 + 63);
        by_age.sort();
        let worst = by_age.iter().max_by_key(|r| r.1).unwrap();
        eprintln!(
            "routed nullifiers, 64 epochs, L = 6, depth 12: validator state at most {} B \
             ({} active values, {} closed roots, {} open runs); at the end {} B; archive {} B of leaves; \
             {} spends; openings per spend: age 1 -> {}, oldest (age {}) -> {}; most {} openings = {} B",
            max_fp.bytes(),
            max_fp.active_values,
            max_fp.closed_roots,
            max_fp.open_runs,
            fp.bytes(),
            lg.a.leaf_bytes(),
            by_age.len(),
            by_age.iter().find(|r| r.0 == 1).map_or(0, |r| r.1),
            by_age.last().unwrap().0,
            by_age.last().unwrap().1,
            worst.1,
            worst.2,
        );
    }

    /// The values of a tree, sorted: every gap but the first begins at one.
    fn values(t: &SortedGapTree) -> Vec<Digest50> {
        let mut v: Vec<Digest50> = t.live_leaves().iter().map(|l| l.lo).filter(|lo| *lo != [0; 50]).collect();
        v.sort_by(cmp_digest50);
        v
    }

    /// Along a history of 40 epochs, the block of level 0 of each active epoch holds what the validator's set of it holds, under the root the
    /// validator has for it. So the two ways of asking agree: of a note never spent, one spent in this epoch, in the last one, and long ago,
    /// [`RoutedVerifier::accept`] by the sets and [`RoutedVerifier::accept_opened`] by the blocks say the same, and where no opening of the
    /// note's own exists, another note's is not taken for it.
    #[test]
    fn the_blocks_of_level_zero_hold_what_the_active_sets_hold() {
        let mut lg = Ledger::new(5, 10);
        let mut spent: Vec<(u64, u64)> = Vec::new(); // (note id, epoch)
        let (mut next, mut taken, mut refused) = (0u64, 0, 0);
        for c in 0u64..40 {
            for s in 0..(c * 7 % 5) {
                // Some at the horizon of the epoch before.
                let h = if s % 2 == 1 && c > 0 { c - 1 } else { c };
                let tx = lg.a.spend(&nk(next), 0, h).expect("a note never spent");
                lg.try_spend(&tx).unwrap();
                spent.push((next, c));
                next += 1;
            }
            let now = Block { level: 0, run: c };
            assert_eq!((values(lg.a.tree(now)), lg.a.tree(now).root()), ((*lg.v.current).clone(), *lg.v.open_root()));
            if c > 0 {
                let last = Block { level: 0, run: c - 1 };
                assert_eq!(values(lg.a.tree(last)), *lg.v.prev);
                assert_eq!(lg.v.closed_value(&last), Some(Some(value_hash(&lg.a.tree(last).root()))));
            }
            let fresh = nk(1 << 30 | c);
            let (other_tx, other_now) = (lg.a.spend(&fresh, 0, c).unwrap(), lg.a.open_now(&fresh).unwrap());
            let probes = spent.iter().filter(|(_, e)| [c, c.wrapping_sub(1), c / 2].contains(e)).map(|(id, _)| nk(*id)).chain([fresh, nk(1 << 31 | c)]);
            for k in probes.collect::<Vec<_>>() {
                // The note's own openings where there are any, another note's under its name where there are none.
                let tx = lg.a.spend(&k, 0, c).unwrap_or(SpendTx { nk: k, ..other_tx.clone() });
                let now = lg.a.open_now(&k).unwrap_or(other_now.clone());
                let (by_sets, by_blocks) = (lg.v.accept(&tx), lg.v.accept_opened(&tx, &now));
                assert_eq!(by_sets.is_ok(), by_blocks.is_ok(), "epoch {c}: {by_sets:?} by the sets, {by_blocks:?} by the blocks");
                assert_eq!(by_sets.is_ok(), spent.iter().all(|(id, _)| nk(*id) != k));
                if by_sets.is_ok() { taken += 1 } else { refused += 1 }
            }
            lg.end_epoch();
        }
        assert!(taken >= 80 && refused >= 40, "{taken} taken, {refused} refused");
    }

    #[test]
    fn a_stale_or_missing_root_and_a_tampered_insert_are_refused() {
        let mut lg = Ledger::new(3, 8);
        for _ in 0..5 {
            lg.end_epoch();
        }
        // note born at 1, spent at 5 (cover of [1, 5): (0,1), (1,1), (0,4)? any shape)
        let tx = lg.a.spend(&nk(1), 1, 5).unwrap();
        // a horizon ahead of the ledger names an unclosed block
        let mut ahead = tx.clone();
        ahead.horizon = 6;
        assert_eq!(lg.v.accept_born_attested(&ahead), Err(Refusal::Horizon));
        // dropping an opening
        let mut short = tx.clone();
        short.openings.pop();
        assert_eq!(lg.v.accept_born_attested(&short), Err(Refusal::OpeningCount));
        // an opening whose leaf is changed
        let mut bad = tx.clone();
        bad.openings[0].leaf.hi = bad.openings[0].leaf.lo;
        assert!(matches!(lg.v.accept_born_attested(&bad), Err(Refusal::Opening(_))));
        // a root other than the one the map holds for its block
        let mut wrong = tx.clone();
        wrong.roots[0][0] ^= 1;
        assert!(matches!(lg.v.accept_born_attested(&wrong), Err(Refusal::MissingRoot(_))));
        // a tampered insertion witness for level 1
        lg.v.accept_born_attested(&tx).unwrap();
        let mut ws = lg.a.insert(&tx).unwrap();
        ws[1].post_root[0] ^= 1;
        assert_eq!(lg.v.commit(&tx, &ws), Err(Refusal::Insert(1)));
    }

    /// A part of the state that answers for a spend's cover and the next rollover's blocks checks the
    /// spend and the rollover, and ends with the commitment of the whole state.
    #[test]
    fn a_pruned_part_checks_a_spend_and_a_rollover() {
        let mut lg = Ledger::new(4, 8);
        for c in 0..23u64 {
            if c % 3 == 1 {
                let tx = lg.a.spend(&nk(c), 0, c).unwrap();
                lg.try_spend(&tx).unwrap();
            }
            lg.end_epoch();
        }
        let tx = lg.a.spend(&nk(100), 0, 23).unwrap();
        let mut blocks = cover(4, 0, 23);
        blocks.extend(closing(4, 23, 24));
        let part = lg.v.prune(&blocks);
        assert_eq!(part.commitment(), lg.v.commitment());
        part.accept(&tx).unwrap();
        let ws = lg.a.insert(&tx).unwrap();
        // The part, the spend and its insertions as they come over a wire: the checks below are of what was read.
        let sent = (part.to_bytes(), spend_to_bytes(&tx, &ws));
        assert!((0..sent.0.len()).step_by(97).all(|n| RoutedVerifier::from_bytes(&sent.0[..n]).is_none()));
        assert!((0..sent.1.len()).step_by(997).all(|n| spend_from_bytes(&sent.1[..n]).is_none()));
        assert!(spend_from_bytes(&[&sent.1[..], &[0]].concat()).is_none());
        let mut part = RoutedVerifier::from_bytes(&sent.0).unwrap();
        assert_eq!(part.commitment(), lg.v.commitment());
        let (tx, read) = spend_from_bytes(&sent.1).unwrap();
        assert_eq!(read, ws);
        part.accept(&tx).unwrap();
        part.commit(&tx, &ws).unwrap();
        lg.v.commit(&tx, &ws).unwrap();
        part.end_epoch().unwrap();
        lg.end_epoch();
        assert_eq!(part.commitment(), lg.v.commitment());
        // a part that does not reach a cover block cannot say
        let bare = lg.v.prune(&[]);
        let tx = lg.a.spend(&nk(101), 0, 24).unwrap();
        assert!(matches!(bare.accept(&tx), Err(Refusal::Unreached(_))));
    }

    /// Without an attested birth epoch the validator takes its first epoch as every note's. A spend
    /// naming a later one would skip the block of an earlier spend (Lean `late_born_double_spend`):
    /// `accept_born_attested` takes it, `accept` refuses it.
    #[test]
    fn a_later_birth_epoch_is_refused_without_attestation() {
        let mut lg = Ledger::new(3, 8);
        let tx = lg.a.spend(&nk(5), 0, 0).unwrap();
        lg.v.accept(&tx).unwrap();
        let ws = lg.a.insert(&tx).unwrap();
        lg.v.commit(&tx, &ws).unwrap();
        for _ in 0..12 {
            lg.end_epoch();
        }
        // born at 9: the cover of [9, 12) misses epoch 0, and so does the open block of the top level, epochs 8..15
        let late = lg.a.spend(&nk(5), 9, 12).expect("a cover that skips epoch 0");
        assert!(lg.v.accept_born_attested(&late).is_ok());
        assert_eq!(lg.v.accept(&late), Err(Refusal::Born));
        assert!(lg.a.spend(&nk(5), 0, 12).is_none());
    }

    #[test]
    fn a_double_spend_meets_in_the_closed_past() {
        // spent at 3, again at 20 with horizon 20: the cover of [born, 20) holds the block of 3
        let mut lg = Ledger::new(5, 10);
        let born = 2;
        for c in 0..21u64 {
            if c == 3 {
                let tx = lg.a.spend(&nk(9), born, 3).unwrap();
                lg.try_spend(&tx).unwrap();
            }
            if c == 20 {
                assert!(lg.a.spend(&nk(9), born, 20).is_none());
                // Reuse openings of a fresh key: they open the wrong values
                let mut tx = lg.a.spend(&nk(10), born, 20).unwrap();
                tx.nk = nk(9);
                let meet = cover(5, born, 20).into_iter().find(|b| b.contains(3)).unwrap();
                let refused = lg.v.accept_born_attested(&tx);
                assert!(matches!(refused, Err(Refusal::Opening(_))), "{refused:?}");
                eprintln!("double spend of epoch 3 met at block {meet:?}");
            }
            lg.end_epoch();
        }
    }
}
