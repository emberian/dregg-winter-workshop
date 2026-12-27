// SPDX-License-Identifier: AGPL-3.0-or-later
//! Windowed nullifiers. Only the verifier and the two raw windows live at
//! the validator. The archive publishes successive slabs in spend order.
//! Replaying them is wallet/prover work. No per-note request leaves a wallet.
//!
//! Alongside the MMR we authenticate a sorted-gap index of its union. At
//! every spend we verify two path updates into the working index (cut, append).
//! Sealing promotes that root. Thus one 64-sibling interval opening discharges
//! the entire sealed cover, even if the wallet lies about the note's birth.
//! No changing-length receipt or unverified claim digest is accepted.
//!
//! A depth-w tree has W slots including the sentinel. The Wth spend checks
//! the last unsplit gap and commits the split key separately in the seal.
//! This preserves W spends per window without allocating a W+1st slot.
//! See PanZk.Pool.WindowedTachygrams for the fold and wire hash functions.
#![forbid(unsafe_code)]

extern crate alloc;

use self::alloc::{collections::BTreeMap, vec, vec::Vec};
use core::cmp::Ordering;
use dsig_field::keccak::{hash_leaf, hash_node, turboshake256};

pub type Nullifier = [u8; 32];
pub type Digest = [u8; 50];
const INDEX: u8 = 64;
const ZERO: Digest = [0; 50];
const MAX: Digest = [255; 50];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    Depth,
    Capacity,
    Spent,
    Inconsistent,
    BadOpening,
    BadUpdate,
    BadPeaks,
}

type Checked<T> = Result<T, Refusal>;

// LE comparison of 400-bit integers, including v5's clamped global key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Key(Digest);

impl Ord for Key {
    fn cmp(&self, rhs: &Self) -> Ordering {
        self.0.iter().rev().cmp(rhs.0.iter().rev())
    }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}

fn key(nf: Nullifier) -> Key {
    let mut msg = [0; 42];
    msg[..10].copy_from_slice(b"DRG-GNF/v1");
    msg[10..].copy_from_slice(&nf);
    let mut out = ZERO;
    turboshake256(&msg, 0x1f, &mut out);
    out[49] = 1 + out[49] % 254;
    Key(out)
}

fn leaf(lo: Digest, hi: Digest) -> Digest {
    let mut buf = [0; 100];
    buf[..50].copy_from_slice(&lo);
    buf[50..].copy_from_slice(&hi);
    hash_leaf(&buf)
}

fn number(n: u64) -> Digest {
    let mut out = ZERO;
    out[..8].copy_from_slice(&n.to_le_bytes());
    out
}

fn tagged(tag: &[u8], left: Digest, right: Digest) -> Digest {
    let mut buf = [0; 136];
    let n = tag.len();
    buf[..n].copy_from_slice(tag);
    buf[n..n + 50].copy_from_slice(&left);
    buf[n + 50..n + 100].copy_from_slice(&right);
    let mut out = ZERO;
    turboshake256(&buf[..n + 100], 0x1f, &mut out);
    out
}

fn genesis(depth: u8) -> Digest {
    let mut z = leaf(ZERO, ZERO);
    let mut root = leaf(ZERO, MAX);
    for _ in 0..depth {
        root = hash_node(&root, &z);
        z = hash_node(&z, &z);
    }
    root
}

fn slab_root(gap: Digest, last: Digest) -> Digest {
    hash_node(&gap, &leaf(last, last))
}

// Increasing heights, newest peak first. The bit mask is window_idx.
// The empty bag and each ordered peak are domain separated.
fn bag(peaks: &[Digest]) -> Digest {
    peaks
        .iter()
        .rev()
        .fold(tagged(b"DRG-W0/v1", ZERO, ZERO), |acc, p| {
            tagged(b"DRG-WB/v1", *p, acc)
        })
}

fn carry(peaks: &mut Vec<Digest>, count: u64, root: Digest) {
    let mut r = tagged(b"DRG-WL/v1", number(count), root);
    for left in peaks.drain(..count.trailing_ones() as usize) {
        r = tagged(b"DRG-WM/v1", left, r);
    }
    peaks.insert(0, r);
}

// Top-down siblings, in the order of SortedGapNft.merkleEvalPath.
fn climb(mut idx: u64, mut h: Digest, siblings: &[Digest]) -> Digest {
    for s in siblings.iter().rev() {
        h = if idx & 1 == 0 {
            hash_node(&h, s)
        } else {
            hash_node(s, &h)
        };
        idx >>= 1;
    }
    h
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Opening {
    idx: u64,
    lo: Digest,
    hi: Digest,
    siblings: Vec<Digest>,
}

impl Opening {
    fn check(&self, x: Key, depth: u8, root: Digest) -> bool {
        self.siblings.len() == depth as usize
            && (self.idx as u128) < (1u128 << depth)
            && Key(self.lo) < x
            && x < Key(self.hi)
            && climb(self.idx, leaf(self.lo, self.hi), &self.siblings) == root
    }

    fn split(
        &self,
        x: Key,
        depth: u8,
        root: Digest,
        next: u64,
        tail: &[Digest],
    ) -> Checked<Digest> {
        if self.idx >= next
            || (next as u128) >= (1u128 << depth)
            || tail.len() != depth as usize
            || !self.check(x, depth, root)
        {
            return Err(Refusal::BadUpdate);
        }
        let cut = climb(self.idx, leaf(self.lo, x.0), &self.siblings);
        if climb(next, leaf(ZERO, ZERO), tail) != cut {
            return Err(Refusal::BadUpdate);
        }
        Ok(climb(next, leaf(x.0, self.hi), tail))
    }
}

/// Sole consensus state. The opening count and auxiliary roots are
/// authenticated preimages, never additional trusted inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WindowedVState {
    pub window_idx: u64,
    pub active_depth: u8,
    pub active_root: Digest,
    pub sealed_mmr_root: Digest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Roots {
    next: u64,
    current: Digest,
    working: Digest,
    previous: Digest,
    last: Digest,
    sealed: Digest,
    peaks: Digest,
}

impl Roots {
    fn view(self, window_idx: u64, active_depth: u8) -> WindowedVState {
        let meta = leaf(number(self.next), ZERO);
        let prev = slab_root(self.previous, self.last);
        WindowedVState {
            window_idx,
            active_depth,
            active_root: hash_node(&self.current, &hash_node(&meta, &self.working)),
            sealed_mmr_root: hash_node(&self.peaks, &hash_node(&prev, &self.sealed)),
        }
    }
}

/// Frozen and live non-membership witness. Exactly 64 + 2w siblings.
/// The public statement supplies the nullifier, so swapping notes requires
/// rechecking all three strict inequalities.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TachystampFoldWitness {
    roots: Roots,
    sealed: Opening,
    previous: Opening,
    current: Opening,
}

impl TachystampFoldWitness {
    pub fn sibling_count(&self) -> usize {
        self.sealed.siblings.len() + self.previous.siblings.len() + self.current.siblings.len()
    }
}

/// Additional live update paths. The old peaks are opened only on seal
/// (at most 64 digests). They are checked against the old bag before carry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpendWitness {
    pub stamp: TachystampFoldWitness,
    working: Opening,
    work_tail: Vec<Digest>,
    active_tail: Vec<Digest>,
    peaks: Vec<Digest>,
}

fn width(w: u8) -> Checked<u64> {
    // A raw window must also be addressable on the target.
    let n = 1u64.checked_shl(w.into()).ok_or(Refusal::Depth)?;
    if n > (isize::MAX as u64) / 32 {
        return Err(Refusal::Depth);
    }
    Ok(n)
}

impl WindowedVState {
    pub fn genesis(w: u8) -> Checked<Self> {
        width(w)?;
        let current = genesis(w);
        let sealed = genesis(INDEX);
        Ok(Roots {
            next: 1,
            current,
            working: sealed,
            previous: current,
            last: ZERO,
            sealed,
            peaks: bag(&[]),
        }
        .view(0, w))
    }

    /// Only the settled state, public nf and stamp are read on frozen exit.
    pub fn frozen_accepts(&self, nf: Nullifier, stamp: &TachystampFoldWitness) -> bool {
        let w = self.active_depth;
        let Ok(n) = width(w) else { return false };
        let r = stamp.roots;
        let x = key(nf);
        (1..=n).contains(&r.next)
            && r.view(self.window_idx, w) == *self
            && r.last != x.0
            && stamp.previous.check(x, w, r.previous)
            && stamp.current.check(x, w, r.current)
            && stamp.sealed.check(x, INDEX, r.sealed)
    }

    /// Check every change, including promotion of the working union. Refuse
    /// before changing state if the 64-bit index has no vacant slot.
    pub fn step(&self, nf: Nullifier, proof: &SpendWitness) -> Checked<Self> {
        let w = self.active_depth;
        let n = width(w)?;
        let e = self.window_idx;
        if !self.frozen_accepts(nf, &proof.stamp) {
            return Err(Refusal::BadOpening);
        }
        let mut r = proof.stamp.roots;
        let x = key(nf);
        let slot = e
            .checked_mul(n)
            .and_then(|a| a.checked_add(r.next))
            .ok_or(Refusal::Capacity)?;
        r.working = proof
            .working
            .split(x, INDEX, r.working, slot, &proof.work_tail)?;
        if r.next == n {
            if !proof.active_tail.is_empty()
                || proof.peaks.len() != e.count_ones() as usize
                || bag(&proof.peaks) != r.peaks
            {
                return Err(Refusal::BadPeaks);
            }
            let mut peaks = proof.peaks.clone();
            carry(&mut peaks, e, slab_root(r.current, x.0));
            r.peaks = bag(&peaks);
            r.previous = r.current;
            r.last = x.0;
            r.sealed = r.working;
            r.current = genesis(w);
            r.next = 1;
            Ok(r.view(e.checked_add(1).ok_or(Refusal::Capacity)?, w))
        } else {
            if !proof.peaks.is_empty() {
                return Err(Refusal::BadPeaks);
            }
            r.current = proof
                .stamp
                .current
                .split(x, w, r.current, r.next, &proof.active_tail)?;
            r.next += 1;
            Ok(r.view(e, w))
        }
    }
}

/// Raw insertion order is a lossless encoding of the two gap trees.
/// No archive pointer, index nodes, receipts or old peaks are retained.
#[derive(Debug)]
pub struct WindowedTachygramState {
    view: WindowedVState,
    previous: Vec<Nullifier>,
    current: Vec<Nullifier>,
}

impl WindowedTachygramState {
    pub fn new(w: u8) -> Checked<Self> {
        Ok(Self {
            view: WindowedVState::genesis(w)?,
            previous: Vec::new(),
            current: Vec::new(),
        })
    }

    pub fn view(&self) -> WindowedVState {
        self.view
    }

    pub fn active_spends(&self) -> usize {
        self.previous.len() + self.current.len()
    }

    pub fn active_payload_bytes(&self) -> usize {
        (self.previous.capacity() + self.current.capacity()) * 32
    }

    /// At rollover the caller can publish the returned slab. We discard the
    /// previous window before copying this one. Refusal is atomic.
    pub fn spend(
        &mut self,
        nf: Nullifier,
        proof: &SpendWitness,
    ) -> Checked<Option<Vec<Nullifier>>> {
        let next = self.view.step(nf, proof)?;
        if self.current.len() == self.current.capacity() {
            let cap = width(self.view.active_depth)? as usize;
            let grow = (cap - self.current.len()).min(self.current.len().max(1));
            self.current.reserve_exact(grow);
        }
        self.current.push(nf);
        let seal = next.window_idx != self.view.window_idx;
        self.view = next;
        if seal {
            self.previous = core::mem::take(&mut self.current);
            Ok(Some(self.previous.clone()))
        } else {
            Ok(None)
        }
    }

    pub fn current_slab(&self) -> &[Nullifier] {
        &self.current
    }
}

/// Public data, stored separately. A follower may stream these pages into
/// the wallet without getting any user-specific query.
#[derive(Default, Debug, Clone)]
pub struct SealedWindowArchive {
    pub slabs: Vec<Vec<Nullifier>>,
}

// Only a wallet or a public archive builder needs a materialized index.
// Sparse binary Merkle tree plus predecessor lookup by the left gap endpoint.
struct Gaps {
    depth: u8,
    next: u128,
    by_lo: BTreeMap<Key, (u64, Digest)>,
    nodes: BTreeMap<(u8, u64), Digest>,
    empty: Vec<Digest>,
}

impl Gaps {
    fn new(depth: u8) -> Self {
        let mut empty = vec![leaf(ZERO, ZERO)];
        for h in 0..depth as usize {
            empty.push(hash_node(&empty[h], &empty[h]));
        }
        let mut g = Self {
            depth,
            next: 1,
            by_lo: BTreeMap::new(),
            nodes: BTreeMap::new(),
            empty,
        };
        g.set(0, Key(ZERO), MAX);
        g
    }

    fn node(&self, h: u8, i: u64) -> Digest {
        self.nodes
            .get(&(h, i))
            .copied()
            .unwrap_or(self.empty[h as usize])
    }

    fn root(&self) -> Digest {
        self.node(self.depth, 0)
    }

    fn set(&mut self, mut i: u64, lo: Key, hi: Digest) {
        self.by_lo.insert(lo, (i, hi));
        let mut r = leaf(lo.0, hi);
        self.nodes.insert((0, i), r);
        for h in 0..self.depth {
            let s = self.node(h, i ^ 1);
            r = if i & 1 == 0 {
                hash_node(&r, &s)
            } else {
                hash_node(&s, &r)
            };
            i >>= 1;
            self.nodes.insert((h + 1, i), r);
        }
    }

    fn path(&self, i: u64) -> Vec<Digest> {
        (0..self.depth)
            .rev()
            .map(|h| self.node(h, (i >> h) ^ 1))
            .collect()
    }

    fn gap(&self, x: Key) -> Checked<(u64, Key, Digest)> {
        let (&lo, &(idx, hi)) = self.by_lo.range(..x).next_back().ok_or(Refusal::Spent)?;
        if x >= Key(hi) {
            return Err(Refusal::Spent);
        }
        Ok((idx, lo, hi))
    }

    fn open(&self, x: Key) -> Checked<Opening> {
        let (idx, lo, hi) = self.gap(x)?;
        Ok(Opening {
            idx,
            lo: lo.0,
            hi,
            siblings: self.path(idx),
        })
    }

    fn vacant(&self) -> Checked<u64> {
        if self.next >= 1u128 << self.depth {
            return Err(Refusal::Capacity);
        }
        Ok(self.next as u64)
    }

    // The sibling that contains the cut is the only one that changes
    // along the append path. No copy or mutation of the archive is needed.
    fn tail(&self, x: Key, cut: &Opening) -> Checked<Vec<Digest>> {
        let next = self.vacant()?;
        let mut path = self.path(next);
        let h = (next ^ cut.idx).ilog2() as usize;
        let pos = self.depth as usize - 1 - h;
        path[pos] = climb(cut.idx, leaf(cut.lo, x.0), &cut.siblings[pos + 1..]);
        Ok(path)
    }

    fn insert(&mut self, x: Key) -> Checked<()> {
        let (idx, lo, hi) = self.gap(x)?;
        let next = self.vacant()?;
        self.set(idx, lo, x.0);
        self.set(next, x, hi);
        self.next += 1;
        Ok(())
    }
}

/// A reusable public checkpoint. Its caller can resume with just the new
/// slabs. Failure consumes an inconsistent checkpoint, never publishes it.
pub struct ObliviousTachystampService {
    w: u8,
    count: u64,
    peaks: Vec<Digest>,
    sealed: Gaps,
    working: Gaps,
    pending: Vec<Nullifier>,
    previous: Gaps,
    last: Digest,
}

/// All note-specific lookups are local to this object.
pub struct WalletSnapshot {
    checkpoint: ObliviousTachystampService,
    current: Gaps,
    roots: Roots,
}

impl ObliviousTachystampService {
    pub fn new(w: u8) -> Checked<Self> {
        width(w)?;
        Ok(Self {
            w,
            count: 0,
            peaks: Vec::new(),
            sealed: Gaps::new(INDEX),
            working: Gaps::new(INDEX),
            pending: Vec::new(),
            previous: Gaps::new(w),
            last: ZERO,
        })
    }

    /// The inputs are the same for every wallet. Authenticate the complete
    /// ordered suffix plus the partial window against an independent head.
    pub fn fast_forward(
        mut self,
        head: WindowedVState,
        suffix: &SealedWindowArchive,
        active: &[Nullifier],
    ) -> Checked<WalletSnapshot> {
        let w = self.w;
        let n = width(w)? as usize;
        if w != head.active_depth
            || active.len() >= n
            || self.count.checked_add(suffix.slabs.len() as u64) != Some(head.window_idx)
        {
            return Err(Refusal::Inconsistent);
        }
        // The checkpoint already inserted its partial window into working.
        // Require an extension (restart from genesis on a different fork).
        // No copy or rescan of an old index on resume.
        let first = suffix.slabs.first().map_or(active, Vec::as_slice);
        if !first.starts_with(&self.pending) {
            return Err(Refusal::Inconsistent);
        }
        let mut skip = self.pending.len();
        for slab in &suffix.slabs {
            if slab.len() != n {
                return Err(Refusal::Inconsistent);
            }
            let mut g = Gaps::new(w);
            for &nf in &slab[..n - 1] {
                let x = key(nf);
                g.insert(x)?;
                self.sealed.insert(x)?;
                if skip == 0 {
                    self.working.insert(x)?;
                } else {
                    skip -= 1;
                }
            }
            let last = key(slab[n - 1]);
            g.gap(last)?;
            self.sealed.insert(last)?;
            self.working.insert(last)?;
            carry(&mut self.peaks, self.count, slab_root(g.root(), last.0));
            self.last = last.0;
            self.previous = g;
            self.count += 1;
        }
        let mut current = Gaps::new(w);
        for (i, &nf) in active.iter().enumerate() {
            let x = key(nf);
            current.insert(x)?;
            if i >= skip {
                self.working.insert(x)?;
            }
        }
        self.pending = active.to_vec();
        let roots = Roots {
            next: current.next as u64,
            current: current.root(),
            working: self.working.root(),
            previous: self.previous.root(),
            last: self.last,
            sealed: self.sealed.root(),
            peaks: bag(&self.peaks),
        };
        if roots.view(self.count, w) != head {
            return Err(Refusal::Inconsistent);
        }
        Ok(WalletSnapshot {
            checkpoint: self,
            current,
            roots,
        })
    }
}

impl WalletSnapshot {
    pub fn resume(self) -> ObliviousTachystampService {
        self.checkpoint
    }

    /// One opening of the union certifies every member of every dyadic
    /// block, including those before birth. No birth hint is transmitted.
    pub fn stamp(&self, nf: Nullifier) -> Checked<TachystampFoldWitness> {
        let x = key(nf);
        if self.roots.last == x.0 {
            return Err(Refusal::Spent);
        }
        Ok(TachystampFoldWitness {
            roots: self.roots,
            sealed: self.checkpoint.sealed.open(x)?,
            previous: self.checkpoint.previous.open(x)?,
            current: self.current.open(x)?,
        })
    }

    pub fn prepare(&self, nf: Nullifier) -> Checked<SpendWitness> {
        let stamp = self.stamp(nf)?;
        let x = key(nf);
        let working = self.checkpoint.working.open(x)?;
        let work_tail = self.checkpoint.working.tail(x, &working)?;
        let (active_tail, peaks) = if self.roots.next == width(self.checkpoint.w)? {
            (Vec::new(), self.checkpoint.peaks.clone())
        } else {
            (self.current.tail(x, &stamp.current)?, Vec::new())
        };
        Ok(SpendWitness {
            stamp,
            working,
            work_tail,
            active_tail,
            peaks,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sync(s: &WindowedTachygramState, a: &SealedWindowArchive) -> WalletSnapshot {
        ObliviousTachystampService::new(s.view().active_depth)
            .unwrap()
            .fast_forward(s.view(), a, s.current_slab())
            .unwrap()
    }

    fn spend(s: &mut WindowedTachygramState, a: &mut SealedWindowArchive, i: u8) {
        let nf = [i; 32];
        let proof = sync(s, a).prepare(nf).unwrap();
        assert!(s.view().frozen_accepts(nf, &proof.stamp));
        assert_eq!(
            proof.stamp.sibling_count(),
            64 + 2 * s.view().active_depth as usize
        );
        if let Some(page) = s.spend(nf, &proof).unwrap() {
            a.slabs.push(page);
        }
        assert!(!s.view().frozen_accepts(nf, &proof.stamp));
        let cap = 1usize << s.view().active_depth;
        assert!(s.active_spends() <= 2 * cap);
        assert!(s.active_payload_bytes() <= 2 * cap * 32);
    }

    fn filled(w: u8, n: u8) -> (WindowedTachygramState, SealedWindowArchive) {
        let mut s = WindowedTachygramState::new(w).unwrap();
        let mut a = SealedWindowArchive::default();
        for i in 1..=n {
            spend(&mut s, &mut a, i);
        }
        (s, a)
    }

    fn pinned(h: Digest, expected: &str) {
        let actual = h
            .iter()
            .map(|b| alloc::format!("{b:02x}"))
            .collect::<alloc::string::String>();
        assert_eq!(actual, expected);
    }

    #[test]
    fn lean_roots_carries_and_pruning() {
        let (mut s, mut a) = filled(2, 0);
        for (count, active, sealed) in [
            (
                0,
                "597574eff07a9424dad70779c8124d880e05898b6cd602af5c1e9791cded17288dbf184141b44d43e705b7dd1718d70b113b",
                "536f0bc5ab22542cd10f356422f2de6e3c38c2a81f66f1b481c438824b889b9e169c52ea434b9dbccc96de6180a67b4942ae",
            ),
            (
                4,
                "7c96791a6579b3497929fc3dbb5b92bd74c3f65385ce0c09b409a1419f375282fc6900ff4d09a73a83eae2aa3936b3f9ce0d",
                "6a043c65b8c62a4723dc2b61f4507a11c877e543d21d8b390cab54711f26b84e253d9ad36831c11a762757b72f9ca0597e54",
            ),
            (
                8,
                "1096056bb20fdd230d974d1f107e1930f0b9c77c1b1494d2ad61a71b13e49e500e534a0398f253c596504e15fd27a7ae50a7",
                "2e773220b602a89e415c6d869c0406d4aff4844dc7a171ef9eea7ba648205d38eacd124615bef9dde0600b67aac554fc1452",
            ),
            (
                12,
                "dc7f9fdbff62e92f8ca882931e5c656e97e9d102abef60293ccead4430f14365a007bd3e8e242f4e941c5080b347b7cd270c",
                "fdf5d162f70168efeb5cced2a6a212588679b420debe523fabf20b3afcbeaabe1e030ba21eaa4565d3ee0b080130417925b8",
            ),
            (
                16,
                "121722176e5a36f12bcd53ace2f6cda34afe2cc6451242d3b1ce38f86006f7d2f52594db4ec219dcf0afd9d0f12463c84670",
                "4fab252ca747762da0351f29400e1d86ecc051c966bde4a854afef1b3f4f1a3c2e35fc81d69cb1ec158ae5d1c8c0a0a67a2e",
            ),
            (
                17,
                "55979c74e6033c8eaeecc435c5bcfa62915a17bf176b0b453ae8ba001ab5798f0fd2b9813ed356a97e3527be61ba72585f11",
                "4fab252ca747762da0351f29400e1d86ecc051c966bde4a854afef1b3f4f1a3c2e35fc81d69cb1ec158ae5d1c8c0a0a67a2e",
            ),
        ] {
            while (4 * a.slabs.len() + s.current_slab().len()) < count {
                let i = 1 + 4 * a.slabs.len() + s.current_slab().len();
                spend(&mut s, &mut a, i as u8);
            }
            pinned(s.view().active_root, active);
            pinned(s.view().sealed_mmr_root, sealed);
            assert_eq!(s.view().window_idx as usize, count / 4);
            assert_eq!(
                s.previous.as_slice(),
                a.slabs.last().map_or(&[][..], Vec::as_slice)
            );
            assert_eq!(
                sync(&s, &a).checkpoint.peaks.len(),
                (count / 4).count_ones() as usize
            );
        }
        assert_eq!(s.active_spends(), 5);
        assert_eq!(s.previous, vec![[13; 32], [14; 32], [15; 32], [16; 32]]);
    }

    #[test]
    fn cold_wallet_and_suffix_resume_match_after_pruning() {
        let (mut s, mut a) = filled(1, 5);
        let old = sync(&s, &a);
        let prefix = a.slabs.len();
        for i in 6..=37 {
            spend(&mut s, &mut a, i);
        }
        let resumed = old
            .resume()
            .fast_forward(
                s.view(),
                &SealedWindowArchive {
                    slabs: a.slabs[prefix..].to_vec(),
                },
                s.current_slab(),
            )
            .unwrap();
        let cold = sync(&s, &a);
        let fresh = [238; 32];
        let p = cold.prepare(fresh).unwrap();
        assert_eq!(resumed.prepare(fresh).unwrap(), p);
        assert!(s.view().frozen_accepts(fresh, &p.stamp));
        for i in 1..=37 {
            assert_eq!(cold.stamp([i; 32]), Err(Refusal::Spent));
            assert!(!s.view().frozen_accepts([i; 32], &p.stamp));
            assert!(s.view().step([i; 32], &p).is_err());
        }
        s.spend(fresh, &p).unwrap();
        let before = s.view();
        assert!(s.spend(fresh, &p).is_err());
        assert_eq!(s.view(), before);
    }

    #[test]
    fn rejects_forged_paths_peaks_and_reordered_slabs_atomically() {
        let (mut s, mut a) = filled(2, 15);
        let nf = [16; 32];
        let p = sync(&s, &a).prepare(nf).unwrap();
        let before = s.view();
        for attack in 0..9 {
            let mut q = p.clone();
            match attack {
                0 => q.stamp.sealed.siblings[5][17] ^= 1,
                1 => q.stamp.roots.previous[0] ^= 1,
                2 => q.stamp.roots.next -= 1,
                3 => q.peaks.swap(0, 1),
                4 => q.work_tail[63][0] ^= 1,
                5 => q.stamp.previous.siblings.clear(),
                6 => q.stamp.current.idx = 4,
                7 => q.working.hi[0] ^= 1,
                _ => q.stamp.roots.sealed = genesis(INDEX),
            }
            assert!(s.spend(nf, &q).is_err());
            assert_eq!(s.view(), before);
            assert_eq!(s.active_spends(), 7);
        }
        a.slabs.swap(0, 1);
        assert!(
            ObliviousTachystampService::new(2)
                .unwrap()
                .fast_forward(before, &a, s.current_slab())
                .is_err()
        );
        a.slabs.pop();
        assert!(
            ObliviousTachystampService::new(2)
                .unwrap()
                .fast_forward(before, &a, s.current_slab())
                .is_err()
        );
    }

    #[test]
    fn singleton_windows_and_default_budget() {
        let (s, a) = filled(0, 9);
        assert_eq!(s.active_spends(), 1);
        let wallet = sync(&s, &a);
        assert_eq!(wallet.stamp([8; 32]), Err(Refusal::Spent));
        assert_eq!(wallet.stamp([10; 32]).unwrap().sibling_count(), 64);
        assert_eq!(width(16).unwrap() * 2 * 32, 4 * 1024 * 1024);
        assert_eq!(WindowedVState::genesis(64), Err(Refusal::Depth));
        let (mut s, mut a) = filled(16, 0);
        spend(&mut s, &mut a, 1);
        let mut p = sync(&s, &a).prepare([2; 32]).unwrap();
        p.active_tail[0][0] ^= 1;
        assert_eq!(s.spend([2; 32], &p), Err(Refusal::BadUpdate));
    }

    #[test]
    fn every_position_and_singleton_replay() {
        for w in [0, 1, 2, 3] {
            let (mut s, mut a) = filled(w, 0);
            let mut resume = ObliviousTachystampService::new(w).unwrap();
            let mut seen = 0;
            for i in 1..=33 {
                let suffix = SealedWindowArchive {
                    slabs: a.slabs[seen..].to_vec(),
                };
                let wallet = resume
                    .fast_forward(s.view(), &suffix, s.current_slab())
                    .unwrap();
                seen = a.slabs.len();
                let p = wallet.prepare([i; 32]).unwrap();
                for j in 1..i {
                    assert_eq!(wallet.prepare([j; 32]), Err(Refusal::Spent));
                    assert!(!s.view().frozen_accepts([j; 32], &p.stamp));
                    assert!(s.view().step([j; 32], &p).is_err());
                }
                if let Some(page) = s.spend([i; 32], &p).unwrap() {
                    assert_eq!(page.last(), Some(&[i; 32]));
                    a.slabs.push(page);
                }
                resume = wallet.resume();
            }
            assert_eq!(sync(&s, &a).stamp([1; 32]), Err(Refusal::Spent));
        }
    }

    #[test]
    fn replay_refuses_truncation_duplication_and_changed_tips() {
        let (s, a) = filled(2, 13);
        for edit in 0..5 {
            let mut b = a.clone();
            let mut current = s.current_slab().to_vec();
            match edit {
                0 => {
                    b.slabs[1].pop();
                }
                1 => b.slabs[1] = b.slabs[0].clone(),
                2 => b.slabs[0][3] = [99; 32],
                3 => core::mem::swap(&mut b.slabs[2][3], &mut current[0]),
                _ => current[0] = [201; 32],
            }
            assert!(
                ObliviousTachystampService::new(2)
                    .unwrap()
                    .fast_forward(s.view(), &b, &current)
                    .is_err()
            );
        }
    }

    #[test]
    fn union_excludes_pruned_spend_even_with_genuine_active_openings() {
        let (s, a) = filled(2, 10);
        let wallet = sync(&s, &a);
        // All other checks pass for the old last split of window zero.
        // Only the promoted union can tell that it has already been spent.
        let nf = [4; 32];
        let x = key(nf);
        let mut stamp = wallet.stamp([90; 32]).unwrap();
        stamp.current = wallet.current.open(x).unwrap();
        stamp.previous = wallet.checkpoint.previous.open(x).unwrap();
        assert!(stamp.current.check(x, 2, stamp.roots.current));
        assert!(stamp.previous.check(x, 2, stamp.roots.previous));
        assert_ne!(stamp.roots.last, x.0);
        assert!(!s.view().frozen_accepts(nf, &stamp));
        assert_eq!(wallet.checkpoint.sealed.open(x), Err(Refusal::Spent));
    }
}
