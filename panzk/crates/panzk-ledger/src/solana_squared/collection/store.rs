// SPDX-License-Identifier: AGPL-3.0-or-later
//! Persistent storage for studio drafts. Only the canonical pieces are serialized.
//! Reading a snapshot reconstructs the two trees and the ordered process index.

use std::sync::{Arc, OnceLock};

use dsig_sheetpan::sorted_gap_nft::{GapNftError, KEY_MAX, KEY_MIN, cmp_digest50, hash_merkle_node};

use super::{BatchInsertWitness, CANVAS_WORDS, DEPTH, Digest, Envelope, GapLeaf, NO_PIECE, Record, State, insertion};

// Four 5-bit indices cover the entire studio. A write copies at most four
// chunks of 32 pointers. Even a partially filled tail shares every old image.
const BITS: usize = 5;
const WIDTH: usize = 1 << BITS;
const _: () = assert!(DEPTH == 4 * BITS);

type Chunk<T> = Arc<Vec<Arc<T>>>;
type Page<T> = Arc<Vec<Chunk<T>>>;
type Group<T> = Arc<Vec<Page<T>>>;

/// Read-only, densely numbered entries of a studio snapshot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Column<T> {
    groups: Arc<Vec<Group<T>>>,
    len: usize,
}

impl<T> Default for Column<T> {
    fn default() -> Self {
        Self { groups: Arc::default(), len: 0 }
    }
}

impl<T> Column<T> {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn get(&self, i: usize) -> Option<&T> {
        if i >= self.len {
            return None;
        }
        let [g, p, c, k] = address(i);
        Some(&self.groups[g][p][c][k])
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &T> + DoubleEndedIterator {
        (0..self.len).map(|i| &self[i])
    }

    /// Replace an existing entry or append exactly one.
    pub(super) fn set(&mut self, i: usize, value: T) {
        fn child<T: Clone + Default>(v: &mut Arc<Vec<T>>, i: usize) -> &mut T {
            let v = Arc::make_mut(v);
            if i == v.len() {
                v.push(T::default());
            }
            &mut v[i]
        }
        assert!(i <= self.len && i < 1 << DEPTH);
        let [g, p, c, k] = address(i);
        let chunk = Arc::make_mut(child(child(child(&mut self.groups, g), p), c));
        if i == self.len {
            chunk.push(Arc::new(value));
            self.len += 1;
        } else {
            chunk[k] = Arc::new(value);
        }
    }
}

fn address(i: usize) -> [usize; 4] {
    [3, 2, 1, 0].map(|n| (i >> (BITS * n)) & (WIDTH - 1))
}

impl<T> std::ops::Index<usize> for Column<T> {
    type Output = T;

    fn index(&self, i: usize) -> &T {
        self.get(i).expect("a studio piece in range")
    }
}

impl<'a, T> IntoIterator for &'a Column<T> {
    type Item = &'a T;
    type IntoIter = Box<dyn Iterator<Item = &'a T> + 'a>;

    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}

/// These columns can only be changed together with their Merkle paths through the book.
#[derive(Clone, Debug, Default)]
pub struct Pieces {
    pub records: Column<Record>,
    pub canvases: Column<Box<[u64; CANVAS_WORDS]>>,
    /// The envelope of each piece's present holder.
    pub envelopes: Column<Envelope>,
    pub(super) order: Column<Digest>,
}

/// Empty siblings at each level share the same children. A write detaches just
/// the pairs on the path and updates their hashes on the way back up.
#[derive(Clone)]
pub(super) struct Tree {
    pub(super) root: Digest,
    children: Option<Arc<[Tree; 2]>>,
}

// Formatting an empty subtree recursively would visit all 2^DEPTH slots.
impl std::fmt::Debug for Tree {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Tree").field("root", &self.root).finish_non_exhaustive()
    }
}

impl Tree {
    fn empty(leaf: Digest) -> Self {
        let mut t = Tree { root: leaf, children: None };
        for _ in 0..DEPTH {
            t = Tree { root: hash_merkle_node(&t.root, &t.root), children: Some(Arc::new([t.clone(), t])) };
        }
        t
    }

    pub(super) fn pieces() -> Self {
        static EMPTY: OnceLock<Tree> = OnceLock::new();
        EMPTY.get_or_init(|| Self::empty(NO_PIECE)).clone()
    }

    pub(super) fn path(&self, number: u64) -> Vec<Digest> {
        let mut path = vec![NO_PIECE; DEPTH];
        let mut t = self;
        for level in (0..DEPTH).rev() {
            let side = ((number >> level) & 1) as usize;
            let pair = t.children.as_ref().expect("an internal node");
            path[level] = pair[side ^ 1].root;
            t = &pair[side];
        }
        path
    }

    pub(super) fn set(&mut self, number: u64, hash: Digest) {
        fn write(t: &mut Tree, height: usize, number: u64, hash: Digest) {
            if let Some(children) = &mut t.children {
                let pair = Arc::make_mut(children);
                let side = ((number >> (height - 1)) & 1) as usize;
                write(&mut pair[side], height - 1, number, hash);
                t.root = hash_merkle_node(&pair[0].root, &pair[1].root);
            } else {
                t.root = hash;
            }
        }
        assert!(number < 1 << DEPTH);
        write(self, DEPTH, number, hash);
    }
}

// The sorted-gap tree splits one gap per mint. A small persistent B+ tree
// indexes the live intervals by their inclusive lower bounds in little-endian
// order. The first key is always KEY_MIN and a split never changes a page's
// lower bound. Each leaf also holds its Merkle slot, in mint order.
#[derive(Clone, Debug)]
enum Gaps {
    Leaves(Vec<(GapLeaf, u64)>),
    Branch(Vec<(Digest, Arc<Gaps>)>),
}

impl Gaps {
    fn find(&self, process: &Digest) -> (GapLeaf, u64) {
        match self {
            Self::Leaves(v) => v[v.partition_point(|(g, _)| !cmp_digest50(&g.lo, process).is_gt()) - 1],
            Self::Branch(v) => v[v.partition_point(|(lo, _)| !cmp_digest50(lo, process).is_gt()) - 1].1.find(process),
        }
    }

    /// Split the containing interval. An overflowing page returns its new right sibling.
    fn split(&mut self, process: Digest, free: u64) -> Option<(Digest, Arc<Self>)> {
        let half = WIDTH / 2;
        match self {
            Self::Leaves(v) => {
                let k = v.partition_point(|(g, _)| !cmp_digest50(&g.lo, &process).is_gt());
                let hi = std::mem::replace(&mut v[k - 1].0.hi, process);
                v.insert(k, (GapLeaf { lo: process, hi }, free));
                (v.len() > WIDTH).then(|| (v[half].0.lo, Arc::new(Self::Leaves(v.split_off(half)))))
            }
            Self::Branch(v) => {
                let k = v.partition_point(|(lo, _)| !cmp_digest50(lo, &process).is_gt());
                let right = Arc::make_mut(&mut v[k - 1].1).split(process, free)?;
                v.insert(k, right);
                (v.len() > WIDTH).then(|| (v[half].0, Arc::new(Self::Branch(v.split_off(half)))))
            }
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Processes {
    gaps: Arc<Gaps>,
    pub(super) tree: Tree,
}

impl Processes {
    pub(super) fn new() -> Self {
        static GENESIS: OnceLock<Processes> = OnceLock::new();
        GENESIS.get_or_init(|| {
            let first = GapLeaf { lo: KEY_MIN, hi: KEY_MAX };
            let gaps = Arc::new(Gaps::Leaves(vec![(first, 0)]));
            let mut tree = Tree::empty(GapLeaf::EMPTY.hash());
            tree.set(0, first.hash());
            Self { gaps, tree }
        }).clone()
    }

    pub(super) fn has(&self, process: &Digest) -> bool {
        process != &KEY_MIN && &self.gaps.find(process).0.lo == process
    }

    fn gap(&self, process: &Digest, free: u64) -> Result<(GapLeaf, u64), GapNftError> {
        if process == &KEY_MIN || process == &KEY_MAX {
            return Err(GapNftError::OutOfRange);
        }
        let (leaf, slot) = self.gaps.find(process);
        if !cmp_digest50(&leaf.lo, process).is_lt() || !cmp_digest50(process, &leaf.hi).is_lt() {
            return Err(GapNftError::AlreadySpent);
        }
        if free >= 1 << DEPTH {
            return Err(GapNftError::TreeFull);
        }
        Ok((leaf, slot))
    }

    /// The tail opens against the intermediate root, after updating the head.
    pub(super) fn witness(&self, state: &State, process: Digest) -> Result<BatchInsertWitness, GapNftError> {
        let free = state.count + 1;
        let (leaf, slot) = self.gap(&process, free)?;
        let mut middle = self.tree.clone();
        middle.set(slot, GapLeaf { lo: leaf.lo, hi: process }.hash());
        Ok(insertion(state, process, slot, leaf, self.tree.path(slot), middle.path(free)))
    }

    pub(super) fn insert(&mut self, process: Digest, free: u64) -> Result<(), GapNftError> {
        let (leaf, slot) = self.gap(&process, free)?;
        if let Some(right) = Arc::make_mut(&mut self.gaps).split(process, free) {
            self.gaps = Arc::new(Gaps::Branch(vec![(KEY_MIN, self.gaps.clone()), right]));
        }
        self.tree.set(slot, GapLeaf { lo: leaf.lo, hi: process }.hash());
        self.tree.set(free, GapLeaf { lo: process, hi: leaf.hi }.hash());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Book, CollectionKey, ENVELOPE_BYTES, RECORD_BYTES, art, digest, moved};
    use dsig_sheetpan::sorted_gap_nft::{SortedGapTree, digest50_from_u64, merkle_root_from_path};

    /// The previous dense reconstruction, including the empty siblings of the next mint.
    fn dense(records: &[Record], mut i: usize) -> (Digest, Vec<Digest>) {
        let mut row: Vec<_> = records.iter().map(Record::leaf).collect();
        let (mut empty, mut path) = (NO_PIECE, vec![]);
        for _ in 0..DEPTH {
            path.push(row.get(i ^ 1).copied().unwrap_or(empty));
            row = row.chunks(2).map(|p| hash_merkle_node(&p[0], p.get(1).unwrap_or(&empty))).collect();
            empty = hash_merkle_node(&empty, &empty);
            i >>= 1;
        }
        (row.first().copied().unwrap_or(empty), path)
    }

    fn record(n: u8) -> Record {
        let canvas = [u64::from(n); CANVAS_WORDS];
        let art = digest(&art::art_commit(&canvas));
        let cipher = digest(&art::cipher_commit(&canvas));
        Record { kind: n % 3, art, traits: [2; 50], cipher, content: [4; 50], shown: n % 2 == 0, holder: [5; 50], moves: 0 }
    }

    #[test]
    fn studio_mints_transfers_and_rollbacks_preserve_paths_and_snapshot_bytes() {
        let key = CollectionKey { name: "test".into(), pieces: [[1; 50]; 3], moving: [2; 50] };
        let mut book = Arc::new(Book::new(key.clone()));
        let mut records = vec![];
        let mut bytes = vec![4];
        bytes.extend(b"test");
        bytes.extend(key.pieces.as_flattened());
        bytes.extend(key.moving);
        bytes.extend(65u64.to_le_bytes());
        for n in 0..65u8 {
            let (root, path) = dense(&records, n as usize);
            assert_eq!((book.state().pieces, book.pieces.path(n.into())), (root, path));
            let old = book.clone();
            let process = digest50_from_u64(65 - u64::from(n));
            let canvas = Box::new([u64::from(n); CANVAS_WORDS]);
            let e = Envelope::from_bytes(&[n; ENVELOPE_BYTES]);
            bytes.extend(process);
            let r = record(n);
            r.write(&mut bytes);
            canvas.iter().for_each(|w| bytes.extend(w.to_le_bytes()));
            e.write(&mut bytes);
            Arc::make_mut(&mut book).append(process, r, canvas, e).unwrap();
            records.push(r);
            assert!(!old.has(&process));
            assert_eq!(old.state().pieces, root);
            if n > 0 {
                let i = n as usize - 1;
                assert!(std::ptr::eq(&old.canvases[i], &book.canvases[i]));
                assert!(std::ptr::eq(&old.envelopes[i], &book.envelopes[i]));
            }
        }
        assert_eq!(book.to_bytes(), bytes);
        let restored = Book::from_bytes(&bytes).unwrap();
        assert_eq!((restored.state(), restored.to_bytes()), (book.state(), bytes.clone()));
        for i in 0..=records.len() {
            assert_eq!(restored.pieces.path(i as u64), dense(&records, i).1);
        }
        for i in [0, 31, 32, 64] {
            let mut draft = book.clone();
            let r = moved(&records[i], [42; 50]).unwrap();
            Arc::make_mut(&mut draft).set_holder(i, r, Envelope::from_bytes(&[99; ENVELOPE_BYTES]));
            let mut expected = records.clone();
            expected[i] = r;
            assert_eq!(draft.state().pieces, dense(&expected, i).0);
            assert_eq!(draft.state().processes, book.state().processes);
            assert!(Arc::ptr_eq(&draft.canvases.groups, &book.canvases.groups));
            assert!(Arc::ptr_eq(&draft.processes.gaps, &book.processes.gaps));
            let untouched = (i + 1) % records.len();
            assert!(std::ptr::eq(&draft.records[untouched], &book.records[untouched]));
            assert_eq!(draft.envelopes[i].body, [99; 72]);
            assert_eq!(Book::from_bytes(&draft.to_bytes()).unwrap().state(), draft.state());
            drop(draft);
            assert_eq!(book.to_bytes(), bytes);
        }
        bytes.pop();
        assert!(Book::from_bytes(&bytes).is_none());
    }

    #[test]
    fn snapshot_checks_both_canvas_commitments_and_publication_is_atomic() {
        let key = CollectionKey { name: "é".repeat(32), pieces: [[1; 50]; 3], moving: [2; 50] };
        let mut book = Book::new(key.clone());
        let empty = book.to_bytes();
        assert_eq!(Book::from_bytes(&empty).unwrap().key, key);
        let mut oversized = empty.clone();
        oversized[0] = 65;
        oversized.insert(65, b'x');
        assert!(Book::from_bytes(&oversized).is_none());

        for n in [0, 1] {
            let start = book.to_bytes();
            let state = book.state();
            let path = book.pieces.path(n.into());
            let mut draft = book.clone();
            draft.append([n + 1; 50], record(n), Box::new([u64::from(n); CANVAS_WORDS]), Envelope::from_bytes(&[n; ENVELOPE_BYTES])).unwrap();
            let after = draft.state();
            assert!(book.publish(draft.clone(), state).is_err());
            assert_eq!(book.to_bytes(), start);
            assert_eq!(book.pieces.path(n.into()), path);
            book.publish(draft, after).unwrap();
            let mut encoded = book.to_bytes();
            assert_eq!(Book::from_bytes(&encoded).unwrap().state(), after);
            encoded[start.len() + 50 + RECORD_BYTES] ^= 1;
            assert!(Book::from_bytes(&encoded).is_none(), "canvas {n} is not the record's");
        }
    }

    #[test]
    fn single_process_witness_matches_sorted_gap_tree_through_page_splits() {
        let mut reference = SortedGapTree::new(DEPTH).unwrap();
        let mut processes = Processes::new();
        for count in 0..1100 {
            // Scramble the high bytes as well as low ones, exercising little-endian ordering.
            let mut process = digest50_from_u64(count + 1);
            process[49] = (count * 73) as u8;
            let before = processes.clone();
            let state = State { processes: reference.root(), pieces: NO_PIECE, count };
            let witness = processes.witness(&state, process).unwrap();
            assert_eq!(witness, reference.apply_batch(&[process]).unwrap());
            processes.insert(process, count + 1).unwrap();
            assert_eq!(processes.tree.root, reference.root());
            assert!(processes.has(&process));
            assert_eq!(processes.insert(process, count + 2), Err(GapNftError::AlreadySpent));
            assert_eq!(before.tree.root, state.processes);
            assert!(!before.has(&process));
        }
        // The final free slot can be written. The next is out of range
        // because slot zero is the genesis gap.
        processes.insert([6; 50], (1 << DEPTH) - 1).unwrap();
        let root = processes.tree.root;
        for invalid in [KEY_MIN, KEY_MAX] {
            assert_eq!(processes.insert(invalid, 1101), Err(GapNftError::OutOfRange));
            assert!(!processes.has(&invalid));
        }
        assert_eq!(processes.insert([7; 50], 1 << DEPTH), Err(GapNftError::TreeFull));
        assert_eq!(processes.tree.root, root);
    }

    #[test]
    fn studio_addresses_cross_every_chunk_boundary_and_the_last_merkle_slot() {
        assert_eq!(address(31), [0, 0, 0, 31]);
        assert_eq!(address(32), [0, 0, 1, 0]);
        assert_eq!(address(32768), [1, 0, 0, 0]);
        assert_eq!(address((1 << DEPTH) - 1), [31; 4]);
        let mut column = Column::default();
        for n in 0..=1 << (BITS * 3) {
            column.set(n, n);
        }
        assert!(column.iter().copied().eq(0..column.len()));
        let before = column.clone();
        column.set(1 << (BITS * 3), 1);
        assert!(Arc::ptr_eq(&before.groups[0], &column.groups[0]));
        assert_eq!(before[1 << (BITS * 3)], 1 << (BITS * 3));

        let mut tree = Tree::pieces();
        tree.set(0, [1; 50]);
        let last = (1 << DEPTH) - 1;
        let before = tree.clone();
        let path = tree.path(last);
        tree.set(last, [2; 50]);
        assert_eq!(tree.root, merkle_root_from_path([2; 50], last, &path));
        assert_eq!(before.root, merkle_root_from_path(NO_PIECE, last, &path));
        let left = |t: &Tree| t.children.as_ref().unwrap()[0].children.clone().unwrap();
        assert!(Arc::ptr_eq(&left(&tree), &left(&before)));
    }
}
