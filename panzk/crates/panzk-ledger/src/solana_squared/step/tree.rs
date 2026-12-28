// SPDX-License-Identifier: AGPL-3.0-or-later
//! The trees that a ledger's state is committed by. A copy shares all its nodes with what it was copied from, and a change makes the nodes of one path
//! again, so trying an action on a copy of the ledger costs the same whatever the ledger's size.

use std::sync::{Arc, OnceLock};

use dsig_solana_wire::places::{TREES, digit, place};

use super::{DEPTH, Root, ZERO, chain, h};

/// The roots of empty trees of `0..=DEPTH` levels.
fn empty(level: usize) -> Root {
    static E: OnceLock<Vec<Root>> = OnceLock::new();
    E.get_or_init(|| std::iter::successors(Some(ZERO), |x| Some(h(*x, *x))).take(DEPTH + 1).collect())[level]
}

type Link<V> = Option<Arc<Node<V>>>;

#[derive(Debug)]
struct Node<V> {
    hash: Root,
    down: Down<V>,
}

#[derive(Debug)]
enum Down<V> {
    /// What the leaf's digest is of, for whoever keeps it.
    Leaf(V),
    Two([Link<V>; 2]),
}

/// A tree of [`DEPTH`] levels, all but the nodes over its leaves the empty tree's.
#[derive(Debug)]
pub(super) struct Tree<V>(Link<V>);

impl<V> Clone for Tree<V> {
    fn clone(&self) -> Self {
        Tree(self.0.clone())
    }
}

impl<V> Default for Tree<V> {
    fn default() -> Self {
        Tree(None)
    }
}

impl<V> Tree<V> {
    pub fn root(&self) -> Root {
        self.0.as_ref().map_or_else(|| empty(DEPTH), |n| n.hash)
    }

    /// The leaf at `i`: zero where there is none.
    #[cfg(test)]
    pub fn leaf(&self, i: u64) -> Root {
        self.at(i).map_or(ZERO, |n| n.hash)
    }

    /// What is kept with the leaf at `i`.
    pub fn get(&self, i: u64) -> Option<&V> {
        self.at(i).and_then(|n| if let Down::Leaf(v) = &n.down { Some(v) } else { None })
    }

    /// The leaves that are not the same in `self` and `other`, each as both have it. What two trees share is not walked, so of a tree and its copy this costs what was put into the copy.
    fn unlike<'a>(&'a self, other: &'a Self) -> Vec<[Option<&'a V>; 2]> {
        fn walk<'a, V>(at: [Option<&'a Node<V>>; 2], out: &mut Vec<[Option<&'a V>; 2]>) {
            if at[0].map(|n| n.hash) == at[1].map(|n| n.hash) {
                return;
            }
            let leaf = |n: Option<&'a Node<V>>| n.and_then(|n| if let Down::Leaf(v) = &n.down { Some(v) } else { None });
            let leaves = at.map(leaf);
            if leaves.iter().any(Option::is_some) {
                return out.push(leaves);
            }
            (0..2).for_each(|side| walk(at.map(|n| n.and_then(|n| kid(n, side).as_deref())), out));
        }
        let mut out = vec![];
        walk([self.0.as_deref(), other.0.as_deref()], &mut out);
        out
    }

    fn at(&self, i: u64) -> Option<&Node<V>> {
        (0..DEPTH).rev().try_fold(self.0.as_deref()?, |n, l| kid(n, i >> l & 1).as_deref())
    }

    /// The siblings on the path of leaf `i`, from the leaf up.
    pub fn siblings(&self, i: u64) -> Vec<Root> {
        let mut sibs = vec![ZERO; DEPTH];
        let mut n = self.0.as_deref();
        for l in (0..DEPTH).rev() {
            let side = i >> l & 1;
            sibs[l] = n.and_then(|n| kid(n, side ^ 1).as_ref()).map_or_else(|| empty(l), |n| n.hash);
            n = n.and_then(|n| kid(n, side).as_deref());
        }
        sibs
    }

    /// Set leaf `i`, and return the siblings on its path.
    pub fn put(&mut self, i: u64, hash: Root, v: V) -> Vec<Root> {
        let sibs = self.siblings(i);
        // The links beside the path, from the top down.
        let mut beside: Vec<Link<V>> = Vec::with_capacity(DEPTH);
        let mut n = self.0.as_deref();
        for l in (0..DEPTH).rev() {
            let side = i >> l & 1;
            beside.push(n.and_then(|n| kid(n, side ^ 1).clone()));
            n = n.and_then(|n| kid(n, side).as_deref());
        }
        let mut x = Arc::new(Node { hash, down: Down::Leaf(v) });
        for (l, s) in sibs.iter().enumerate() {
            let other = beside.pop().expect("one a level");
            x = Arc::new(if i >> l & 1 == 1 {
                Node { hash: h(*s, x.hash), down: Down::Two([other, Some(x)]) }
            } else {
                Node { hash: h(x.hash, *s), down: Down::Two([Some(x), other]) }
            });
        }
        self.0 = Some(x);
        sibs
    }

    /// The leaves that are not zero, in order, each with its place.
    pub fn leaves(&self) -> Vec<(u64, Root, &V)> {
        fn walk<'a, V>(n: &'a Node<V>, i: u64, out: &mut Vec<(u64, Root, &'a V)>) {
            match &n.down {
                Down::Leaf(v) => out.extend((n.hash != ZERO).then_some((i, n.hash, v))),
                Down::Two(two) => two.iter().zip(0..).for_each(|(k, side)| {
                    if let Some(k) = k {
                        walk(k, i << 1 | side, out);
                    }
                }),
            }
        }
        let mut out = vec![];
        if let Some(n) = &self.0 {
            walk(n, 0, &mut out);
        }
        out
    }
}

fn kid<V>(n: &Node<V>, side: u64) -> &Link<V> {
    match &n.down {
        Down::Two(two) => &two[side as usize],
        Down::Leaf(_) => &None,
    }
}

/// What a key has in a map, and what its value is the digest of: blocks that begin with the key (Lean `Val`).
pub(super) trait Record: Clone {
    fn blocks(&self, key: &Root) -> Vec<Root>;
}

/// What is over a digit of a place: one key, or a tree of several by their next digit (Lean `cell`).
#[derive(Clone, Debug)]
enum Cell<V> {
    One { key: Root, value: Root, v: V },
    Many(Tree<Cell<V>>),
}

/// A map in which no two keys share a place ([`dsig_solana_wire::places`]). A copy costs nothing, as of a [`Tree`].
#[derive(Clone, Debug)]
pub(super) struct Map<V>(Tree<Cell<V>>);

impl<V> Default for Map<V> {
    fn default() -> Self {
        Map(Tree::default())
    }
}

/// What shows a key in a map, there or not (Lean `Put`): the siblings in each tree over it, the first digit's first; and where another key is alone at the leaf, which tree is the first that
/// the two get, with the blocks of the other's record.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Way {
    pub trees: Vec<Vec<Root>>,
    pub other: Option<(usize, Vec<Root>)>,
}

impl Way {
    /// How many trees, and the siblings of the last one first: what [`dsig_solana_wire::places::found`] reads. For a key that is there.
    pub fn words(&self) -> Vec<u64> {
        debug_assert!(self.other.is_none());
        let sibs = self.trees.iter().rev().flat_map(|t| t.as_flattened().iter().copied());
        std::iter::once(self.trees.len() as u64).chain(sibs).collect()
    }
}

impl<V: Record> Map<V> {
    pub fn root(&self) -> Root {
        self.0.root()
    }

    /// The keys that do not have the same here and in `before`, those that only one of the two has among them, in the order of their places.
    pub fn changed<'a>(&'a self, before: &'a Self) -> Vec<&'a Root> {
        let mut out: Vec<&Root> = vec![];
        for cells in self.0.unlike(&before.0) {
            let of = |c: Option<&'a Cell<V>>| {
                let mut all = vec![];
                match c {
                    Some(Cell::One { key, value, .. }) => all.push((key, value)),
                    Some(Cell::Many(t)) => Self::walk(t, &mut |key, value, _| all.push((key, value))),
                    None => {}
                }
                all
            };
            let [now, was] = cells.map(of);
            out.extend(now.iter().filter(|e| !was.contains(e)).map(|e| e.0));
            out.extend(was.iter().filter(|e| now.iter().all(|n| n.0 != e.0)).map(|e| e.0));
        }
        out
    }

    fn walk<'a>(t: &'a Tree<Cell<V>>, f: &mut impl FnMut(&'a Root, &'a Root, &'a V)) {
        for (_, _, c) in t.leaves() {
            match c {
                Cell::One { key, value, v } => f(key, value, v),
                Cell::Many(t) => Self::walk(t, f),
            }
        }
    }

    fn cell(&self, key: &Root) -> Option<(&Root, &Root, &V)> {
        let at = place(key);
        let mut t = &self.0;
        for q in 0..TREES {
            match t.get(digit(&at, q))? {
                Cell::One { key, value, v } => return Some((key, value, v)),
                Cell::Many(next) => t = next,
            }
        }
        None
    }

    pub fn get(&self, key: &Root) -> Option<&V> {
        self.cell(key).filter(|c| c.0 == key).map(|c| c.2)
    }

    /// The digest of what the key has: zero where it is not there.
    #[cfg(test)]
    pub fn value(&self, key: &Root) -> Root {
        self.cell(key).filter(|c| c.0 == key).map_or(ZERO, |c| *c.1)
    }

    /// Two other keys, or one under a leaf that is a record's: the tree that they get.
    fn alone(q: usize, key: Root, value: Root, v: V) -> Tree<Cell<V>> {
        let mut t = Tree::default();
        t.put(digit(&place(&key), q), value, Cell::One { key, value, v });
        t
    }

    pub fn way(&self, key: &Root) -> Way {
        let at = place(key);
        let (mut t, mut way) = (self.0.clone(), Way::default());
        for q in 0..TREES {
            way.trees.push(t.siblings(digit(&at, q)));
            t = match t.get(digit(&at, q)) {
                Some(Cell::Many(next)) => next.clone(),
                Some(Cell::One { key: k, value, v }) if k != key => {
                    way.other.get_or_insert_with(|| (q + 1, v.blocks(k)));
                    Self::alone(q + 1, *k, *value, v.clone())
                }
                _ => return way,
            };
        }
        unreachable!("two keys with one hash of 256 bits")
    }

    /// Give the key `v`; what showed it before.
    pub fn put(&mut self, key: Root, v: V) -> Way {
        fn into<V: Record>(t: &mut Tree<Cell<V>>, q: usize, at: &Root, key: Root, value: Root, v: V) {
            let i = digit(at, q);
            let mut next = match t.get(i) {
                Some(Cell::Many(next)) => next.clone(),
                Some(Cell::One { key: k, value, v }) if *k != key => Map::alone(q + 1, *k, *value, v.clone()),
                _ => {
                    t.put(i, value, Cell::One { key, value, v });
                    return;
                }
            };
            into(&mut next, q + 1, at, key, value, v);
            t.put(i, h(ZERO, next.root()), Cell::Many(next));
        }
        let way = self.way(&key);
        let value = chain(&v.blocks(&key));
        into(&mut self.0, 0, &place(&key), key, value, v);
        way
    }

    /// A test root with every leaf at the last digit. Extend singleton paths with empty siblings
    /// so tests can open eight real trees without needing keys that share seven digits.
    #[cfg(test)]
    pub(super) fn at_full_depth(&self) -> Self {
        fn extend<V: Record>(t: &Tree<Cell<V>>, q: usize) -> Tree<Cell<V>> {
            if q + 1 == TREES {
                return t.clone();
            }
            let mut deeper = Tree::default();
            for (i, _, cell) in t.leaves() {
                let next = match cell {
                    Cell::One { key, value, v } => Map::alone(q + 1, *key, *value, v.clone()),
                    Cell::Many(next) => next.clone(),
                };
                let child = extend(&next, q + 1);
                deeper.put(i, h(ZERO, child.root()), Cell::Many(child));
            }
            deeper
        }
        Self(extend(&self.0, 0))
    }

    /// The keys, with what they have, in no order that means anything.
    pub fn entries(&self) -> Vec<(&Root, &V)> {
        let mut out = vec![];
        Self::walk(&self.0, &mut |key, _, v| out.push((key, v)));
        out
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;

    /// The tree as its definition has it: a map of all nodes that are not an empty tree's.
    #[derive(Default)]
    struct Plain(HashMap<(usize, u64), Root>);

    impl Plain {
        fn node(&self, l: usize, i: u64) -> Root {
            self.0.get(&(l, i)).copied().unwrap_or_else(|| empty(l))
        }

        fn put(&mut self, i: u64, v: Root) {
            self.0.insert((0, i), v);
            for l in 0..DEPTH {
                let up = i >> (l + 1);
                let x = h(self.node(l, up << 1), self.node(l, up << 1 | 1));
                self.0.insert((l + 1, up), x);
            }
        }
    }

    #[test]
    fn a_tree_is_what_its_definition_says_and_a_change_leaves_its_copies_alone() {
        let (mut t, mut p) = (Tree::default(), Plain::default());
        assert_eq!(t.root(), p.node(DEPTH, 0));
        // Neighbours, both ends, a leaf that is set twice, and some between.
        let places = [0, 1, (1 << DEPTH) - 1, 0x8000_0000, 0x7fff_ffff, 1, 0x1234_5678, 0x1234_5679];
        for (n, i) in (1..).zip(places) {
            let (before, was) = (t.clone(), t.root());
            let sibs = t.put(i, [n, 0, 0, 0], n);
            p.put(i, [n, 0, 0, 0]);
            assert_eq!(t.root(), p.node(DEPTH, 0));
            assert_eq!(sibs, (0..DEPTH).map(|l| p.node(l, (i >> l) ^ 1)).collect::<Vec<_>>());
            assert_eq!((sibs, t.leaf(i), t.get(i)), (t.siblings(i), [n, 0, 0, 0], Some(&n)));
            assert_eq!(before.root(), was);
        }
        let l: Vec<_> = t.leaves().into_iter().map(|(i, _, n)| (i, *n)).collect();
        assert_eq!(l, [(0, 1), (1, 6), (0x1234_5678, 7), (0x1234_5679, 8), (0x7fff_ffff, 5), (0x8000_0000, 4), (0xffff_ffff, 3)]);
        assert_eq!((t.leaf(2), t.get(2)), (ZERO, None));
        // A change on one side makes nothing of the other again.
        let mut next = t.clone();
        next.put(5, [9, 0, 0, 0], 9);
        let right = |t: &Tree<u64>| kid(t.0.as_deref().unwrap(), 1).clone().unwrap();
        assert!(Arc::ptr_eq(&right(&t), &right(&next)));
    }

    #[derive(Clone, Debug, PartialEq)]
    struct Word(u64);

    impl Record for Word {
        fn blocks(&self, key: &Root) -> Vec<Root> {
            vec![*key, [self.0, 0, 0, 0]]
        }
    }

    /// Two keys whose places begin with the same `bits` bits, and a third that shares them all in its low word instead.
    fn near(bits: u32) -> (Root, Root) {
        let mut seen = HashMap::new();
        (1..).find_map(|n| {
            let k = [n, 0, 0, 0];
            seen.insert(place(&k)[0] & ((1 << bits) - 1), k).map(|other| (other, k))
        }).unwrap()
    }

    /// Lean `Put`, as the program checks it: the roots before and after of a key that had `v` and has `w`.
    fn shown(key: &Root, v: Root, w: Root, way: &Way) -> (Root, Root) {
        let (at, trees) = (place(key), way.trees.len());
        let up = |q: usize, u: Root| dsig_solana_wire::places::climb::<()>(digit(&at, q), u, |l| Ok(way.trees[q][l])).unwrap();
        let (mut u, mut n) = (v, w);
        for q in (0..trees).rev() {
            let (t, t_) = (up(q, u), up(q, n));
            if q == 0 {
                return (t, t_);
            }
            u = match &way.other {
                Some((from, r)) if q >= *from => {
                    assert_eq!((v, t), (ZERO, dsig_solana_wire::places::lone(digit(&place(&r[0]), q), chain(r))));
                    chain(r)
                }
                _ => h(ZERO, t),
            };
            n = h(ZERO, t_);
        }
        unreachable!("a tree")
    }

    #[test]
    fn a_key_has_a_place_whoever_else_has_one() {
        // A pair that shares 32 bits takes 2^16 tries by chance; over one given key it would take 2^32.
        let (a, b) = near(32);
        let mut m = Map::default();
        let keys = [a, [7, 0, 0, 0], b, [a[0], 1, 0, 0], [a[0], 2, 3, 4]];
        for (n, k) in (1..).zip(keys) {
            let (was, before) = (m.root(), m.clone());
            assert_eq!((m.get(&k), m.value(&k)), (None, ZERO));
            let way = m.put(k, Word(n));
            assert_eq!(shown(&k, ZERO, m.value(&k), &way), (was, m.root()), "key {n}");
            assert_eq!(before.root(), was);
        }
        // The two that share a digit are in a tree of their own, and each of the five has what it was given.
        assert_eq!(keys.map(|k| m.way(&k).trees.len()), [2, 1, 2, 1, 1]);
        for (n, k) in (1..).zip(keys) {
            let way = m.way(&k);
            assert_eq!((m.get(&k), way.other.is_none()), (Some(&Word(n)), true));
            assert_eq!(shown(&k, m.value(&k), m.value(&k), &way), (m.root(), m.root()));
            let mut words = way.words().into_iter();
            let trees = words.next().unwrap() as usize;
            let mut next = || Ok::<_, ()>(std::array::from_fn(|_| words.next().unwrap()));
            assert_eq!(dsig_solana_wire::places::found(&place(&k), m.value(&k), trees, &mut next), Ok(m.root()));
        }
        // In whatever order they come the map is the same.
        let mut other = Map::default();
        (1..).zip(keys).collect::<Vec<_>>().into_iter().rev().for_each(|(n, k)| drop(other.put(k, Word(n))));
        assert_eq!(other.root(), m.root());
        let mut all: Vec<_> = m.entries().into_iter().map(|(k, w)| (w.0, *k)).collect();
        all.sort_unstable();
        assert_eq!(all, (1..).zip(keys).collect::<Vec<_>>());
    }
}
