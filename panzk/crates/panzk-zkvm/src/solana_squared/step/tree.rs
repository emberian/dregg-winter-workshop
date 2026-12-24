// SPDX-License-Identifier: AGPL-3.0-or-later
//! The trees that a ledger's state is committed by. A copy shares all its nodes with what it was copied from, and a change makes the nodes of one path
//! again, so trying an action on a copy of the ledger costs the same whatever the ledger's size.

use std::sync::{Arc, OnceLock};

use super::{DEPTH, Root, ZERO, h};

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
    pub fn leaf(&self, i: u64) -> Root {
        self.at(i).map_or(ZERO, |n| n.hash)
    }

    /// What is kept with the leaf at `i`.
    pub fn get(&self, i: u64) -> Option<&V> {
        self.at(i).and_then(|n| if let Down::Leaf(v) = &n.down { Some(v) } else { None })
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
}
