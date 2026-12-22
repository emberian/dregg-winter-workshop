// SPDX-License-Identifier: AGPL-3.0-or-later
//! A map from 50-byte keys to 32-byte values under one BLAKE3 root, of which a part answers for the
//! keys it covers.
//!
//! A key's place is the BLAKE3 hash of the key, read bit by bit from the root. A subtree with one key
//! is that key's leaf, so the tree of a map is one tree whatever the order it was filled in. Nothing
//! is ever removed.

use std::collections::BTreeSet;
use std::sync::Arc;

pub type Hash = [u8; 32];

const EMPTY: Hash = [0; 32];

fn hash(tag: &[u8; 8], parts: [&[u8]; 2]) -> Hash {
    let mut h = blake3::Hasher::new();
    h.update(tag);
    parts.iter().for_each(|p| {
        h.update(p);
    });
    *h.finalize().as_bytes()
}

fn place(k: &[u8; 50]) -> Hash {
    hash(b"SSQPLACE", [k, &[]])
}

/// The value of an account's leaf.
pub fn value_hash(bytes: &[u8]) -> Hash {
    hash(b"SSQVALUE", [bytes, &[]])
}

fn leaf_hash(place: &Hash, value: &Hash) -> Hash {
    hash(b"SSQLEAF1", [place, value])
}

fn branch_hash(l: &Hash, r: &Hash) -> Hash {
    hash(b"SSQNODE1", [l, r])
}

fn bit(p: &Hash, i: usize) -> bool {
    p[i / 8] >> (7 - i % 8) & 1 == 1
}

#[derive(Clone, Debug)]
enum Node {
    Empty,
    /// A subtree known by its hash alone.
    Stub(Hash),
    Leaf(Hash, Hash),
    Branch(Hash, Arc<[Node; 2]>),
}

impl Node {
    fn hash(&self) -> Hash {
        match self {
            Node::Empty => EMPTY,
            Node::Stub(h) | Node::Branch(h, _) => *h,
            Node::Leaf(p, v) => leaf_hash(p, v),
        }
    }

    fn branch(l: Node, r: Node) -> Node {
        Node::Branch(branch_hash(&l.hash(), &r.hash()), Arc::new([l, r]))
    }

    fn put(&self, p: &Hash, v: Hash, depth: usize) -> Option<Node> {
        Some(match self {
            Node::Stub(_) => return None,
            Node::Empty => Node::Leaf(*p, v),
            Node::Leaf(q, _) if q == p => Node::Leaf(*p, v),
            // The two leaves part at some later bit; places are 256 bits and differ.
            Node::Leaf(q, _) => {
                let (old, new) = (self.clone(), Node::Empty);
                let pair = if bit(q, depth) { Node::branch(new, old) } else { Node::branch(old, new) };
                pair.put(p, v, depth)?
            }
            Node::Branch(_, kids) => {
                let [l, r] = &**kids;
                if bit(p, depth) { Node::branch(l.clone(), r.put(p, v, depth + 1)?) } else { Node::branch(l.put(p, v, depth + 1)?, r.clone()) }
            }
        })
    }

    fn prune(&self, places: &BTreeSet<Hash>, depth: usize) -> Node {
        match self {
            Node::Branch(h, _) if places.is_empty() => Node::Stub(*h),
            Node::Branch(h, kids) => {
                let (r, l) = places.iter().partition(|p| bit(p, depth));
                Node::Branch(*h, Arc::new([kids[0].prune(&l, depth + 1), kids[1].prune(&r, depth + 1)]))
            }
            Node::Leaf(..) if places.is_empty() => Node::Stub(self.hash()),
            _ => self.clone(),
        }
    }

    fn write(&self, out: &mut Vec<u8>) {
        match self {
            Node::Empty => out.push(0),
            Node::Stub(h) => {
                out.push(1);
                out.extend(h);
            }
            Node::Leaf(p, v) => {
                out.push(2);
                out.extend(p);
                out.extend(v);
            }
            Node::Branch(_, kids) => {
                out.push(3);
                kids.iter().for_each(|k| k.write(out));
            }
        }
    }

    fn read(b: &mut &[u8], depth: usize) -> Option<Node> {
        let mut take = |n: usize| {
            let (a, rest) = b.split_at_checked(n)?;
            *b = rest;
            Some(a)
        };
        let h = |x: &[u8]| -> Hash { x.try_into().expect("32 bytes") };
        Some(match take(1)?[0] {
            0 => Node::Empty,
            1 => Node::Stub(h(take(32)?)),
            2 => Node::Leaf(h(take(32)?), h(take(32)?)),
            3 if depth < 256 => {
                let l = Node::read(b, depth + 1)?;
                Node::branch(l, Node::read(b, depth + 1)?)
            }
            _ => return None,
        })
    }
}

/// The map, or the part of it that answers for some keys.
#[derive(Clone, Debug)]
pub struct Trie(Node);

impl Default for Trie {
    fn default() -> Self {
        Trie(Node::Empty)
    }
}

impl Trie {
    pub fn root(&self) -> Hash {
        self.0.hash()
    }

    /// The value at `k`: `Some(None)` where there is none, `None` where this part cannot say.
    pub fn get(&self, k: &[u8; 50]) -> Option<Option<Hash>> {
        let p = place(k);
        let (mut n, mut depth) = (&self.0, 0);
        loop {
            match n {
                Node::Empty => return Some(None),
                Node::Stub(_) => return None,
                Node::Leaf(q, v) => return Some((*q == p).then_some(*v)),
                Node::Branch(_, kids) => n = &kids[bit(&p, depth) as usize],
            }
            depth += 1;
        }
    }

    /// Set the value at `k`; `None`, and no change, where this part does not reach it.
    pub fn put(&mut self, k: &[u8; 50], v: Hash) -> Option<()> {
        self.0 = self.0.put(&place(k), v, 0)?;
        Some(())
    }

    /// The part that answers for `keys`, with the same root.
    pub fn prune<'a>(&self, keys: impl IntoIterator<Item = &'a [u8; 50]>) -> Trie {
        Trie(self.0.prune(&keys.into_iter().map(place).collect(), 0))
    }

    /// What [`Self::prune`] leaves for one key, as bytes: the key's inclusion or absence proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.0.write(&mut out);
        out
    }

    /// Hashes are computed from what is below them, so the bytes speak for the root this returns.
    pub fn from_bytes(mut b: &[u8]) -> Option<Trie> {
        let n = Node::read(&mut b, 0)?;
        b.is_empty().then_some(Trie(n))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn k(n: u32) -> [u8; 50] {
        let mut x = [0; 50];
        x[..4].copy_from_slice(&n.to_le_bytes());
        x
    }

    #[test]
    fn a_part_answers_and_changes_as_the_whole() {
        let mut t = Trie::default();
        (0..200).for_each(|i| t.put(&k(i), [i as u8; 32]).unwrap());
        let mut other = Trie::default();
        (0..200).rev().for_each(|i| other.put(&k(i), [i as u8; 32]).unwrap());
        assert_eq!(t.root(), other.root(), "the order of filling does not matter");
        // One key there, one not.
        let asked = [k(7), k(1000)];
        let part = Trie::from_bytes(&t.prune(&asked).to_bytes()).unwrap();
        assert_eq!(part.root(), t.root());
        assert_eq!((part.get(&k(7)), part.get(&k(1000))), (Some(Some([7; 32])), Some(None)));
        assert!((0..200).filter(|&i| part.get(&k(i)).is_none()).count() > 180);
        let (mut a, mut b) = (t.clone(), part.clone());
        for key in &asked {
            a.put(key, [9; 32]).unwrap();
            b.put(key, [9; 32]).unwrap();
            assert_eq!(a.root(), b.root());
        }
        let unseen = (0..200).find(|&i| part.get(&k(i)).is_none()).unwrap();
        assert!(b.put(&k(unseen), [0; 32]).is_none());
        // Another value, or a stub in place of the answer.
        let mut bytes = part.to_bytes();
        *bytes.last_mut().unwrap() ^= 1;
        assert!(Trie::from_bytes(&bytes).is_none_or(|p| p.root() != t.root()));
    }
}
