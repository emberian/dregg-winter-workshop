// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an account keeps for somebody until they come for it. Strangers can leave things with an account and never come: what each leaves costs the others
//! nothing if nobody has to read past it. So such things are in a tree under one root, and a leg of the account shows those that it is about ([`Aside::part`]),
//! by a path each, however many there are.

use std::collections::{BTreeMap, BTreeSet};

use crate::Hash;
use crate::trie::{Trie, value_hash};

/// Something that is kept, as bytes that say all of it.
pub trait Thing: Clone + PartialEq {
    fn write(&self, out: &mut Vec<u8>);
    fn read(b: &mut &[u8]) -> Option<Self>;
}

/// The part that is here does not say.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unseen;

/// Things by their names: all of them, or some with the tree's root and what is beside their paths.
#[derive(Clone, Debug)]
pub struct Aside<T> {
    here: BTreeMap<Hash, T>,
    tree: Trie,
    whole: bool,
}

impl<T> Default for Aside<T> {
    fn default() -> Self {
        Aside { here: BTreeMap::new(), tree: Trie::default(), whole: true }
    }
}

impl<T: PartialEq> PartialEq for Aside<T> {
    fn eq(&self, o: &Self) -> bool {
        self.whole == o.whole && self.here == o.here && self.tree.root() == o.tree.root()
    }
}
impl<T: Eq> Eq for Aside<T> {}

fn key(name: &Hash) -> [u8; 50] {
    let mut k = [0; 50];
    k[..32].copy_from_slice(name);
    k
}

fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
    let (x, rest) = b.split_first_chunk()?;
    *b = rest;
    Some(*x)
}

fn leaf<T: Thing>(t: &T) -> Hash {
    let mut b = vec![];
    t.write(&mut b);
    value_hash(&b)
}

impl<T: Thing> Aside<T> {
    pub fn root(&self) -> Hash {
        self.tree.root()
    }

    /// Siblings from this entry to the root for a frozen share receipt.
    pub fn path(&self, name: &Hash) -> Option<Vec<Hash>> {
        self.tree.path(&key(name))
    }

    /// Those that are here, by their names.
    pub fn iter(&self) -> impl Iterator<Item = (&Hash, &T)> + Clone {
        self.here.iter()
    }

    /// The one with this name; `None` where there is none in the whole.
    pub fn get(&self, name: &Hash) -> Result<Option<&T>, Unseen> {
        match self.here.get(name) {
            Some(t) => Ok(Some(t)),
            None if self.whole || self.tree.get(&key(name)) == Some(None) => Ok(None),
            None => Err(Unseen),
        }
    }

    /// Keep `t` under `name`, in place of what was there.
    pub fn put(&mut self, name: Hash, t: T) -> Result<(), Unseen> {
        self.tree.put(&key(&name), leaf(&t)).ok_or(Unseen)?;
        self.here.insert(name, t);
        Ok(())
    }

    /// [`Self::put`] all of `things`, or none of them when one is in a part that is not here. The tree's nodes are shared, so the
    /// one that is given up when that happens costs only the paths that were made.
    pub fn put_all(&mut self, things: Vec<(Hash, T)>) -> Result<(), Unseen> {
        self.change_all(things.into_iter().map(|(name, t)| (name, Some(t))).collect())
    }

    /// Stage replacements and removals on shared paths. Touch the map only once every path succeeds.
    pub(crate) fn change_all(&mut self, changes: Vec<(Hash, Option<T>)>) -> Result<(), Unseen> {
        let mut tree = self.tree.clone();
        for (name, value) in &changes {
            match value {
                Some(t) => tree.put(&key(name), leaf(t)),
                None => tree.take(&key(name)),
            }
            .ok_or(Unseen)?;
        }
        self.tree = tree;
        for (name, value) in changes {
            if let Some(t) = value {
                self.here.insert(name, t);
            } else {
                self.here.remove(&name);
            }
        }
        Ok(())
    }

    /// Take out what is under `name`.
    pub fn take(&mut self, name: &Hash) -> Result<Option<T>, Unseen> {
        if self.get(name)?.is_none() {
            return Ok(None);
        }
        self.tree.take(&key(name)).ok_or(Unseen)?;
        Ok(self.here.remove(name))
    }

    /// The part by which somebody who has the root alone follows a change of what is under `names`, and of all that `after` has otherwise.
    pub fn part(&self, names: impl IntoIterator<Item = Hash>, after: &Self) -> Self {
        let other = |a: &Self, b: &Self| a.here.iter().filter(|(n, t)| b.here.get(*n) != Some(*t)).map(|(n, _)| *n).collect::<Vec<_>>();
        let names: BTreeSet<Hash> = names.into_iter().chain(other(self, after)).chain(other(after, self)).collect();
        let keys: Vec<[u8; 50]> = names.iter().map(key).collect();
        let here = names.iter().filter_map(|n| Some((*n, self.here.get(n)?.clone()))).collect();
        Aside { here, tree: self.tree.open(&keys), whole: false }
    }

    pub fn write(&self, out: &mut Vec<u8>) {
        out.extend((self.here.len() as u64).to_le_bytes());
        for (n, t) in &self.here {
            out.extend(n);
            t.write(out);
        }
        let tree = if self.whole { vec![] } else { self.tree.to_bytes() };
        out.extend((tree.len() as u64).to_le_bytes());
        out.extend(tree);
    }

    /// Read [`Self::write`]. What a part has is what its tree says.
    pub fn read(b: &mut &[u8]) -> Option<Self> {
        let n = u64::from_le_bytes(take(b)?);
        let mut all = Aside::default();
        for _ in 0..n {
            let name: Hash = take(b)?;
            if all.here.last_key_value().is_some_and(|(last, _)| *last >= name) {
                return None;
            }
            all.put(name, T::read(b)?).ok()?;
        }
        let n = usize::try_from(u64::from_le_bytes(take(b)?)).ok()?;
        if n != 0 {
            let (tree, rest) = b.split_at_checked(n)?;
            *b = rest;
            (all.tree, all.whole) = (Trie::from_bytes(tree)?, false);
            if !all.here.iter().all(|(n, t)| all.tree.get(&key(n)) == Some(Some(leaf(t)))) {
                return None;
            }
        }
        Some(all)
    }
}
