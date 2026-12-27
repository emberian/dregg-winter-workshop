// SPDX-License-Identifier: AGPL-3.0-or-later
//! The prover's set of scoped actions. It retains spent tags across days.
//! An insertion returns a new set to install only after the leg is accepted.
//! Store just leaves and forks. The proof expands edges into all 256 levels.

use std::sync::{Arc, OnceLock};

use super::{Binding, Candidate, Doors, Frame, Pins, Root, StepError, ZERO, h};
use crate::solana_squared::credentials::{Admission, Presentation, ScopedActionBook, Standing, Venue, claim};

fn empty() -> &'static [Root; 257] {
    static ROOTS: OnceLock<[Root; 257]> = OnceLock::new();
    ROOTS.get_or_init(|| {
        let mut a = [ZERO; 257];
        for i in 0..256 {
            a[i + 1] = h(a[i], a[i]);
        }
        a
    })
}

fn bit(key: Root, level: usize) -> usize {
    (key[level / 64] >> (level % 64) & 1) as usize
}

fn split(a: Root, b: Root) -> Option<usize> {
    (0..4).rev().find(|&i| a[i] != b[i]).map(|i| 64 * i + 63 - (a[i] ^ b[i]).leading_zeros() as usize)
}

#[derive(Clone)]
struct Node {
    key: Root, // one of the keys in this subtree
    height: usize,
    digest: Root,
    fork: Option<Arc<[Node; 2]>>,
}

impl Node {
    fn leaf(key: Root) -> Self {
        Self { key, height: 0, digest: key, fork: None }
    }

    fn at(&self, height: usize) -> Root {
        (self.height..height).fold(self.digest, |root, level| {
            let other = empty()[level];
            if bit(self.key, level) == 0 { h(root, other) } else { h(other, root) }
        })
    }

    fn add(&self, key: Root, path: &mut [Root; 256]) -> Result<Self, StepError> {
        let top = split(self.key, key).ok_or(StepError::Refused)?;
        let (level, other, child) = if top >= self.height {
            (top, self, Self::leaf(key))
        } else {
            let level = self.height - 1;
            let children = self.fork.as_ref().ok_or(StepError::Refused)?;
            let side = bit(key, level);
            (level, &children[side ^ 1], children[side].add(key, path)?)
        };
        path[level] = other.at(level);
        let new = child.at(level);
        let (digest, pair) =
            if bit(key, level) == 0 { (h(new, path[level]), [child, other.clone()]) } else { (h(path[level], new), [other.clone(), child]) };
        Ok(Self { key: self.key, height: level + 1, digest, fork: Some(Arc::new(pair)) })
    }

    fn path_of(&self, key: Root, path: &mut [Root; 256]) -> bool {
        match split(self.key, key) {
            None => true,
            Some(top) if top >= self.height => {
                path[top] = self.at(top);
                false
            }
            Some(_) => {
                let level = self.height - 1;
                let Some(children) = self.fork.as_ref() else {
                    return false;
                };
                let side = bit(key, level);
                path[level] = children[side ^ 1].at(level);
                children[side].path_of(key, path)
            }
        }
    }
}

#[derive(Clone, Default)]
pub struct TagSet(Option<Node>);

impl TagSet {
    pub fn root(&self) -> Root {
        self.0.as_ref().map_or_else(|| empty()[256], |n| n.at(256))
    }

    pub fn insert(&self, scope: Root, tag: Root) -> Result<(Self, Box<[Root; 256]>), StepError> {
        let key = h(scope, tag);
        if scope == ZERO || tag == ZERO || key == ZERO {
            return Err(StepError::Refused);
        }
        self.insert_key(key)
    }

    /// Insert a raw 256-bit key (used for revocation sets keyed by `scope_tag`).
    pub fn insert_key(&self, key: Root) -> Result<(Self, Box<[Root; 256]>), StepError> {
        if key == ZERO {
            return Err(StepError::Refused);
        }
        let mut path = Box::new(std::array::from_fn(|i| empty()[i]));
        let next = match &self.0 {
            Some(node) => node.add(key, &mut path)?,
            None => Node::leaf(key),
        };
        Ok((Self(Some(next)), path))
    }

    /// Return `(present, siblings)` for `key` in this 256-level sparse Merkle tree.
    /// When `present == false`, climbing from `ZERO` with `siblings` reproduces `self.root()`.
    pub fn path_of(&self, key: Root) -> (bool, Box<[Root; 256]>) {
        let mut path = Box::new(std::array::from_fn(|i| empty()[i]));
        let present = self.0.as_ref().is_some_and(|node| node.path_of(key, &mut path));
        (present, path)
    }
}

fn words(bytes: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()))
}

/// An actual presentation for a particular vote, claim or other scoped action.
pub struct Scoped<'a> {
    pub venue: &'a Venue,
    pub standing: &'a Standing<'a>,
    pub kind: &'a [u8],
    pub window: u64,
    pub subject: &'a [u8; 32],
    pub admission: &'a Admission,
}

impl Scoped<'_> {
    /// The native check protects the prover from preparing a bad request.
    /// The state book still demands the pinned gate verifier's proof.
    pub fn prepare(&self, pins: Pins, binding: Binding, before: Frame, doors: Doors, tags: &TagSet) -> Result<(Candidate, Doors, TagSet), StepError> {
        let Presentation::UniformBlind(p) = &self.admission.presentation else {
            return Err(StepError::Refused);
        };
        if self.standing.slot != binding.slot || tags.root() != doors.tags {
            return Err(StepError::Refused);
        }
        let (tags, path) = tags.insert(words(&p.statement.scope), words(&p.statement.scope_tag))?;
        // The persistent tag tree above performs the historical duplicate check.
        claim(self.venue, self.standing, &mut ScopedActionBook::default(), self.kind, self.window, self.subject, self.admission)
            .map_err(|_| StepError::Refused)?;
        let (c, after) = Candidate::door(pins, binding, before, doors, &p.statement, words(self.subject), Some(&path))?;
        if after.tags != tags.root() {
            return Err(StepError::Refused);
        }
        Ok((c, after, tags))
    }
}
