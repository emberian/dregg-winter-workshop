// SPDX-License-Identifier: AGPL-3.0-or-later
//! Append-only note history shared by successive ledger states.

use std::sync::Arc;

const PAGE: usize = 128;

enum Block<T> {
    Page(Vec<T>),
    Pair(Arc<Self>, Arc<Self>),
}

impl<T: PartialEq> PartialEq for Block<T> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Block::Page(a), Block::Page(b)) => a == b,
            (Block::Pair(al, ar), Block::Pair(bl, br)) => {
                (Arc::ptr_eq(al, bl) || al == bl) && (Arc::ptr_eq(ar, br) || ar == br)
            }
            _ => false,
        }
    }
}

impl<T: PartialEq> PartialEq for NoteLog<T> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len
            && self.tail == other.tail
            && self.full.len() == other.full.len()
            && self.full.iter().zip(&other.full).all(|(a, b)| match (a, b) {
                (None, None) => true,
                (Some(a), Some(b)) => Arc::ptr_eq(a, b) || a == b,
                _ => false,
            })
    }
}

impl<T: Eq> Eq for NoteLog<T> {}

/// Slot i holds a complete tree of 2^i pages when bit i of the full page
/// count is set. From oldest to newest, the occupied slots run high to low.
/// Detaching a shared log copies only these handles and the unfinished page.
#[derive(Clone, Default)]
pub struct NoteLog<T> {
    full: Vec<Option<Arc<Block<T>>>>,
    tail: Vec<T>,
    len: usize,
}

impl<T: Copy> NoteLog<T> {
    pub fn append(&mut self, mut entries: &[T]) {
        while !entries.is_empty() {
            let n = entries.len().min(PAGE - self.tail.len());
            self.tail.extend_from_slice(&entries[..n]);
            self.len += n;
            entries = &entries[n..];
            if self.tail.len() == PAGE {
                let mut block = Arc::new(Block::Page(std::mem::take(&mut self.tail)));
                let mut i = 0;
                while let Some(left) = self.full.get_mut(i).and_then(Option::take) {
                    block = Arc::new(Block::Pair(left, block));
                    i += 1;
                }
                if i == self.full.len() {
                    self.full.push(None);
                }
                self.full[i] = Some(block);
            }
        }
    }
}

impl<T: Copy + Default> From<Vec<T>> for NoteLog<T> {
    fn from(entries: Vec<T>) -> Self {
        let mut log = Self::default();
        log.append(&entries);
        log
    }
}

impl<T> NoteLog<T> {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn page(&self, mut index: usize) -> &[T] {
        for (level, slot) in self.full.iter().enumerate().rev() {
            let Some(mut block) = slot.as_deref() else { continue };
            let mut width = 1 << level;
            if index >= width {
                index -= width;
                continue;
            }
            loop {
                match block {
                    Block::Page(page) => return page,
                    Block::Pair(left, right) => {
                        width /= 2;
                        block = if index < width { left } else {
                            index -= width;
                            right
                        };
                    }
                }
            }
        }
        &self.tail
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &T> {
        Entries { log: self, at: 0, rest: &[] }
    }

    pub fn partition_point(&self, before: impl Fn(&T) -> bool) -> usize {
        let (mut lo, mut hi) = (0, self.len);
        while lo < hi {
            let i = lo + (hi - lo) / 2;
            if before(&self.page(i / PAGE)[i % PAGE]) {
                lo = i + 1;
            } else {
                hi = i;
            }
        }
        lo
    }
}

/// A wallet resuming at a known offset can skip directly to its first page.
struct Entries<'a, T> {
    log: &'a NoteLog<T>,
    at: usize,
    rest: &'a [T],
}

impl<'a, T> Iterator for Entries<'a, T> {
    type Item = &'a T;

    fn next(&mut self) -> Option<Self::Item> {
        if self.at == self.log.len {
            return None;
        }
        if self.rest.is_empty() {
            self.rest = &self.log.page(self.at / PAGE)[self.at % PAGE..];
        }
        let (first, rest) = self.rest.split_first()?;
        self.rest = rest;
        self.at += 1;
        Some(first)
    }

    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.at = self.at.saturating_add(n).min(self.log.len);
        self.rest = &[];
        self.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.log.len - self.at;
        (n, Some(n))
    }
}

impl<T> ExactSizeIterator for Entries<'_, T> {}
