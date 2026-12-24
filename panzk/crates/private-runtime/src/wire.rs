// SPDX-License-Identifier: AGPL-3.0-or-later
//! The transcript, word by word, and byte strings in it.

use alloc::vec::Vec;

use crate::{Dg, Refused, Res, sure};

/// The first word of a transcript.
pub const MAGIC: u64 = u64::from_le_bytes(*b"prvbatch");

/// What an account of a message is in the ledger.
pub const ABSENT: u64 = 0;
pub const HELD: u64 = 1;
/// An account under a key of the ledger, with a leg in the transaction.
pub const LEG: u64 = 2;
/// A program of the transcript's table.
pub const PROGRAM: u64 = 3;
/// The System program, or [`crate::EXIT`].
pub const RULE: u64 = 4;

/// The words not yet read.
pub struct Tape<'a>(pub &'a [u64]);

impl<'a> Tape<'a> {
    pub fn take(&mut self, n: usize) -> Res<&'a [u64]> {
        let (a, b) = self.0.split_at_checked(n).ok_or(Refused::Shape)?;
        self.0 = b;
        Ok(a)
    }

    pub fn word(&mut self) -> Res<u64> {
        let (a, b) = self.0.split_first().ok_or(Refused::Shape)?;
        self.0 = b;
        Ok(*a)
    }

    pub fn words<const N: usize>(&mut self) -> Res<&'a [u64; N]> {
        let (a, b) = self.0.split_first_chunk::<N>().ok_or(Refused::Shape)?;
        self.0 = b;
        Ok(a)
    }

    /// A number of things of which the transcript has at least a word each.
    pub fn count(&mut self) -> Res<usize> {
        let n = self.word()?;
        sure(n <= self.0.len() as u64, Refused::Shape)?;
        Ok(n as usize)
    }

    pub fn blocks(&mut self, n: usize) -> Res<&'a [Dg]> {
        sure(n <= self.0.len(), Refused::Shape)?;
        Ok(self.take(4 * n)?.as_chunks::<4>().0)
    }
}

/// Bytes from byte `at` of some words.
#[derive(Clone, Copy, Debug)]
pub struct Bytes<'a> {
    pub words: &'a [u64],
    pub at: usize,
    pub len: usize,
}

impl<'a> Bytes<'a> {
    pub const EMPTY: Self = Bytes { words: &[], at: 0, len: 0 };

    pub fn part(&self, at: usize, len: usize) -> Res<Self> {
        sure(at.checked_add(len).is_some_and(|e| e <= self.len), Refused::Record)?;
        Ok(Bytes { words: self.words, at: self.at + at, len })
    }

    /// The eight bytes from `at` on; those past the end are zero.
    pub fn word(&self, at: usize) -> u64 {
        if at >= self.len {
            return 0;
        }
        let (i, s) = ((self.at + at) / 8, 8 * ((self.at + at) % 8));
        let mut w = self.words[i] >> s;
        if s != 0 && i + 1 < self.words.len() {
            w |= self.words[i + 1] << (64 - s);
        }
        let left = self.len - at;
        if left < 8 { w & ((1 << (8 * left)) - 1) } else { w }
    }

    pub fn byte(&self, at: usize) -> u8 {
        let at = self.at + at;
        (self.words[at / 8] >> (8 * (at % 8))) as u8
    }

    pub fn key(&self, at: usize) -> Dg {
        core::array::from_fn(|i| self.word(at + 8 * i))
    }

    /// The words, when they begin with one.
    pub fn aligned(&self) -> Option<&'a [u64]> {
        (self.at % 8 == 0).then(|| &self.words[self.at / 8..(self.at + self.len).div_ceil(8)])
    }

    pub fn to_words(&self) -> Vec<u64> {
        (0..self.len).step_by(8).map(|i| self.word(i)).collect()
    }
}
