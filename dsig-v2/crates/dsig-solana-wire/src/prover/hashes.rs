// SPDX-License-Identifier: AGPL-3.0-or-later
//! Many Keccak-256 hashes at once, as many to a permutation as the processor has lanes for (`dsig_field::keccak::keccak_f_batch`).
//!
//! What is hashed is written once, by the functions that the verifier has as well (`crate::pcs`). They run twice here: first to lay down their blocks, and when those are
//! permuted, to be given their digests.

extern crate std;

use core::cell::{Cell, RefCell};
use std::vec::Vec;

use dsig_field::keccak::keccak_f_batch;

use crate::keccak::{Digest, HostKeccak256, Keccak256Oracle};

/// Bytes of a block.
const RATE: usize = 136;

#[derive(Default)]
pub struct Many {
    blocks: RefCell<Vec<[u64; 25]>>,
    /// The digest that is next, once the blocks are permuted.
    next: Cell<Option<usize>>,
}

impl Many {
    /// `out(i, hash(i))` for each `i < n`. What `hash` hashes is to be a function of `i` alone, not of a digest it is given.
    pub fn each<T>(&self, n: usize, hash: impl Fn(usize, &Self) -> T, mut out: impl FnMut(usize, T)) {
        self.blocks.borrow_mut().clear();
        self.next.set(None);
        for i in 0..n {
            hash(i, self);
        }
        keccak_f_batch(&mut self.blocks.borrow_mut());
        self.next.set(Some(0));
        for i in 0..n {
            out(i, hash(i, self));
        }
    }
}

impl Keccak256Oracle for Many {
    fn keccak256(&self, data: &[u8]) -> Digest {
        self.keccak256_slices(&[data])
    }

    fn keccak256_slices(&self, slices: &[&[u8]]) -> Digest {
        let len: usize = slices.iter().map(|s| s.len()).sum();
        let mut digest = [0; 32];
        match self.next.get() {
            // More than a block goes by itself.
            Some(_) if len >= RATE => return HostKeccak256.keccak256_slices(slices),
            None if len >= RATE => {}
            Some(at) => {
                self.next.set(Some(at + 1));
                let blocks = self.blocks.borrow();
                digest.chunks_exact_mut(8).zip(&blocks[at]).for_each(|(out, word)| out.copy_from_slice(&word.to_le_bytes()));
            }
            None => {
                let (mut block, mut at) = ([0u8; RATE], 0);
                for s in slices {
                    block[at..at + s.len()].copy_from_slice(s);
                    at += s.len();
                }
                block[at] ^= 0x01;
                block[RATE - 1] ^= 0x80;
                let mut state = [0; 25];
                state.iter_mut().zip(block.chunks_exact(8)).for_each(|(word, b)| *word = u64::from_le_bytes(b.try_into().expect("eight bytes")));
                self.blocks.borrow_mut().push(state);
            }
        }
        digest
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn many_hashes_are_each_hash() {
        let data: Vec<u8> = (0..600u32).map(|i| (i * i >> 3) as u8).collect();
        let many = Many::default();
        let lens = [0, 1, 70, 134, 135, 136, 137, 300, 81];
        for n in [0, 1, 7, lens.len()] {
            let mut seen = 0;
            let hash = |i: usize, h: &Many| (h.keccak256(&data[i..i + lens[i]]), h.keccak384(&data[2 * i..2 * i + lens[i]]));
            many.each(n, hash, |i, (short, wide)| {
                assert_eq!(short, HostKeccak256.keccak256(&data[i..i + lens[i]]), "{} bytes", lens[i]);
                assert_eq!(wide, HostKeccak256.keccak384(&data[2 * i..2 * i + lens[i]]), "{} bytes", lens[i]);
                seen += 1;
            });
            assert_eq!(seen, n);
        }
    }
}
