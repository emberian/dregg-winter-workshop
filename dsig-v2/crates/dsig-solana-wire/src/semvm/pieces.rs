// SPDX-License-Identifier: AGPL-3.0-or-later
//! A proof on its way to an account, in pieces that may arrive in any order.
//!
//! A proof is longer than a transaction. Its pieces are of [`PIECE`] bytes, but for the last, and the account has a mark for each. A piece is written
//! once: one that is marked stays as it is, and to write it again does nothing. So whoever sends them may send all at once and any of them twice, and
//! whoever reads the proof up to the first piece that is missing ([`written`]) reads bytes that nobody changes afterwards.
//!
//! That is sound only while all pieces are of one proof, which the account's opener sees to by naming it ([`id`]): a piece says of which proof it is, and
//! one of another is refused.

use core::ops::Range;

/// Bytes of a piece: with its signature, addresses and offsets it fits in a transaction of 4,096.
pub const PIECE: usize = 3_600;

/// The pieces of a proof of `len` bytes.
pub const fn count(len: usize) -> usize {
    len.div_ceil(PIECE)
}

/// Where piece `i` of `len` bytes is.
pub fn range(i: usize, len: usize) -> Option<Range<usize>> {
    let from = i.checked_mul(PIECE).filter(|f| *f < len)?;
    Some(from..len.min(from + PIECE))
}

pub fn marked(marks: &[u64], i: usize) -> bool {
    marks.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 == 1)
}

/// Write piece `i` of the proof whose bytes are `to`, unless it is there. `None` when it is no piece of it.
pub fn put(marks: &mut [u64], to: &mut [u8], i: usize, piece: &[u8]) -> Option<()> {
    let at = range(i, to.len()).filter(|r| r.len() == piece.len())?;
    let word = marks.get_mut(i / 64)?;
    if *word >> (i % 64) & 1 == 0 {
        to[at].copy_from_slice(piece);
        *word |= 1 << (i % 64);
    }
    Some(())
}

/// How many of the `len` bytes are there, in order from the first.
pub fn written(marks: &[u64], len: usize) -> usize {
    let mut first = 0;
    for w in marks {
        let ones = w.trailing_ones() as usize;
        first += ones;
        if ones < 64 {
            break;
        }
    }
    len.min(first * PIECE)
}

/// What an account's opener calls the proof `bytes`.
#[cfg(feature = "std")]
pub fn id(bytes: &[u8]) -> [u8; 8] {
    use crate::keccak::{HostKeccak256, Keccak256Oracle as _};
    HostKeccak256.keccak256(bytes)[..8].try_into().expect("8 bytes")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pieces_arrive_in_any_order_and_more_than_once() {
        let proof: alloc::vec::Vec<u8> = (0..70 * PIECE + 9).map(|i| (i * i >> 7) as u8).collect();
        let (n, len) = (count(proof.len()), proof.len());
        assert_eq!(n, 71);
        let (mut marks, mut to) = ([0u64; 2], alloc::vec![0; len]);
        // From the last to the second, each twice: nothing is there from the first on.
        for i in (1..n).rev().flat_map(|i| [i, i]) {
            put(&mut marks, &mut to, i, &proof[range(i, len).unwrap()]).unwrap();
            assert_eq!(written(&marks, len), 0);
        }
        // One that is there is not written again.
        put(&mut marks, &mut to, 5, &[0xFF; PIECE]).unwrap();
        put(&mut marks, &mut to, 0, &proof[..PIECE]).unwrap();
        assert_eq!((written(&marks, len), &to), (len, &proof));
        marks[1] &= !(1 << 2);
        assert_eq!(written(&marks, len), 66 * PIECE);
    }

    #[test]
    fn what_is_no_piece_is_not_written() {
        let (mut marks, mut to) = ([0u64; 1], alloc::vec![0; 65 * PIECE]);
        for (i, n) in [(0, PIECE - 1), (0, PIECE + 1), (0, 0), (65, PIECE), (65, 0), (usize::MAX, PIECE)] {
            assert!(put(&mut marks, &mut to, i, &alloc::vec![1; n]).is_none(), "{i} {n}");
        }
        // One there is no mark for.
        assert!(put(&mut marks, &mut to, 64, &[1; PIECE]).is_none());
        assert_eq!((marks[0], to.iter().max()), (0, Some(&0)));
    }
}
