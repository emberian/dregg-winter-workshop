// SPDX-License-Identifier: AGPL-3.0-or-later
//! EXECWIT1 trailer. Equivalent to fd_hash(0, data, len) in fd_hash.c.
//! This checks transport integrity only. The signed message and the ledger
//! control which transitions may be used.

pub(super) fn checksum(data: &[u8]) -> u64 {
    use std::num::Wrapping as W;
    const A: W<u64> = W(11400714785074694791);
    const B: W<u64> = W(14029467366897019727);
    const C: W<u64> = W(1609587929392839161);
    const D: W<u64> = W(9650029242287828579);
    const E: W<u64> = W(2870177450012600261);
    let round = |x: W<u64>, word: W<u64>| W((x + word * B).0.rotate_left(31)) * A;
    let mut blocks = data.chunks_exact(32);
    let mut hash = E;
    if blocks.len() != 0 {
        let mut lanes = [A + B, B, W(0), -A];
        for block in &mut blocks {
            for (acc, word) in lanes.iter_mut().zip(block.as_chunks::<8>().0) {
                *acc = round(*acc, W(u64::from_le_bytes(*word)));
            }
        }
        hash = W(0);
        for (x, n) in lanes.into_iter().zip([1, 7, 12, 18]) {
            hash += W(x.0.rotate_left(n));
        }
        for x in lanes {
            hash = (hash ^ round(W(0), x)) * A + D;
        }
    }
    hash += W(data.len() as u64);
    let (words, mut tail) = blocks.remainder().as_chunks::<8>();
    for x in words {
        hash ^= round(W(0), W(u64::from_le_bytes(*x)));
        hash = W(hash.0.rotate_left(27)) * A + D;
    }
    if let Some((x, rest)) = tail.split_first_chunk::<4>() {
        hash ^= W(u64::from(u32::from_le_bytes(*x))) * A;
        hash = W(hash.0.rotate_left(23)) * B + C;
        tail = rest;
    }
    for &x in tail {
        hash ^= W(u64::from(x)) * E;
        hash = W(hash.0.rotate_left(11)) * A;
    }
    hash = (hash ^ (hash >> 33usize)) * B;
    hash = (hash ^ (hash >> 29usize)) * C;
    hash.0 ^ (hash.0 >> 32)
}

#[test]
fn seed_zero_vectors() {
    assert_eq!(checksum(b""), 0xef46db3751d8e999);
    assert_eq!(checksum(b"abc"), 0x44bc2cf5ad770999);
}
