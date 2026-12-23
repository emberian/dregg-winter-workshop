// SPDX-License-Identifier: AGPL-3.0-or-later
//! The slab verifier's public-I/O block and statements root (`PQVERF02`), shared by every circuit
//! statement of this crate.

use crate::anon_pool::keccak256_hash;

/// The public-I/O block of the public words `0 .. W`:
/// `count_le16 || (word_index_le16 || value_le64) * W`, `B = 2 + 10 W` bytes.
pub fn encode_public_io_words<const W: usize, const B: usize>(words: &[u64; W]) -> [u8; B] {
    const { assert!(B == 2 + 10 * W && W <= u16::MAX as usize) };
    let mut out = [0u8; B];
    out[..2].copy_from_slice(&(W as u16).to_le_bytes());
    for (i, w) in words.iter().enumerate() {
        let at = 2 + 10 * i;
        out[at..at + 2].copy_from_slice(&(i as u16).to_le_bytes());
        out[at + 2..at + 10].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// The statements root of a batch of one: `keccak256(1_le16 || keccak256(public_io))`.
pub fn single_statement_root(public_io: &[u8]) -> [u8; 32] {
    let mut buf = [0u8; 2 + 32];
    buf[..2].copy_from_slice(&1u16.to_le_bytes());
    buf[2..].copy_from_slice(&keccak256_hash(public_io));
    keccak256_hash(&buf)
}

/// The statements root of an ordered batch of two:
/// `keccak256(2_le16 || keccak256(first) || keccak256(second))`.
pub fn pair_statements_root(first: &[u8], second: &[u8]) -> [u8; 32] {
    let mut buf = [0u8; 2 + 64];
    buf[..2].copy_from_slice(&2u16.to_le_bytes());
    buf[2..34].copy_from_slice(&keccak256_hash(first));
    buf[34..].copy_from_slice(&keccak256_hash(second));
    keccak256_hash(&buf)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha3::{Digest, Keccak256};

    #[test]
    fn blocks_and_roots_are_the_documented_bytes() {
        let block: [u8; 32] = encode_public_io_words(&[0x0102_0304_0506_0708, 0, u64::MAX]);
        let want: [&[u8]; 4] = [
            &[3, 0],
            &[0, 0, 8, 7, 6, 5, 4, 3, 2, 1],
            &[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            &[2, 0, 255, 255, 255, 255, 255, 255, 255, 255],
        ];
        assert_eq!(block[..], want.concat()[..]);

        let other: [u8; 12] = encode_public_io_words(&[7]);
        let h = |parts: &[&[u8]]| -> [u8; 32] { Keccak256::digest(parts.concat()).into() };
        assert_eq!(single_statement_root(&block), h(&[&[1, 0], &h(&[&block])]));
        assert_eq!(pair_statements_root(&block, &other), h(&[&[2, 0], &h(&[&block]), &h(&[&other])]));
    }
}
