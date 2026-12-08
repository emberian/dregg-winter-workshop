//! Binary-field leaf hashers and re-exports over [`dsig_field::merkle`].

pub use dsig_field::merkle::{MerkleTree, hash_leaves, root_from_opening};

use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_LEAF, Digest, State, keccak_p12_batch};
use dsig_field::merkle::hash_field_leaf;
use dsig_field::par;

use crate::ext::BinExt;
use crate::gf64::GF2_64;

#[inline]
pub fn hash_leaf_gf64(values: &[GF2_64]) -> Digest {
    hash_field_leaf(values)
}

#[inline]
pub fn hash_leaf_ext(values: &[BinExt]) -> Digest {
    hash_field_leaf(values)
}

#[inline(always)]
fn squeeze_digest50(s: &State, out: &mut Digest) {
    for i in 0..6 {
        out[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes());
    }
    let tail = s[6].to_le_bytes();
    out[48] = tail[0];
    out[49] = tail[1];
}

/// Hash `values.len() / width` contiguous `GF2_64` fibers into 50-byte leaf digests using 8-way
/// SIMD `keccak_p12_batch` (bit-exact to [`hash_leaf_gf64`]).
pub fn hash_leaves_gf64_batch(values: &[GF2_64], width: usize) -> Vec<Digest> {
    const RATE_LANES: usize = 17;
    const BATCH: usize = 8;
    assert!(width > 0 && values.len().is_multiple_of(width));
    let count = values.len() / width;
    let mut out = vec![[0u8; DIGEST_BYTES]; count];
    par::for_each_chunk_mut(&mut out, 256, |off, chunk| {
        let mut states = [[0u64; 25]; BATCH];
        let mut i = 0usize;
        while i < chunk.len() {
            let take = BATCH.min(chunk.len() - i);
            let base = off + i;
            for st in &mut states[..take] {
                *st = [0u64; 25];
            }
            let mut pos = 0usize;
            for u in 0..width {
                for k in 0..take {
                    states[k][pos] ^= values[(base + k) * width + u].0;
                }
                pos += 1;
                if pos == RATE_LANES {
                    keccak_p12_batch(&mut states[..take]);
                    pos = 0;
                }
            }
            for st in &mut states[..take] {
                st[pos] ^= DOMAIN_LEAF as u64;
                st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
            }
            keccak_p12_batch(&mut states[..take]);
            for k in 0..take {
                squeeze_digest50(&states[k], &mut chunk[i + k]);
            }
            i += take;
        }
    });
    out
}

/// Hash `values.len() / width` contiguous `BinExt` fibers into 50-byte leaf digests using 8-way
/// SIMD `keccak_p12_batch` (bit-exact to [`hash_leaf_ext`]).
pub fn hash_leaves_ext_batch(values: &[BinExt], width: usize) -> Vec<Digest> {
    const RATE_LANES: usize = 17;
    const BATCH: usize = 8;
    assert!(width > 0 && values.len().is_multiple_of(width));
    let count = values.len() / width;
    let mut out = vec![[0u8; DIGEST_BYTES]; count];
    par::for_each_chunk_mut(&mut out, 256, |off, chunk| {
        let mut states = [[0u64; 25]; BATCH];
        let mut i = 0usize;
        while i < chunk.len() {
            let take = BATCH.min(chunk.len() - i);
            let base = off + i;
            for st in &mut states[..take] {
                *st = [0u64; 25];
            }
            let mut pos = 0usize;
            for u in 0..width {
                for limb in 0..5 {
                    for k in 0..take {
                        states[k][pos] ^= values[(base + k) * width + u].0[limb].0;
                    }
                    pos += 1;
                    if pos == RATE_LANES {
                        keccak_p12_batch(&mut states[..take]);
                        pos = 0;
                    }
                }
            }
            for st in &mut states[..take] {
                st[pos] ^= DOMAIN_LEAF as u64;
                st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
            }
            keccak_p12_batch(&mut states[..take]);
            for k in 0..take {
                squeeze_digest50(&states[k], &mut chunk[i + k]);
            }
            i += take;
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn batched_leaf_hashers_match_scalar() {
        let mut rng = SplitMix64::new(0x1EAF_BEEF);
        for width in [1usize, 2, 4, 8, 17, 18] {
            for count in [1usize, 3, 8, 13, 16] {
                let gfs: Vec<GF2_64> = (0..count * width).map(|_| GF2_64(rng.next_u64())).collect();
                let want_gf: Vec<Digest> = (0..count)
                    .map(|j| hash_leaf_gf64(&gfs[j * width..(j + 1) * width]))
                    .collect();
                assert_eq!(hash_leaves_gf64_batch(&gfs, width), want_gf, "gf64 w={width} n={count}");

                let exts: Vec<BinExt> = (0..count * width)
                    .map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))))
                    .collect();
                let want_ext: Vec<Digest> = (0..count)
                    .map(|j| hash_leaf_ext(&exts[j * width..(j + 1) * width]))
                    .collect();
                assert_eq!(hash_leaves_ext_batch(&exts, width), want_ext, "ext w={width} n={count}");
            }
        }
    }
}
