// SPDX-License-Identifier: AGPL-3.0-or-later
//! SHA-256 of many messages of one length, several at a time: what the leaves and nodes of the trees are.
//!
//! A processor's SHA instruction starts before the one before it ends, but one message's are a chain, each waiting for the last: four
//! messages side by side fill the wait. Where the processor has vectors of 512 bits too, [`crate::sha`] takes thirty-two.

use sha2::{Digest, Sha256};

#[cfg(target_arch = "x86_64")]
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
#[cfg(target_arch = "x86_64")]
const START: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/// The rounds' words, each with its constant, of the block that ends a message of `len` bytes, where that is a multiple of 64.
#[cfg(target_arch = "x86_64")]
fn ending(len: usize) -> [u32; 64] {
    let bits = 8 * len as u64;
    let mut w = [0u32; 64];
    (w[0], w[14], w[15]) = (1 << 31, (bits >> 32) as u32, bits as u32);
    for i in 16..64 {
        let (a, b) = (w[i - 15], w[i - 2]);
        let s0 = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
        let s1 = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    std::array::from_fn(|i| w[i].wrapping_add(K[i]))
}

/// By the SHA instructions, `N` messages at a time. A message is given by its halves of blocks, 32 bytes each.
#[cfg(target_arch = "x86_64")]
mod side {
    use super::{K, START, ending};
    use std::arch::x86_64::*;

    #[target_feature(enable = "sha,sse4.1,ssse3")]
    unsafe fn start<const N: usize>() -> [[__m128i; 2]; N] {
        let s = START.map(|x| x as i32);
        [[_mm_set_epi32(s[0], s[1], s[4], s[5]), _mm_set_epi32(s[2], s[3], s[6], s[7])]; N]
    }
    #[inline]
    #[target_feature(enable = "sha,sse4.1,ssse3")]
    unsafe fn four<const N: usize>(s: &mut [[__m128i; 2]; N], k: [__m128i; N]) {
        for n in 0..N {
            s[n][1] = _mm_sha256rnds2_epu32(s[n][1], s[n][0], k[n]);
        }
        for n in 0..N {
            s[n][0] = _mm_sha256rnds2_epu32(s[n][0], s[n][1], _mm_shuffle_epi32(k[n], 0x0E));
        }
    }
    #[inline]
    #[target_feature(enable = "sha,sse4.1,ssse3")]
    unsafe fn block<const N: usize>(s: &mut [[__m128i; 2]; N], at: [[*const u8; 2]; N]) {
        unsafe {
            let swap = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
            let before = *s;
            let mut m = [[_mm_setzero_si128(); N]; 4];
            for i in 0..16 {
                let k = _mm_loadu_si128(K.as_ptr().add(4 * i).cast());
                if i < 4 {
                    for n in 0..N {
                        m[i][n] = _mm_shuffle_epi8(_mm_loadu_si128(at[n][i / 2].add(16 * (i % 2)).cast()), swap);
                    }
                } else {
                    for n in 0..N {
                        let (a, b, c, d) = (m[i % 4][n], m[(i + 1) % 4][n], m[(i + 2) % 4][n], m[(i + 3) % 4][n]);
                        m[i % 4][n] = _mm_sha256msg2_epu32(_mm_add_epi32(_mm_sha256msg1_epu32(a, b), _mm_alignr_epi8(d, c, 4)), d);
                    }
                }
                let mut wk = m[i % 4];
                for n in 0..N {
                    wk[n] = _mm_add_epi32(wk[n], k);
                }
                four(s, wk);
            }
            for n in 0..N {
                s[n] = [_mm_add_epi32(s[n][0], before[n][0]), _mm_add_epi32(s[n][1], before[n][1])];
            }
        }
    }
    /// `out[n]`, the digest of the message of `len` bytes whose halves of blocks are at `half(n, 0)`, `half(n, 1)`, …. As many of `out` as
    /// make groups of `N`.
    #[target_feature(enable = "sha,sse4.1,ssse3")]
    pub unsafe fn digests<const N: usize>(half: impl Fn(usize, usize) -> *const u8, len: usize, out: &mut [[u8; 32]]) {
        let (blocks, rest) = (len / 64, len % 64);
        let end = ending(len);
        // What follows the whole blocks where that is not `end`: the rest, a bit, zeros and the length.
        let mut last = [[0u8; 128]; N];
        let lasts = if rest < 56 { 1 } else { 2 };
        for last in &mut last {
            last[rest] = 0x80;
            last[64 * lasts - 8..64 * lasts].copy_from_slice(&(8 * len as u64).to_be_bytes());
        }
        unsafe {
            let swap = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
            for (g, out) in out.chunks_exact_mut(N).enumerate() {
                let mut s = start::<N>();
                for b in 0..blocks {
                    block(&mut s, std::array::from_fn(|n| [half(g * N + n, 2 * b), half(g * N + n, 2 * b + 1)]));
                }
                let mut before = s;
                if rest == 0 {
                    for i in 0..16 {
                        four(&mut s, [_mm_loadu_si128(end.as_ptr().add(4 * i).cast()); N]);
                    }
                } else {
                    for n in 0..N {
                        let first = rest.min(32);
                        half(g * N + n, 2 * blocks).copy_to_nonoverlapping(last[n].as_mut_ptr(), first);
                        if rest > 32 {
                            half(g * N + n, 2 * blocks + 1).copy_to_nonoverlapping(last[n].as_mut_ptr().add(32), rest - 32);
                        }
                    }
                    for b in 0..lasts {
                        block(&mut s, std::array::from_fn(|n| [last[n].as_ptr().add(64 * b), last[n].as_ptr().add(64 * b + 32)]));
                    }
                    // `block` has added what a block starts from.
                    before = [[_mm_setzero_si128(); 2]; N];
                }
                for n in 0..N {
                    let (x, y) = (_mm_add_epi32(s[n][0], before[n][0]), _mm_add_epi32(s[n][1], before[n][1]));
                    // `f e b a` and `h g d c`, from the lowest word up.
                    let (x, y) = (_mm_shuffle_epi32(x, 0x1B), _mm_shuffle_epi32(y, 0x1B));
                    let p = out[n].as_mut_ptr();
                    _mm_storeu_si128(p.cast(), _mm_shuffle_epi8(_mm_unpacklo_epi64(x, y), swap));
                    _mm_storeu_si128(p.add(16).cast(), _mm_shuffle_epi8(_mm_unpackhi_epi64(x, y), swap));
                }
            }
        }
    }
}

/// `out[n]`, the digest of the `n`-th `len` bytes of `messages`.
pub fn digests(messages: &[u8], len: usize, out: &mut [[u8; 32]]) {
    assert!(messages.len() == len * out.len());
    scattered(|n, h| messages[n * len + 32 * h..].as_ptr(), len, out);
}

/// `out[n]`, the digest of the message of `len` bytes that lies in pieces of 32, the last maybe shorter: piece `h` at `piece(n, h)`.
pub fn scattered(piece: impl Fn(usize, usize) -> *const u8, len: usize, out: &mut [[u8; 32]]) {
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    if is_x86_feature_detected!("sha") && is_x86_feature_detected!("sse4.1") && is_x86_feature_detected!("ssse3") {
        if crate::field::has_512() {
            done = out.len() & !(crate::sha::MANY - 1);
            unsafe { crate::sha::digests(&piece, len, &mut out[..done]) };
        }
        unsafe { side::digests::<4>(|n, h| piece(done + n, h), len, &mut out[done..]) };
        done += (out.len() - done) & !3;
    }
    for (n, out) in out.iter_mut().enumerate().skip(done) {
        let mut h = Sha256::new();
        for i in 0..len.div_ceil(32) {
            h.update(unsafe { std::slice::from_raw_parts(piece(n, i), (len - 32 * i).min(32)) });
        }
        *out = h.finalize().into();
    }
}

/// `out[n]`, the digest of `x[n]` and then `y[n]`.
pub fn pairs(x: &[[u8; 32]], y: &[[u8; 32]], out: &mut [[u8; 32]]) {
    assert!(x.len() == out.len() && y.len() == out.len());
    scattered(|n, h| if h == 0 { x[n].as_ptr() } else { y[n].as_ptr() }, 64, out);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn as_one_at_a_time() {
        for len in [4usize, 32, 48, 55, 56, 63, 64, 100, 128, 208, 256, 384] {
            for n in (0..10).chain([31, 32, 37, 71]) {
                let bytes: Vec<u8> = (0..n * len).map(|i| (i * i >> 3) as u8 ^ i as u8).collect();
                let mut out = vec![[0u8; 32]; n];
                digests(&bytes, len, &mut out);
                for (m, o) in bytes.chunks_exact(len).zip(&out) {
                    assert_eq!(*o, <[u8; 32]>::from(Sha256::digest(m)), "{len}");
                }
                let mut up = vec![[0u8; 32]; n / 2];
                pairs(&out[..n / 2], &out[n - n / 2..], &mut up);
                for (i, u) in up.iter().enumerate() {
                    assert_eq!(*u, <[u8; 32]>::from(Sha256::digest([out[i], out[n - n / 2 + i]].concat())));
                }
            }
        }
    }
}
