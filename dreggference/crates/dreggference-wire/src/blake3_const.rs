// SPDX-License-Identifier: AGPL-3.0-or-later
//! The BLAKE3 compression function in `const` Rust, with no allocation and no dependency: the
//! pool's ticket nonces (some at compile time) and the slash courts' single-chunk hash.

pub(crate) const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];
/// The message word each round's mixing steps read, in order.
const MSG_SCHEDULE: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];
pub(crate) const CHUNK_START: u32 = 1 << 0;
pub(crate) const CHUNK_END: u32 = 1 << 1;
pub(crate) const ROOT: u32 = 1 << 3;
pub(crate) const KEYED_HASH: u32 = 1 << 4;

#[inline(always)]
const fn mix(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
    s[d] = (s[d] ^ s[a]).rotate_right(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(12);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
    s[d] = (s[d] ^ s[a]).rotate_right(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_right(7);
}

#[inline(always)]
const fn round(s: &mut [u32; 16], m: &[u32; 16], sched: &[usize; 16]) {
    mix(s, 0, 4, 8, 12, m[sched[0]], m[sched[1]]);
    mix(s, 1, 5, 9, 13, m[sched[2]], m[sched[3]]);
    mix(s, 2, 6, 10, 14, m[sched[4]], m[sched[5]]);
    mix(s, 3, 7, 11, 15, m[sched[6]], m[sched[7]]);
    mix(s, 0, 5, 10, 15, m[sched[8]], m[sched[9]]);
    mix(s, 1, 6, 11, 12, m[sched[10]], m[sched[11]]);
    mix(s, 2, 7, 8, 13, m[sched[12]], m[sched[13]]);
    mix(s, 3, 4, 9, 14, m[sched[14]], m[sched[15]]);
}

/// The chaining value after one block of chunk 0 (`counter = 0`); with [`ROOT`], the digest's words.
/// Its own stack frame on SBF.
#[cfg_attr(target_os = "solana", inline(never))]
pub(crate) const fn compress(cv: &[u32; 8], m: &[u32; 16], block_len: u32, flags: u32) -> [u32; 8] {
    let mut s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3], 0, 0, block_len, flags,
    ];
    round(&mut s, m, &MSG_SCHEDULE[0]);
    round(&mut s, m, &MSG_SCHEDULE[1]);
    round(&mut s, m, &MSG_SCHEDULE[2]);
    round(&mut s, m, &MSG_SCHEDULE[3]);
    round(&mut s, m, &MSG_SCHEDULE[4]);
    round(&mut s, m, &MSG_SCHEDULE[5]);
    round(&mut s, m, &MSG_SCHEDULE[6]);
    [
        s[0] ^ s[8],
        s[1] ^ s[9],
        s[2] ^ s[10],
        s[3] ^ s[11],
        s[4] ^ s[12],
        s[5] ^ s[13],
        s[6] ^ s[14],
        s[7] ^ s[15],
    ]
}

/// The first `4 N` bytes as little-endian words.
#[inline(always)]
pub(crate) const fn words_of<const N: usize>(bytes: &[u8]) -> [u32; N] {
    let mut out = [0u32; N];
    let mut i = 0usize;
    while i < N {
        let off = i << 2;
        out[i] = u32::from_le_bytes([
            bytes[off],
            bytes[off.wrapping_add(1)],
            bytes[off.wrapping_add(2)],
            bytes[off.wrapping_add(3)],
        ]);
        i = i.wrapping_add(1);
    }
    out
}

#[inline(always)]
pub(crate) const fn bytes_of(words: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < 8 {
        let w = words[i].to_le_bytes();
        let off = i << 2;
        out[off] = w[0];
        out[off.wrapping_add(1)] = w[1];
        out[off.wrapping_add(2)] = w[2];
        out[off.wrapping_add(3)] = w[3];
        i = i.wrapping_add(1);
    }
    out
}
