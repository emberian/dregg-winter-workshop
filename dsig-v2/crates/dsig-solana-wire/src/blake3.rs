// SPDX-License-Identifier: AGPL-3.0-or-later
//! BLAKE3 of at most one chunk, 1,024 bytes, computed in the program. Solana has a syscall for it, `sol_blake3`, whose feature is active on no public cluster (December 2026), and there a program
//! that calls it cannot be deployed.

const IV: [u32; 8] = [0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A, 0x510E_527F, 0x9B05_688C, 0x1F83_D9AB, 0x5BE0_CD19];
const CHUNK_START: u32 = 1;
const CHUNK_END: u32 = 1 << 1;
const ROOT: u32 = 1 << 3;
/// The bytes of a chunk.
pub const CHUNK: usize = 1024;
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

#[inline(always)]
fn mix(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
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
fn round(s: &mut [u32; 16], m: &[u32; 16], sched: &[usize; 16]) {
    mix(s, 0, 4, 8, 12, m[sched[0]], m[sched[1]]);
    mix(s, 1, 5, 9, 13, m[sched[2]], m[sched[3]]);
    mix(s, 2, 6, 10, 14, m[sched[4]], m[sched[5]]);
    mix(s, 3, 7, 11, 15, m[sched[6]], m[sched[7]]);
    mix(s, 0, 5, 10, 15, m[sched[8]], m[sched[9]]);
    mix(s, 1, 6, 11, 12, m[sched[10]], m[sched[11]]);
    mix(s, 2, 7, 8, 13, m[sched[12]], m[sched[13]]);
    mix(s, 3, 4, 9, 14, m[sched[14]], m[sched[15]]);
}

/// The chaining value `cv` after a block of the first chunk, of which `len` bytes are message; with [`ROOT`], the digest. Its own stack frame on Solana.
#[cfg_attr(target_os = "solana", inline(never))]
fn compress(cv: &mut [u32; 8], block: &[u8; 64], len: u32, flags: u32) {
    let mut m = [0; 16];
    for (w, b) in m.iter_mut().zip(block.as_chunks::<4>().0) {
        *w = u32::from_le_bytes(*b);
    }
    let mut s = [cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3], 0, 0, len, flags];
    round(&mut s, &m, &MSG_SCHEDULE[0]);
    round(&mut s, &m, &MSG_SCHEDULE[1]);
    round(&mut s, &m, &MSG_SCHEDULE[2]);
    round(&mut s, &m, &MSG_SCHEDULE[3]);
    round(&mut s, &m, &MSG_SCHEDULE[4]);
    round(&mut s, &m, &MSG_SCHEDULE[5]);
    round(&mut s, &m, &MSG_SCHEDULE[6]);
    for i in 0..8 {
        cv[i] = s[i] ^ s[i + 8];
    }
}

/// The hash of `parts`, one after another. `None`: they are longer than a chunk.
pub fn hash(parts: &[&[u8]]) -> Option<[u8; 32]> {
    let (mut cv, mut block, mut at, mut total, mut start) = (IV, [0u8; 64], 0, 0usize, CHUNK_START);
    for p in parts {
        total = total.checked_add(p.len()).filter(|t| *t <= CHUNK)?;
        let mut p = *p;
        while !p.is_empty() {
            // The last block is another kind, so a full one waits until there is more.
            if at == 64 {
                compress(&mut cv, &block, 64, start);
                (block, at, start) = ([0; 64], 0, 0);
            }
            let n = p.len().min(64 - at);
            block[at..at + n].copy_from_slice(&p[..n]);
            (at, p) = (at + n, &p[n..]);
        }
    }
    compress(&mut cv, &block, at as u32, start | CHUNK_END | ROOT);
    let mut out = [0; 32];
    for (o, w) in out.as_chunks_mut::<4>().0.iter_mut().zip(cv) {
        *o = w.to_le_bytes();
    }
    Some(out)
}
