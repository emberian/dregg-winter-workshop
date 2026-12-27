// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a prover lays in a book's memory for the regions that check an ML-DSA-65 signature (Lean `PanZk.Zkvm.MlDsaBook`, whose header says what each array is).
//!
//! The regions write nothing: they check that each array is what FIPS 204 makes of the ones before it. So every word here is advice, and a wrong one stops the run.

pub mod quorum;

use dsig_field::keccak::keccak_f;
use dsig_realcrypto::mldsa65::{self, GAMMA2, K, KeccakSite, L, N, Q};
use crate::solana_squared::{pq_wallet::WALLET_CTX, step::wide};

/// Where the arrays are, in cells of two words (Lean `aKey` and the names after it).
const HASH: usize = 128;
const W1: usize = 132;
const HALVES: usize = 192;
const POLY: usize = 256;
const MATRIX: usize = 20_992;
const OUT: usize = 24_832;
const HINTS: usize = 27_136;
/// How many cells a signature has (Lean `sigCells`).
pub const SIG_CELLS: usize = 27_904;
/// Cells of a polynomial: its coefficients before each layer of the transform and after the last.
const LAYERS: usize = 9 * 128;
/// Cells a permutation's output takes.
const SQUEEZED: usize = 11;

const STOP: u64 = 1 << 63;
/// Lean `foldW`: the part of `x` above 23 bits comes down, since `2^23` is `2^13 - 1` modulo `q`.
fn fold(x: u64) -> u64 {
    let hi = x >> 23;
    (x ^ (hi << 23)) + (hi << 13) - hi
}

/// Lean `redW`: `x < 2^53` modulo `q`, below `2^24 + 2^14`.
fn reduce(x: u64) -> u64 {
    fold(fold(fold(x)))
}

/// The table of the 256 roots that the transforms read, two a cell: `i` and `i + 128` (Lean `zetaProg`).
pub fn roots() -> [u64; 256] {
    let mut z = [0u64; 256];
    let at = |i: usize| if i < 128 { 2 * i } else { 2 * (i - 128) + 1 };
    z[0] = 1;
    let mut factors = [1753u64; 8];
    (0..7).rev().for_each(|k| factors[k] = factors[k + 1] * factors[k + 1] % Q as u64);
    // The root numbered `h + r` is the one numbered `r` by the factor of `h`; the lower ones are there when they are read, whatever the order of the lanes.
    for k in 0..8 {
        for r in 0..1 << k {
            z[at((1 << k) + r)] = reduce(z[at(r)] * factors[k]);
        }
    }
    z
}

struct Laid<'a> {
    w: Vec<u64>,
    roots: &'a [u64; 256],
    poly: usize,
    out: usize,
}

impl Laid<'_> {
    fn words(&mut self, cell: usize, l: impl IntoIterator<Item = u64>) {
        for (i, x) in l.into_iter().enumerate() {
            self.w[2 * cell + i] = x;
        }
    }

    /// `n` permutations from `st`, a block of 17 words of the array at `cell` into each if there are any; their outputs are laid at `out` of the sponges' cells.
    fn sponge(&mut self, mut st: [u64; 25], blocks: Option<usize>, n: usize, out: usize) {
        for i in 0..n {
            if let Some(cell) = blocks {
                (0..17).for_each(|j| st[j] ^= self.w[2 * cell + 17 * i + j]);
            }
            keccak_f(&mut st);
            self.words(self.out + out + SQUEEZED * i, st[..21].iter().copied());
        }
    }

    /// The polynomial `t` and its transform, layer by layer (Lean `nttProg`).
    fn transform(&mut self, t: usize, a: impl Fn(usize) -> u64) {
        let base = self.poly + LAYERS * t;
        for i in 0..128 {
            self.words(base + i, [a(i), a(i + 128)]);
        }
        for l in 0..8 {
            let (from, to) = (2 * (base + 128 * l), 2 * (base + 128 * (l + 1)));
            for i in 0..128 {
                let m = (i & ((1 << l) - 1)) | 1 << l;
                let root = self.roots[if m < 128 { 2 * m } else { 2 * (m - 128) + 1 }];
                let (x, t) = (self.w[from + 2 * i], reduce(root * self.w[from + 2 * i + 1]));
                // Place `j < 128` is the first word of cell `j`, and `j + 128` the second.
                let place = |j: usize| to + 2 * (j % 128) + j / 128;
                self.w[place(2 * i)] = x + t;
                self.w[place(2 * i + 1)] = x + 3 * Q as u64 - t;
            }
        }
    }
}

fn le(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks(8).map(|c| {
        let mut w = [0; 8];
        w[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(w)
    })
}

/// The arrays of the signature `sig` by `pk` of the 32 bytes `d` with 18 zeros after them, in the wallets' context: what Lean `sigProg` checks. `None` where FIPS 204 does not accept it, or takes more of a hash than the regions do.
pub fn lay(pk: &[u8], d: &[u64; 4], sig: &[u8], roots: &[u64; 256]) -> Option<Vec<u64>> {
    let m = mldsa65::format_message(&wide(d), WALLET_CTX)?;
    let s = mldsa65::verify_trace(pk, &m, sig)?;
    // Each sample occupies one contiguous run of permutations. The book reserves six
    // SHAKE128 blocks per matrix entry (Lean expandProg), two SHAKE256 blocks for the ball.
    if !s.accepted || s.keccak_sites.chunk_by(|a, b| a == b).any(|run| match run[0] {
        KeccakSite::ExpandA { .. } => run.len() > 6,
        KeccakSite::SampleInBall => run.len() > 2,
        _ => false,
    }) {
        return None;
    }
    let key = &s.pk;
    let mut a = Laid { w: vec![0; 2 * SIG_CELLS], roots, poly: POLY, out: OUT };

    // The key's hash, whose first words are the device's name.
    a.words(0, le(pk).chain([0x1F]));
    a.w[254] = STOP;
    a.sponge([0; 25], Some(0), 15, 0);
    let mut st = [0; 25];
    let mut text = s.tr.to_vec();
    text.extend(m);
    text.extend([0x1F, 0x80]);
    le(&text).enumerate().for_each(|(i, w)| st[i] = w);
    a.sponge(st, None, 1, 165);

    // Every polynomial that is transformed: `z`, the challenge, `t1`, `w`.
    let of = |x: i64| x.rem_euclid(Q) as u64;
    for (t, z) in s.z.iter().enumerate() {
        a.transform(t, |j| (Q + z[j] as i64) as u64);
    }
    a.transform(L, |j| of(s.c[j] as i64));
    for (r, t1) in key.t1.iter().enumerate() {
        a.transform(L + 1 + r, |j| (t1[j] as u64) << 13);
    }
    for (r, w) in s.w_approx.iter().enumerate() {
        a.transform(L + 1 + K + r, |j| w[j] as u64);
    }

    // `w1` by halves of rows, and as it is hashed after `mu`.
    for r in 0..K {
        for j in 0..N {
            let (hint, half, i) = (s.h[r][j], j / 128, j % 128);
            a.w[2 * (HINTS + 128 * r + i) + half] = hint as u64;
            let high = s.w1[r][j] as u64;
            a.w[2 * (HALVES + 8 * r + i / 16) + half] |= high << (4 * (i % 16));
            a.w[2 * W1 + 8 + 16 * r + j / 16] |= high << (4 * (j % 16));
        }
    }
    debug_assert_eq!(GAMMA2 * 32, Q - 1);
    a.words(W1, le(&s.mu));
    (a.w[2 * W1 + 104], a.w[2 * W1 + 118]) = (0x1F, STOP);
    a.sponge([0; 25], Some(W1), 7, 176);
    a.words(HASH, le(&s.c_tilde));
    let mut st = [0; 25];
    le(&s.c_tilde).enumerate().for_each(|(i, w)| st[i] = w);
    (st[6], st[16]) = (0x1F, STOP);
    a.sponge(st, None, 2, 253);

    // The matrix, out of the streams it is sampled from.
    for (r, row) in mldsa65::expand_a_hat(&key.rho).iter().enumerate() {
        for (j, p) in row.iter().enumerate() {
            let n = L * r + j;
            let mut st = [0; 25];
            le(&key.rho).enumerate().for_each(|(i, w)| st[i] = w);
            (st[4], st[20]) = (j as u64 | (r as u64) << 8 | 0x1F_0000, STOP);
            a.sponge(st, None, 6, 275 + 6 * SQUEEZED * n);
            for i in 0..128 {
                a.words(MATRIX + 128 * n + i, [p[i] as u64, p[i + 128] as u64]);
            }
        }
    }
    Some(a.w)
}
