// SPDX-License-Identifier: AGPL-3.0-or-later
//! The run, and its table of digits (`Dsig.LastProof.Table`).

use rayon::prelude::*;

/// An element of `GF(2)[X]/(X^192 + X^7 + X^2 + X + 1)`, by its bits.
pub type W = [u64; 3];

const LOW: [usize; 4] = [0, 1, 2, 7];

/// Cells of a row, as a logarithm.
pub const ROW: usize = 11;
/// Where a row keeps a quotient's digits, and the first digits of its carries; the other digits follow every `CARRIES` cells.
pub const QUOTIENT: usize = 256;
pub const CARRIES: usize = 512;
/// Digits of a carry, in base `BASE`.
pub const DIGITS: usize = 3;
pub const BASE: u32 = 5;

fn bit(a: &[u64], i: usize) -> bool {
    a[i / 64] >> (i % 64) & 1 == 1
}

/// `a b + c`, and the quotient of `a b + c` by the modulus.
pub fn mul_add(a: &W, b: &W, c: &W) -> (W, W) {
    let mut t = [0u64; 6];
    for i in (0..192).filter(|i| bit(b, *i)) {
        for (j, w) in a.iter().enumerate() {
            t[i / 64 + j] ^= w << (i % 64);
            if i % 64 > 0 {
                t[i / 64 + j + 1] ^= w >> (64 - i % 64);
            }
        }
    }
    (0..3).for_each(|i| t[i] ^= c[i]);
    let mut q = [0u64; 3];
    for i in (192..384).rev().filter(|i| i / 64 < 6) {
        if bit(&t, i) {
            q[(i - 192) / 64] |= 1 << (i % 64);
            t[i / 64] ^= 1 << (i % 64);
            for l in LOW {
                let at = i - 192 + l;
                t[at / 64] ^= 1 << (at % 64);
            }
        }
    }
    ([t[0], t[1], t[2]], q)
}

pub struct Run {
    pub first: W,
    pub second: W,
    pub constant: W,
    pub values: Vec<W>,
    /// A digit below `BASE` a cell.
    pub table: Vec<u8>,
}

impl Run {
    pub fn new(k: usize, first: W, second: W, constant: W) -> Run {
        let rows = 1usize << k;
        let mut values = vec![first, second];
        let mut quotients = vec![];
        for r in 0..rows - 2 {
            let (next, q) = mul_add(&values[r + 1], &values[r], &constant);
            values.push(next);
            quotients.push(q);
        }
        let mut table = vec![0u8; rows << ROW];
        table.par_chunks_exact_mut(1 << ROW).enumerate().for_each(|(r, cells)| {
            let v = values[r];
            (0..192).for_each(|i| cells[i] = bit(&v, i) as u8);
            if r + 2 >= rows {
                return;
            }
            let (a, q, next) = (values[r + 1], quotients[r], values[r + 2]);
            // The sides of the identity over the integers, less twice the carries.
            let mut sum = [0u32; 384];
            for i in (0..192).filter(|i| bit(&a, *i)) {
                (0..192).for_each(|j| sum[i + j] += bit(&v, j) as u32);
            }
            for i in (0..192).filter(|i| bit(&q, *i)) {
                LOW.iter().chain(&[192]).for_each(|l| sum[i + l] += 1);
                cells[QUOTIENT + i] = 1;
            }
            for i in 0..192 {
                sum[i] += bit(&constant, i) as u32;
                sum[i] -= bit(&next, i) as u32;
            }
            for (i, s) in sum.into_iter().enumerate() {
                assert!(s % 2 == 0 && s / 2 < BASE.pow(DIGITS as u32));
                let mut h = s / 2;
                for j in 0..DIGITS {
                    cells[CARRIES * (j + 1) + i] = (h % BASE) as u8;
                    h /= BASE;
                }
            }
        });
        Run { first, second, constant, values, table }
    }

    /// The run the tests and the timings prove. Its first values and its constant have nearly every bit set: the check adds a power of the
    /// random point for each bit of the statement, so this is about the most a statement costs.
    pub fn sample(k: usize) -> Run {
        Run::new(k, [!0; 3], [!2, !0, !0], [!0, !8, !0])
    }

    /// The statement as the program reads it.
    pub fn statement(&self) -> Vec<u8> {
        [self.first, self.second, self.constant, *self.values.last().unwrap()].iter().flatten().flat_map(|w| w.to_le_bytes()).collect()
    }
}
