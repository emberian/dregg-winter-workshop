// SPDX-License-Identifier: AGPL-3.0-or-later
//! The run, and its table of bits (`Dsig.LastProof.Table`).

/// An element of `GF(2)[X]/(X^192 + X^7 + X^2 + X + 1)`, by its bits.
pub type W = [u64; 3];

const LOW: [usize; 4] = [0, 1, 2, 7];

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
    pub table: Vec<bool>,
}

impl Run {
    pub fn new(k: usize, first: W, second: W, constant: W) -> Run {
        let rows = 1usize << k;
        let mut values = vec![first, second];
        let mut table = vec![false; rows << 12];
        for r in 0..rows {
            let v = values[r];
            let cells = &mut table[r << 12..(r + 1) << 12];
            (0..192).for_each(|i| cells[i] = bit(&v, i));
            if r + 2 >= rows {
                continue;
            }
            let a = values[r + 1];
            let (next, q) = mul_add(&a, &v, &constant);
            values.push(next);
            // The sides of the identity over the integers, less twice the carries.
            let mut sum = [0u32; 384];
            for i in (0..192).filter(|i| bit(&a, *i)) {
                (0..192).for_each(|j| sum[i + j] += bit(&v, j) as u32);
            }
            for i in (0..192).filter(|i| bit(&q, *i)) {
                LOW.iter().chain(&[192]).for_each(|l| sum[i + l] += 1);
                cells[256 + i] = true;
            }
            for i in 0..192 {
                sum[i] += bit(&constant, i) as u32;
                sum[i] -= bit(&next, i) as u32;
            }
            for (i, s) in sum.into_iter().enumerate() {
                assert!(s % 2 == 0 && s < 256);
                (0..7).for_each(|j| cells[512 * (j + 1) + i] = s >> (j + 1) & 1 == 1);
            }
        }
        Run { first, second, constant, values, table }
    }

    /// The statement as the program reads it.
    pub fn statement(&self) -> Vec<u8> {
        [self.first, self.second, self.constant, *self.values.last().unwrap()].iter().flatten().flat_map(|w| w.to_le_bytes()).collect()
    }
}
