// SPDX-License-Identifier: AGPL-3.0-or-later
//! The recurrent memory of a gated delta net, in integers.
//!
//! A head keeps a matrix `S` of `width` keys by `width` values. A token brings a key, a query and a value, a
//! rate `beta` and a decay `alpha`; it reads `r = alpha S^T k`, writes `S := alpha S + k (beta (v - r))^T`, and
//! its output is `S^T q`. Keys and queries are taken at length 1.
//!
//! No cell of `S` is rounded. What is kept is `gain * S`, whose step is a sum of integers when the gain grows by
//! `1 / alpha` (Lean `Dreggference.Moe.Memory.lifted_state`); the one rounding is where a value is read. A gain that
//! would pass [`GAIN_MAX`] closes the matrix and opens an empty one, and the closed one stays beside it until the
//! next is closed. A write is forgotten only then, at a weight near `2^-12` unless a matrix was closed for its size.
//! Gains are integers, so the decay applied is `alpha` to within `2^-10`.
//!
//! The verifier runs this itself. Everything the memory reads comes from products the receipt proves, so a receipt
//! says nothing about it.

use crate::net::{divide, small, GATE_PLACES, PLACES};

/// A new matrix's gain, and the largest.
const GAIN_MIN: i64 = 1 << 9;
const GAIN_MAX: i64 = 1 << 21;
/// Widest head: one write at the largest gain fits [`Head::room`].
pub const MAX_WIDTH: usize = 1 << 10;

/// What a token brings to a head. `key` and `query` are [`crate::net::normalize`]d.
pub struct Token<'a> {
    pub query: &'a [i16],
    pub key: &'a [i16],
    pub value: &'a [i16],
    /// In units of `2^-GATE_PLACES`.
    pub rate: i64,
    pub decay: i64,
}

pub struct Head {
    width: usize,
    /// `gain * S` without what `closed` holds: a row for each key.
    open: Vec<i64>,
    gain: i64,
    /// A bound on a column of `open` for keys of one unit: the sum of the writes' largest values.
    load: i64,
    closed: Vec<i64>,
    /// The gain at which `closed` was closed.
    last: i64,
}

impl Head {
    pub fn new(width: usize) -> Self {
        Head { width, open: vec![0; width * width], gain: GAIN_MIN, load: 0, closed: vec![0; width * width], last: GAIN_MIN }
    }

    /// The largest load. The squares of a normalized row sum to at most `width * 258^2`: before its rounding a value is
    /// within 257/256 of 256 over the root mean square. So a read is at most that times the load (Lean `read_fits`).
    fn room(&self) -> i64 {
        i64::MAX / (self.width as i64 * 258 * 258)
    }

    fn decay(&mut self, by: i64) {
        let decayed = |gain: i64| divide(i128::from(gain) << GATE_PLACES, by.clamp(1, 1 << GATE_PLACES).into()) as i64;
        let next = decayed(self.gain);
        if next <= GAIN_MAX && self.load + (next << 15) <= self.room() {
            self.gain = next;
            return;
        }
        std::mem::swap(&mut self.open, &mut self.closed);
        self.open.fill(0);
        (self.last, self.load, self.gain) = (self.gain, 0, decayed(GAIN_MIN));
    }

    /// `S^T x`, each value to the nearest integer.
    fn read(&self, x: &[i16]) -> impl Iterator<Item = i128> + '_ {
        let product = |m: &[i64]| {
            let mut y = vec![0i64; self.width];
            for (row, &x) in m.chunks_exact(self.width).zip(x) {
                // A partial sum may pass 64 bits; the whole does not.
                y.iter_mut().zip(row).for_each(|(y, &s)| *y = y.wrapping_add(s.wrapping_mul(x.into())));
            }
            y
        };
        let (last, gain) = (i128::from(self.last), i128::from(self.gain));
        let whole = (self.width as i128) << (2 * PLACES);
        product(&self.open).into_iter().zip(product(&self.closed)).map(move |(open, closed)| {
            divide(i128::from(open) * last + i128::from(closed) * i128::from(GAIN_MIN), whole * last * gain)
        })
    }

    /// One token: its output.
    pub fn step(&mut self, t: &Token<'_>) -> Vec<i16> {
        self.decay(t.decay);
        let change: Vec<i64> = self.read(t.key).zip(t.value)
            .map(|(r, &v)| i64::from(small(divide(i128::from(t.rate) * (i128::from(v) - r), 1 << GATE_PLACES))) * self.gain)
            .collect();
        for (row, &k) in self.open.chunks_exact_mut(self.width).zip(t.key) {
            row.iter_mut().zip(&change).for_each(|(s, &c)| *s += i64::from(k) * c);
        }
        self.load += change.iter().map(|c| c.abs()).max().unwrap_or(0);
        self.read(t.query).map(small).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net::normalize;

    fn next(s: &mut u64) -> i64 {
        *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (*s >> 40) as i64
    }

    /// The same recurrence in floating point, under the decays the gains make. The two differ by a few roundings and what was forgotten.
    fn compare(width: usize, tokens: usize, decay: impl Fn(i64) -> i64, largest: i64) -> usize {
        let (mut head, mut s, mut seed, mut closed) = (Head::new(width), vec![0f64; width * width], 3, 0);
        let one = (width as f64).sqrt() * 256.0;
        let clamp = |v: f64| v.clamp(i16::MIN.into(), i16::MAX.into());
        for t in 0..tokens {
            let mut row = |n: i64| (0..width).map(|_| (next(&mut seed) % (2 * n + 1) - n) as i16).collect::<Vec<_>>();
            let (query, key, value) = (normalize(&row(900)), normalize(&row(900)), row(largest));
            let (rate, decay) = (next(&mut seed) % 1025, decay(next(&mut seed)));
            let (gain, open) = (head.gain, head.open.as_ptr());
            assert!([&query, &key].iter().all(|x| x.iter().map(|&v| i64::from(v).pow(2)).sum::<i64>() <= width as i64 * 258 * 258));
            let y = head.step(&Token { query: &query, key: &key, value: &value, rate, decay });
            let new = head.open.as_ptr() != open;
            closed += usize::from(new);
            assert!(head.load <= head.room());
            let applied = if new { GAIN_MIN } else { gain } as f64 / head.gain as f64;
            assert!((applied - decay as f64 / 1024.0).abs() < 1.0 / 1024.0);
            s.iter_mut().for_each(|s| *s *= applied);
            let read = |s: &[f64], x: &[i16], j: usize| (0..width).map(|i| s[i * width + j] * f64::from(x[i]) / one).sum::<f64>();
            let change: Vec<f64> = (0..width).map(|j| clamp(rate as f64 / 1024.0 * (f64::from(value[j]) - read(&s, &key, j)))).collect();
            for i in 0..width {
                for j in 0..width {
                    s[i * width + j] += f64::from(key[i]) / one * change[j];
                }
            }
            for (j, &y) in y.iter().enumerate() {
                let real = clamp(read(&s, &query, j));
                assert!((real - f64::from(y)).abs() < 2.0 + largest as f64 / 2048.0, "token {t}, value {j}: {real} and {y}");
            }
        }
        closed
    }

    #[test]
    fn the_integers_follow_the_real_recurrence_across_closings() {
        assert!(compare(32, 600, |r| 950 + r % 75, 2000) >= 2);
        assert_eq!(compare(16, 300, |_| 1024, 2000), 0, "without decay nothing is closed");
        assert!(compare(32, 60, |r| 1 + r % 1024, 32767) >= 2, "decays down to nothing, the largest values");
    }

    /// `S = [[1, 2], [3, 4]]`, decay 1/2, key (2, 1), value (3, 6), read by (3, 1). Lean's `tooth_undecayed_read_differs` has it doubled.
    #[test]
    fn a_decay_is_applied_before_the_write() {
        let mut h = Head::new(2);
        h.open = [1, 2, 3, 4].map(|s| s * GAIN_MIN).to_vec();
        h.decay(512);
        assert_eq!(h.gain, 2 * GAIN_MIN);
        for (s, add) in h.open.iter_mut().zip([6, 12, 3, 6]) {
            *s = (*s + add * h.gain) << 17;
        }
        // (0.5 + 6) * 3 + 1.5 + 3 = 24 and (1 + 12) * 3 + 2 + 6 = 47.
        assert_eq!(h.read(&[3, 1]).collect::<Vec<_>>(), [24, 47]);
    }
}
