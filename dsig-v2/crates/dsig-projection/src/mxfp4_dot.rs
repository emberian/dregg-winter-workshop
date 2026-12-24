// SPDX-License-Identifier: AGPL-3.0-or-later
//! Products of `MXFP4` rows with `MXFP4` rows, exact, and rounded once to BF16 (Lean `Dreggference.Moe.Mxfp4Dot`).
//!
//! The projection proof is about rows of 16-bit integers. A row of blocks is one, or a few: blocks whose scales
//! are within [`REACH`] binades of a base are integers in the unit of that base, and what is left of the row goes
//! to the next ([`Rebased`]). So a claimed product of blocks is claimed products of integers, and the shift, the
//! sum over the parts and the rounding are the verifier's own ([`Rebased::round`]; Lean `rebased_exact`).

use super::mxfp4::{BIAS, BYTES, ELEMS, TWICE};
use super::{Result, SumcheckVerifyError};

/// `12 * 2^REACH < 2^15`: how far above its part's base a block's scale may be.
pub const REACH: u8 = 11;

/// An integer below `2^575` in magnitude, two's complement, low word first. In units of `2^-256` it holds the sum
/// of any `2^15` blocks' products (Lean `sumFrom_bound`: `2^15 * 4608 * 2^508`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exact([u64; 9]);

impl Exact {
    pub const ZERO: Self = Exact([0; 9]);

    /// Add `v * 2^shift`, for `shift <= 508`.
    pub fn add(&mut self, v: i64, shift: usize) {
        assert!(shift <= 508, "the shift of two scale bytes");
        let (at, bits) = (shift / 64, shift % 64);
        let low = i128::from(v) << bits;
        let sign = (low >> 127) as u64;
        let mut carry = false;
        for (i, a) in self.0.iter_mut().enumerate().skip(at) {
            let word = match i - at {
                0 => low as u64,
                1 => (low >> 64) as u64,
                _ => sign,
            };
            let (s, c) = a.overflowing_add(word);
            let (s, d) = s.overflowing_add(carry.into());
            (*a, carry) = (s, c || d);
        }
    }

    /// Whether it is negative, and its magnitude.
    fn parts(self) -> (bool, [u64; 9]) {
        let negative = self.0[8] >> 63 == 1;
        let mut m = self.0;
        if negative {
            let mut carry = true;
            for w in &mut m {
                (*w, carry) = (!*w).overflowing_add(carry.into());
            }
        }
        (negative, m)
    }

    /// The nearest BF16 to `self * 2^-256`, ties to even (Lean `bf16`). A sum of zero is `+0`.
    pub fn bf16(self) -> u16 {
        let (negative, m) = self.parts();
        let log = m.iter().rposition(|&w| w != 0).map_or(0, |i| 64 * i + 63 - m[i].leading_zeros() as usize);
        let b = log.saturating_sub(130);
        // `m / 2^d`, below `2^9`, and what is left of it against a half.
        let d = 123 + b;
        let (i, s) = (d / 64, d % 64);
        let q = (u128::from(m[i]) | u128::from(m.get(i + 1).copied().unwrap_or(0)) << 64) >> s;
        let half = m[(d - 1) / 64] >> ((d - 1) % 64) & 1 == 1;
        let below = m[(d - 1) / 64] & ((1 << ((d - 1) % 64)) - 1) != 0 || m[..(d - 1) / 64].iter().any(|&w| w != 0);
        let q = q as usize + usize::from(half && (below || q & 1 == 1));
        (b * 128 + q).min(0x7f80) as u16 | u16::from(negative) << 15
    }
}

fn shape(what: String) -> SumcheckVerifyError {
    SumcheckVerifyError::InvalidShape(what)
}

/// The blocks of rows of `cols` elements; none of them is NaN.
fn blocks(cols: usize, raw: &[u8]) -> Result<&[[u8; BYTES]]> {
    let (all, rest) = raw.as_chunks::<BYTES>();
    if cols == 0 || cols % ELEMS != 0 || cols > 1 << 15 || !rest.is_empty() || all.len() % (cols / ELEMS) != 0 {
        return Err(shape(format!("{} bytes as MXFP4 rows of {cols}", raw.len())));
    }
    if all.iter().any(|b| b[16] == 255) {
        return Err(shape("an MXFP4 block that is NaN".into()));
    }
    Ok(all)
}

fn twice(b: &[u8; BYTES]) -> [i16; ELEMS] {
    std::array::from_fn(|i| TWICE[(b[i / 2] >> (4 * (i % 2)) & 15) as usize].into())
}

fn is_zero(b: &[u8; BYTES]) -> bool {
    b[..16].iter().all(|v| v & 0x77 == 0)
}

/// The product of two rows from its definition, for scale bytes of any distance (Lean `exact`).
pub fn exact(x: &[u8], w: &[u8]) -> Result<Exact> {
    if x.len() != w.len() {
        return Err(shape("rows of two lengths".into()));
    }
    let cols = x.len() / BYTES * ELEMS;
    let mut sum = Exact::ZERO;
    for (x, w) in blocks(cols, x)?.iter().zip(blocks(cols, w)?) {
        let dot: i32 = twice(x).iter().zip(twice(w)).map(|(&a, b)| i32::from(a) * i32::from(b)).sum();
        sum.add(dot.into(), usize::from(x[16]) + usize::from(w[16]));
    }
    Ok(sum)
}

/// Rows of blocks as rows of 16-bit integers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rebased {
    /// The parts of all rows, `cols` integers each.
    pub x: Vec<i16>,
    /// The row that each part is of, in order, and its base: the scale byte that is one.
    parts: Vec<(usize, u8)>,
}

impl Rebased {
    pub fn new(cols: usize, raw: &[u8]) -> Result<Self> {
        let mut out = Rebased { x: Vec::new(), parts: Vec::new() };
        for (r, row) in blocks(cols, raw)?.chunks_exact(cols / ELEMS).enumerate() {
            let mut from = Some(0);
            while let Some(least) = from {
                // A row of zeros is one part too, so that every row has a product.
                let base = row.iter().filter(|b| !is_zero(b) && b[16] >= least).map(|b| b[16]).min().unwrap_or(0);
                let mut above = false;
                for b in row {
                    let shift = b[16].checked_sub(base).filter(|_| !is_zero(b));
                    above |= shift.is_some_and(|s| s > REACH);
                    let shift = shift.filter(|&s| s <= REACH);
                    out.x.extend(twice(b).map(|v| shift.map_or(0, |s| v << s)));
                }
                out.parts.push((r, base));
                from = above.then(|| base + REACH + 1);
            }
        }
        Ok(out)
    }

    /// Rows of integers.
    pub fn parts(&self) -> usize {
        self.parts.len()
    }

    /// The BF16 products of the rows, from `y`, the integer products of the parts with `rows` rows of weights.
    pub fn round(&self, y: &[i64], rows: usize) -> Result<Vec<u16>> {
        if rows == 0 || Some(y.len()) != self.parts.len().checked_mul(rows) {
            return Err(shape(format!("{} products of {} parts with {rows} rows", y.len(), self.parts.len())));
        }
        let mut sums = vec![Exact::ZERO; self.parts.last().map_or(0, |p| p.0 + 1) * rows];
        for (y, &(r, base)) in y.chunks_exact(rows).zip(&self.parts) {
            for (sum, &y) in sums[r * rows..].iter_mut().zip(y) {
                sum.add(y, usize::from(base) + usize::from(BIAS));
            }
        }
        Ok(sums.into_iter().map(Exact::bf16).collect())
    }
}
