// SPDX-License-Identifier: AGPL-3.0-or-later
//! R_q = Z_q[X]/(X^256+1). The shared matrix stays transformed.
//! Only the requested prefix of each wrap inner product is evaluated.
pub const D: usize = 256;
pub type Poly = [i32; D];

pub struct Ring {
    pub q: i32,
    roots: [i32; 2 * D],
    scale: i32,
}

impl Ring {
    pub fn new(bits: usize) -> Self {
        // Primes just below 2^bits, primitive 512th roots.
        let (q, psi) = match bits {
            24 => (16_760_833, 3_091_885),
            25 => (33_550_337, 8_433_925),
            26 => (67_104_769, 16_408_154),
            27 => (134_176_769, 131_177_228),
            _ => unreachable!(),
        };
        let mut roots = [1; 2 * D];
        for i in 1..2 * D {
            roots[i] = (roots[i - 1] as i64 * psi % q as i64) as i32;
        }
        assert_eq!(roots[D], q - 1);
        Self {
            q,
            roots,
            scale: q - (q - 1) / D as i32,
        }
    }

    fn mul(&self, x: i32, y: i32) -> i32 {
        (x as i64 * y as i64 % self.q as i64) as i32
    }

    // Radix-2 cyclic transform, twisted on entry/untwisted on exit.
    fn transform(&self, mut p: Poly, inverse: bool) -> Poly {
        if !inverse {
            for (x, &w) in p.iter_mut().zip(&self.roots) {
                *x = self.mul(x.rem_euclid(self.q), w);
            }
        }
        for i in 0..D {
            let j = (i as u8).reverse_bits() as usize;
            if i < j {
                p.swap(i, j)
            }
        }
        let mut half = 1;
        while half < D {
            let step = if inverse { 2 * D - D / half } else { D / half };
            for pair in p.chunks_exact_mut(2 * half) {
                let (lo, hi) = pair.split_at_mut(half);
                for (i, (a, b)) in lo.iter_mut().zip(hi).enumerate() {
                    let u = *a;
                    let v = self.mul(*b, self.roots[i * step % (2 * D)]);
                    *a = if u + v >= self.q {
                        u + v - self.q
                    } else {
                        u + v
                    };
                    *b = if u < v { u + self.q - v } else { u - v };
                }
            }
            half *= 2;
        }
        if inverse {
            for (i, v) in p.iter_mut().enumerate() {
                *v = self.mul(self.mul(*v, self.scale), self.roots[(2 * D - i) % (2 * D)]);
            }
        }
        p
    }

    pub fn matrix(&self, rows: Vec<Poly>) -> Vec<Poly> {
        rows.into_iter().map(|p| self.transform(p, false)).collect()
    }

    pub fn apply(&self, matrix: &[Poly], v: &[Poly], transpose: bool) -> Vec<Poly> {
        self.apply_rows(matrix, &mut v.to_vec(), transpose).collect()
    }

    /// Transform the disposable operand in place and yield one product row at a time.
    pub(super) fn apply_rows<'a>(&'a self, matrix: &'a [Poly], v: &'a mut [Poly], transpose: bool) -> impl Iterator<Item = Poly> + 'a {
        let k = v.len();
        assert_eq!(matrix.len(), k * k);
        for p in v.iter_mut() {
            *p = self.transform(*p, false);
        }
        (0..k).map(move |i| {
            let mut sum = [0i64; D];
            for (j, p) in v.iter().enumerate() {
                let a = &matrix[if transpose { j * k + i } else { i * k + j }];
                for h in 0..D {
                    sum[h] += a[h] as i64 * p[h] as i64;
                }
            }
            self.transform(sum.map(|x| (x % self.q as i64) as i32), true)
        })
    }
}

/// The right operand is small. A row of the negacyclic convolution
/// matrix is a window into the signed, reversed, doubled polynomial.
pub fn inner(left: &[Poly], right: &[Poly], bits: usize) -> [i64; 128] {
    let mut out = [0i64; 128];
    for (p, r) in left.iter().zip(right) {
        let mut row = [0; 2 * D];
        for i in 0..D {
            row[D - 1 - i] = r[i];
            row[2 * D - 1 - i] = -r[i];
        }
        // For output h we need r[h],...,r[0],-r[D-1],...,-r[h+1].
        for (h, v) in out[..bits].iter_mut().enumerate() {
            let start = D - 1 - h;
            for i in 0..D {
                *v += p[i] as i64 * row[start + i] as i64;
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn negacyclic_products() {
        for bits in 24..=27 {
            let ring = Ring::new(bits);
            let p = std::array::from_fn(|i| ring.q - 13 * i as i32 - 1);
            let r = std::array::from_fn(|i| i as i32 % 5 - 2);
            let got = ring.apply(&ring.matrix(vec![p]), &[r], true);
            let prefix = inner(&[p], &[r], 128);
            let mut want = [0i64; D];
            for i in 0..D {
                for j in 0..D {
                    want[(i + j) % D] += p[i] as i64 * r[j] as i64 * if i + j < D { 1 } else { -1 };
                }
            }
            assert_eq!(prefix[..], want[..128]);
            assert_eq!(got[0], want.map(|x| x.rem_euclid(ring.q as i64) as i32));
        }
    }
}
