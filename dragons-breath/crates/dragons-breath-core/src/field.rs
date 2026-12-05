//! The Mersenne field `M31 = 2^31 - 1`, a deterministic XOF, and dense matrices over the field.

use alloc::vec;
use alloc::vec::Vec;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Shake256, Shake256Reader};

pub const P: u32 = 2_147_483_647;

#[inline]
pub fn fadd(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= P { s - P } else { s }
}
#[inline]
pub fn fsub(a: u32, b: u32) -> u32 {
    if a >= b { a - b } else { a + P - b }
}
#[inline]
pub fn fneg(a: u32) -> u32 {
    if a == 0 { 0 } else { P - a }
}
#[inline]
pub fn fred(x: u64) -> u32 {
    let y = (x & P as u64) + (x >> 31);
    let y = (y & P as u64) + (y >> 31);
    if y >= P as u64 { (y - P as u64) as u32 } else { y as u32 }
}
#[inline]
pub fn fmul(a: u32, b: u32) -> u32 {
    fred(a as u64 * b as u64)
}
pub fn fpow(mut a: u32, mut e: u64) -> u32 {
    let mut r = 1u32;
    while e > 0 {
        if e & 1 == 1 {
            r = fmul(r, a);
        }
        a = fmul(a, a);
        e >>= 1;
    }
    r
}
/// Multiplicative inverse; `a` must be nonzero.
pub fn finv(a: u32) -> u32 {
    assert!(a != 0, "inverse of zero");
    fpow(a, P as u64 - 2)
}
/// Lift a signed integer into `[0, P)`.
#[inline]
pub fn lift(i: i64) -> u32 {
    i.rem_euclid(P as i64) as u32
}
/// Centered representative in `(-P/2, P/2]`.
#[inline]
pub fn centered(x: u32) -> i64 {
    if x > P / 2 { x as i64 - P as i64 } else { x as i64 }
}

/// Deterministic extendable-output stream (SHAKE256) with unbiased `M31` sampling by rejection.
/// Every part is length-prefixed, so distinct part lists never collide.
pub struct Xof(Shake256Reader);

impl Xof {
    pub fn new(parts: &[&[u8]]) -> Xof {
        let mut h = Shake256::default();
        for p in parts {
            h.update(&(p.len() as u64).to_le_bytes());
            h.update(p);
        }
        Xof(h.finalize_xof())
    }
    pub fn u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.0.read(&mut b);
        u64::from_le_bytes(b)
    }
    pub fn bytes(&mut self, out: &mut [u8]) {
        self.0.read(out);
    }
    /// Uniform element of `[0, P)`.
    pub fn m31(&mut self) -> u32 {
        loop {
            let v = (self.u64() & P as u64) as u32;
            if v != P {
                return v;
            }
        }
    }
    /// Uniform element of `[1, P)`.
    pub fn m31_nonzero(&mut self) -> u32 {
        loop {
            let v = self.m31();
            if v != 0 {
                return v;
            }
        }
    }
    /// Uniform integer in `[0, n)` (rejection sampling).
    pub fn below(&mut self, n: u64) -> u64 {
        assert!(n > 0);
        let zone = u64::MAX - (u64::MAX % n);
        loop {
            let v = self.u64();
            if v < zone {
                return v % n;
            }
        }
    }
    /// Uniform float in `[0, 1)`.
    pub fn unit_f64(&mut self) -> f64 {
        (self.u64() >> 11) as f64 / (1u64 << 53) as f64
    }
}

/// Dense row-major matrix over `M31`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mat {
    pub r: usize,
    pub c: usize,
    pub d: Vec<u32>,
}

impl Mat {
    pub fn zeros(r: usize, c: usize) -> Mat {
        Mat { r, c, d: vec![0; r * c] }
    }
    pub fn rand(r: usize, c: usize, x: &mut Xof) -> Mat {
        Mat { r, c, d: (0..r * c).map(|_| x.m31()).collect() }
    }
    pub fn from_vec(r: usize, c: usize, d: Vec<u32>) -> Mat {
        assert_eq!(d.len(), r * c);
        Mat { r, c, d }
    }
    #[inline]
    pub fn at(&self, i: usize, j: usize) -> u32 {
        self.d[i * self.c + j]
    }
    pub fn row(&self, i: usize) -> &[u32] {
        &self.d[i * self.c..(i + 1) * self.c]
    }
    pub fn row_mut(&mut self, i: usize) -> &mut [u32] {
        &mut self.d[i * self.c..(i + 1) * self.c]
    }
    pub fn add_assign(&mut self, o: &Mat) {
        assert_eq!((self.r, self.c), (o.r, o.c));
        for (a, b) in self.d.iter_mut().zip(&o.d) {
            *a = fadd(*a, *b);
        }
    }
    pub fn sub_assign(&mut self, o: &Mat) {
        assert_eq!((self.r, self.c), (o.r, o.c));
        for (a, b) in self.d.iter_mut().zip(&o.d) {
            *a = fsub(*a, *b);
        }
    }
    /// `self += s * o`.
    pub fn axpy(&mut self, s: u32, o: &Mat) {
        assert_eq!((self.r, self.c), (o.r, o.c));
        for (a, b) in self.d.iter_mut().zip(&o.d) {
            *a = fadd(*a, fmul(s, *b));
        }
    }
    /// Rows `from..to`.
    pub fn rows(&self, from: usize, to: usize) -> Mat {
        Mat { r: to - from, c: self.c, d: self.d[from * self.c..to * self.c].to_vec() }
    }
    /// Columns `from..to`.
    pub fn cols(&self, from: usize, to: usize) -> Mat {
        let w = to - from;
        let mut m = Mat::zeros(self.r, w);
        for i in 0..self.r {
            m.row_mut(i).copy_from_slice(&self.row(i)[from..to]);
        }
        m
    }
    pub fn transpose(&self) -> Mat {
        let mut t = Mat::zeros(self.c, self.r);
        for i in 0..self.r {
            for j in 0..self.c {
                t.d[j * self.r + i] = self.d[i * self.c + j];
            }
        }
        t
    }
}

/// `a * b` over `M31`. Accumulates in `u64` with lazy reduction.
pub fn matmul(a: &Mat, b: &Mat) -> Mat {
    assert_eq!(a.c, b.r);
    let mut out = Mat::zeros(a.r, b.c);
    let mut acc = vec![0u64; b.c];
    for i in 0..a.r {
        acc.iter_mut().for_each(|v| *v = 0);
        for (k, &av) in a.row(i).iter().enumerate() {
            if av == 0 {
                continue;
            }
            let brow = b.row(k);
            for (s, &bv) in acc.iter_mut().zip(brow) {
                // each product < 2^62; fold every step into a 63-bit-safe accumulator
                *s += av as u64 * bv as u64;
                if *s >= (1u64 << 63) {
                    *s = fred(*s) as u64;
                }
            }
        }
        for (o, s) in out.row_mut(i).iter_mut().zip(&acc) {
            *o = fred(*s);
        }
    }
    out
}
