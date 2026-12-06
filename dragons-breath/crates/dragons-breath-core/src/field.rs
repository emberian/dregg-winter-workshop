//! The Mersenne field `M31 = 2^31 - 1`, a deterministic XOF, and dense matrices over the field.
//!
//! ## Lazy reduction
//! A product of two canonical elements is below `2^62`. [`fold`] maps any `u64` to a congruent value
//! below `2^34`, and `2^34 + 3 * 2^62 < 2^64`, so an accumulator can take three products between folds.
//! The kernels below ([`dot`], [`lincomb`], [`matmul`]) are built on that step alone: their inner loops
//! are straight-line multiply-adds over independent lanes, with no data-dependent branch. They add with
//! `wrapping_*` because the bound above, not a runtime check, rules overflow out: an overflow check per
//! multiply-add would put a branch back into every lane and stop vectorization.
//!
//! On `x86_64` the same kernels are also compiled with AVX2 enabled and chosen at run time when the CPU
//! has it (four `u64` lanes per `vpmuludq` instead of SSE2's two); results are identical either way.

use alloc::vec;
use alloc::vec::Vec;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Shake256, Shake256Reader};
use zeroize::Zeroize;

pub const P: u32 = 2_147_483_647;

#[inline]
pub fn fadd(a: u32, b: u32) -> u32 {
    let s = a.wrapping_add(b);
    s.min(s.wrapping_sub(P))
}
#[inline]
pub fn fsub(a: u32, b: u32) -> u32 {
    let d = a.wrapping_sub(b);
    d.min(d.wrapping_add(P))
}
#[inline]
pub fn fneg(a: u32) -> u32 {
    if a == 0 { 0 } else { P - a }
}
#[inline]
pub fn fred(x: u64) -> u32 {
    let y = fold(fold(x));
    if y >= P as u64 { (y - P as u64) as u32 } else { y as u32 }
}
/// Full `32 x 32 -> 64`-bit product (one `pmuludq` lane).
#[inline(always)]
fn mul(a: u32, b: u32) -> u64 {
    (a as u64).wrapping_mul(b as u64)
}
/// One lazy-reduction step: congruent to `x` and below `2^34`.
#[inline(always)]
fn fold(x: u64) -> u64 {
    (x & P as u64).wrapping_add(x >> 31)
}
/// Adds up to three products of canonical elements to a folded accumulator and folds again.
#[inline(always)]
fn mac<const N: usize>(acc: u64, products: [u64; N]) -> u64 {
    const { assert!(N <= 3) };
    fold(products.iter().fold(acc, |s, &p| s.wrapping_add(p)))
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
/// Inverts every element of `xs` in place with a single [`finv`] and `3 (n - 1)` multiplications
/// (Montgomery's trick). Every element must be nonzero.
pub fn batch_finv(xs: &mut [u32]) {
    let mut prefix = Vec::with_capacity(xs.len());
    let mut acc = 1u32;
    for &x in xs.iter() {
        assert!(x != 0, "inverse of zero");
        prefix.push(acc);
        acc = fmul(acc, x);
    }
    let mut inv = finv(acc);
    for (x, &pre) in xs.iter_mut().zip(&prefix).rev() {
        let xi = *x;
        *x = fmul(inv, pre);
        inv = fmul(inv, xi);
    }
}
/// `[1, a, a^2, ..., a^(n-1)]`.
pub fn powers(a: u32, n: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(n);
    let mut p = 1u32;
    for _ in 0..n {
        out.push(p);
        p = fmul(p, a);
    }
    out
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

#[cfg(target_arch = "x86_64")]
cpufeatures::new!(cpu_avx2, "avx2");

/// The kernels compiled with AVX2 enabled; call only after `cpu_avx2::get()`.
#[cfg(target_arch = "x86_64")]
mod avx2 {
    use super::Mat;
    #[target_feature(enable = "avx2")]
    pub(super) fn dot(a: &[u32], b: &[u32]) -> u32 {
        super::dot_kernel(a, b)
    }
    #[target_feature(enable = "avx2")]
    pub(super) fn lincomb(out: &mut [u32], terms: &[(u32, &[u32])]) {
        super::lincomb_kernel(out, terms)
    }
    #[target_feature(enable = "avx2")]
    pub(super) fn matmul(a: &Mat, b: &Mat, out: &mut Mat) {
        super::matmul_kernel(a, b, out)
    }
}

/// `sum_i a_i b_i` over `M31` for canonical inputs of equal length.
pub fn dot(a: &[u32], b: &[u32]) -> u32 {
    assert_eq!(a.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if cpu_avx2::get() {
        // SAFETY: the CPU supports AVX2.
        return unsafe { avx2::dot(a, b) };
    }
    dot_kernel(a, b)
}

#[inline(always)]
fn dot_kernel(a: &[u32], b: &[u32]) -> u32 {
    const L: usize = 8;
    let mut lanes = [0u64; L];
    let (ca, cb) = (a.chunks_exact(3 * L), b.chunks_exact(3 * L));
    let (ra, rb) = (ca.remainder(), cb.remainder());
    for (x, y) in ca.zip(cb) {
        let (x, y): (&[u32; 3 * L], &[u32; 3 * L]) = (x.try_into().unwrap(), y.try_into().unwrap());
        for l in 0..L {
            lanes[l] = mac(lanes[l], [mul(x[l], y[l]), mul(x[L + l], y[L + l]), mul(x[2 * L + l], y[2 * L + l])]);
        }
    }
    // Eight folded lanes sum below `2^37`.
    let mut acc = fold(lanes.iter().fold(0u64, |s, &v| s.wrapping_add(v)));
    for (x, y) in ra.iter().zip(rb) {
        acc = mac(acc, [mul(*x, *y)]);
    }
    fred(acc)
}

/// Feeds `values` to `sink` as consecutive little-endian `u32`s, 4 KiB per call: one hash update or
/// buffer append per block instead of one per element.
pub fn le_blocks(values: &[u32], mut sink: impl FnMut(&[u8])) {
    let mut buf = [0u8; 4096];
    for ch in values.chunks(buf.len() / 4) {
        let b = &mut buf[..4 * ch.len()];
        for (o, v) in b.chunks_exact_mut(4).zip(ch) {
            o.copy_from_slice(&v.to_le_bytes());
        }
        sink(b);
    }
}

/// Columns of a lazily reduced accumulator tile held on the stack.
const TILE: usize = 256;

/// `out = sum_i c_i v_i` over `M31` for canonical coefficients `c_i` and vectors `v_i` of `out.len()`.
pub fn lincomb(out: &mut [u32], terms: &[(u32, &[u32])]) {
    assert!(terms.iter().all(|t| t.1.len() == out.len()), "lincomb: length mismatch");
    #[cfg(target_arch = "x86_64")]
    if cpu_avx2::get() {
        // SAFETY: the CPU supports AVX2.
        return unsafe { avx2::lincomb(out, terms) };
    }
    lincomb_kernel(out, terms)
}

#[inline(always)]
fn lincomb_kernel(out: &mut [u32], terms: &[(u32, &[u32])]) {
    let n = out.len();
    let mut acc = [0u64; TILE];
    for j0 in (0..n).step_by(TILE) {
        let jl = TILE.min(n - j0);
        let acc = &mut acc[..jl];
        acc.fill(0);
        for ch in terms.chunks(3) {
            match *ch {
                [(c0, v0), (c1, v1), (c2, v2)] => {
                    let (v0, v1, v2) = (&v0[j0..j0 + jl], &v1[j0..j0 + jl], &v2[j0..j0 + jl]);
                    for j in 0..jl {
                        acc[j] = mac(acc[j], [mul(c0, v0[j]), mul(c1, v1[j]), mul(c2, v2[j])]);
                    }
                }
                [(c0, v0), (c1, v1)] => {
                    let (v0, v1) = (&v0[j0..j0 + jl], &v1[j0..j0 + jl]);
                    for j in 0..jl {
                        acc[j] = mac(acc[j], [mul(c0, v0[j]), mul(c1, v1[j])]);
                    }
                }
                [(c0, v0)] => {
                    let v0 = &v0[j0..j0 + jl];
                    for j in 0..jl {
                        acc[j] = mac(acc[j], [mul(c0, v0[j])]);
                    }
                }
                _ => unreachable!(),
            }
        }
        for (o, &s) in out[j0..j0 + jl].iter_mut().zip(acc.iter()) {
            *o = fred(s);
        }
    }
}

/// SHAKE256 output bytes buffered per refill: four rate blocks.
const XOF_BUF: usize = 4 * 136;

/// Deterministic extendable-output stream (SHAKE256) with unbiased `M31` sampling by rejection.
/// Every part is length-prefixed, so distinct part lists never collide. Output is buffered in whole
/// sponge blocks; the stream is the same as reading the SHAKE256 reader directly.
pub struct Xof {
    reader: Shake256Reader,
    buf: [u8; XOF_BUF],
    pos: usize,
}

impl Drop for Xof {
    fn drop(&mut self) {
        self.buf.zeroize();
    }
}

impl Xof {
    pub fn new(parts: &[&[u8]]) -> Xof {
        let mut h = Shake256::default();
        for p in parts {
            h.update(&(p.len() as u64).to_le_bytes());
            h.update(p);
        }
        Xof { reader: h.finalize_xof(), buf: [0; XOF_BUF], pos: XOF_BUF }
    }
    #[inline]
    pub fn u64(&mut self) -> u64 {
        if self.pos + 8 > XOF_BUF {
            let mut b = [0u8; 8];
            self.bytes(&mut b);
            return u64::from_le_bytes(b);
        }
        let v = u64::from_le_bytes(self.buf[self.pos..self.pos + 8].try_into().unwrap());
        self.pos += 8;
        v
    }
    pub fn bytes(&mut self, mut out: &mut [u8]) {
        loop {
            let take = out.len().min(XOF_BUF - self.pos);
            out[..take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            out = &mut out[take..];
            if out.is_empty() {
                return;
            }
            if out.len() >= XOF_BUF {
                let whole = out.len() - out.len() % XOF_BUF;
                self.reader.read(&mut out[..whole]);
                out = &mut out[whole..];
                if out.is_empty() {
                    return;
                }
            }
            self.reader.read(&mut self.buf);
            self.pos = 0;
        }
    }
    /// Uniform element of `[0, P)`.
    #[inline]
    pub fn m31(&mut self) -> u32 {
        loop {
            let v = (self.u64() & P as u64) as u32;
            if v != P {
                return v;
            }
        }
    }
    /// Fills `out` with consecutive [`Xof::m31`] draws (the same stream, in bulk).
    pub fn fill_m31(&mut self, out: &mut [u32]) {
        let mut i = 0;
        while i < out.len() {
            let n = ((XOF_BUF - self.pos) / 8).min(out.len() - i);
            if n == 0 {
                out[i] = self.m31();
                i += 1;
                continue;
            }
            let dst = &mut out[i..i + n];
            for (o, w) in dst.iter_mut().zip(self.buf[self.pos..self.pos + 8 * n].chunks_exact(8)) {
                *o = (u64::from_le_bytes(w.try_into().unwrap()) & P as u64) as u32;
            }
            match dst.iter().position(|&v| v == P) {
                None => {
                    self.pos += 8 * n;
                    i += n;
                }
                Some(t) => {
                    // Rejected draw: resume the stream right after it, as `m31` would.
                    self.pos += 8 * (t + 1);
                    out[i + t] = self.m31();
                    i += t + 1;
                }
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
        let mut m = Mat::zeros(r, c);
        x.fill_m31(&mut m.d);
        m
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
        for (a, &b) in self.d.iter_mut().zip(&o.d) {
            *a = fadd(*a, b);
        }
    }
    pub fn sub_assign(&mut self, o: &Mat) {
        assert_eq!((self.r, self.c), (o.r, o.c));
        for (a, &b) in self.d.iter_mut().zip(&o.d) {
            *a = fsub(*a, b);
        }
    }
    /// `self += s * o`.
    pub fn axpy(&mut self, s: u32, o: &Mat) {
        assert_eq!((self.r, self.c), (o.r, o.c));
        for (a, &b) in self.d.iter_mut().zip(&o.d) {
            *a = fred((*a as u64).wrapping_add(mul(s, b)));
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

/// Rows of `a` that share each pass over a tile of `b`.
const MM_ROWS: usize = 4;

/// `a * b` over `M31`.
///
/// Output columns are cut into [`TILE`]-wide strips; within a strip, [`MM_ROWS`] rows of `a` are
/// accumulated together so every loaded element of `b` feeds `MM_ROWS` multiply-adds, three `k`-steps
/// between folds.
pub fn matmul(a: &Mat, b: &Mat) -> Mat {
    assert_eq!(a.c, b.r);
    let mut out = Mat::zeros(a.r, b.c);
    #[cfg(target_arch = "x86_64")]
    if cpu_avx2::get() {
        // SAFETY: the CPU supports AVX2.
        unsafe { avx2::matmul(a, b, &mut out) };
        return out;
    }
    matmul_kernel(a, b, &mut out);
    out
}

#[inline(always)]
fn matmul_kernel(a: &Mat, b: &Mat, out: &mut Mat) {
    for j0 in (0..b.c).step_by(TILE) {
        let jl = TILE.min(b.c - j0);
        let mut i0 = 0;
        while i0 + MM_ROWS <= a.r {
            matmul_block::<MM_ROWS>(a, b, out, i0, j0, jl);
            i0 += MM_ROWS;
        }
        while i0 < a.r {
            matmul_block::<1>(a, b, out, i0, j0, jl);
            i0 += 1;
        }
    }
}

/// Rows `i0..i0 + R` and columns `j0..j0 + jl` of `a * b` into `out`.
#[inline(always)]
fn matmul_block<const R: usize>(a: &Mat, b: &Mat, out: &mut Mat, i0: usize, j0: usize, jl: usize) {
    assert!(jl <= TILE);
    let (kd, n) = (a.c, b.c);
    let arow: [&[u32]; R] = core::array::from_fn(|r| a.row(i0 + r));
    let bcol = |k: usize| &b.d[k * n + j0..k * n + j0 + jl];
    let mut acc = [[0u64; TILE]; R];
    let mut k = 0;
    while k + 3 <= kd {
        let c: [[u32; 3]; R] = core::array::from_fn(|r| [arow[r][k], arow[r][k + 1], arow[r][k + 2]]);
        let (b0, b1, b2) = (bcol(k), bcol(k + 1), bcol(k + 2));
        for j in 0..jl {
            for r in 0..R {
                acc[r][j] = mac(acc[r][j], [mul(c[r][0], b0[j]), mul(c[r][1], b1[j]), mul(c[r][2], b2[j])]);
            }
        }
        k += 3;
    }
    while k < kd {
        let c: [u32; R] = core::array::from_fn(|r| arow[r][k]);
        let b0 = bcol(k);
        for j in 0..jl {
            for r in 0..R {
                acc[r][j] = mac(acc[r][j], [mul(c[r], b0[j])]);
            }
        }
        k += 1;
    }
    for r in 0..R {
        let o = &mut out.d[(i0 + r) * n + j0..(i0 + r) * n + j0 + jl];
        for (o, &s) in o.iter_mut().zip(&acc[r][..jl]) {
            *o = fred(s);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive_dot(a: &[u32], b: &[u32]) -> u32 {
        a.iter().zip(b).fold(0, |s, (&x, &y)| fadd(s, fmul(x, y)))
    }

    fn naive_matmul(a: &Mat, b: &Mat) -> Mat {
        let mut out = Mat::zeros(a.r, b.c);
        for i in 0..a.r {
            for j in 0..b.c {
                out.d[i * b.c + j] = (0..a.c).fold(0, |s, k| fadd(s, fmul(a.at(i, k), b.at(k, j))));
            }
        }
        out
    }

    /// Random matrices, and the worst case for the lazy-reduction bound: every entry `P - 1`.
    fn operands(r: usize, c: usize, x: &mut Xof) -> [Mat; 2] {
        [Mat::rand(r, c, x), Mat { r, c, d: vec![P - 1; r * c] }]
    }

    #[test]
    fn matmul_matches_naive_on_ragged_shapes() {
        let mut x = Xof::new(&[b"field-matmul"]);
        for (r, k, c) in [(1, 1, 1), (3, 2, 5), (4, 3, 256), (5, 7, 257), (9, 10, 513), (8, 64, 300), (2, 0, 3)] {
            for (a, b) in operands(r, k, &mut x).into_iter().zip(operands(k, c, &mut x)) {
                let want = naive_matmul(&a, &b);
                assert_eq!(matmul(&a, &b), want, "{r}x{k} * {k}x{c}");
                // The portable kernel too, whichever one `matmul` dispatched to.
                let mut out = Mat::zeros(r, c);
                matmul_kernel(&a, &b, &mut out);
                assert_eq!(out, want);
            }
        }
    }

    #[test]
    fn dot_and_lincomb_match_naive() {
        let mut x = Xof::new(&[b"field-dot"]);
        for n in [0usize, 1, 2, 3, 23, 24, 25, 49, 300, 5120] {
            for [a, b] in [operands(1, n, &mut x), operands(1, n, &mut x)] {
                assert_eq!(dot(&a.d, &b.d), naive_dot(&a.d, &b.d), "n={n}");
                assert_eq!(dot_kernel(&a.d, &b.d), naive_dot(&a.d, &b.d), "n={n}");
            }
        }
        for terms in 0..8usize {
            for n in [1usize, 255, 256, 600] {
                for worst in [false, true] {
                    let vs: Vec<Mat> = (0..terms)
                        .map(|_| if worst { Mat { r: 1, c: n, d: vec![P - 1; n] } } else { Mat::rand(1, n, &mut x) })
                        .collect();
                    let cs: Vec<u32> = (0..terms).map(|_| if worst { P - 1 } else { x.m31() }).collect();
                    let t: Vec<(u32, &[u32])> = cs.iter().zip(&vs).map(|(&c, v)| (c, &v.d[..])).collect();
                    let mut got = vec![7u32; n];
                    lincomb(&mut got, &t);
                    let mut portable = vec![7u32; n];
                    lincomb_kernel(&mut portable, &t);
                    assert_eq!(portable, got);
                    for j in 0..n {
                        let col: Vec<u32> = vs.iter().map(|v| v.d[j]).collect();
                        assert_eq!(got[j], naive_dot(&cs, &col), "terms={terms} n={n} j={j}");
                    }
                }
            }
        }
    }

    #[test]
    fn field_ops_and_batch_inverse() {
        let mut x = Xof::new(&[b"field-ops"]);
        let edge = [0, 1, 2, P - 2, P - 1];
        for &a in &edge {
            for &b in &edge {
                assert_eq!(fadd(a, b) as u64, (a as u64 + b as u64) % P as u64);
                assert_eq!(fsub(a, b) as u64, (a as u64 + P as u64 - b as u64) % P as u64);
            }
        }
        let mut v: Vec<u32> = (0..100).map(|_| x.m31_nonzero()).collect();
        let want: Vec<u32> = v.iter().map(|&a| finv(a)).collect();
        batch_finv(&mut v);
        assert_eq!(v, want);
        batch_finv(&mut []);
        let mut one = [P - 1];
        batch_finv(&mut one);
        assert_eq!(one, [P - 1]);
    }

    #[test]
    fn buffered_xof_is_the_shake256_stream() {
        let parts: [&[u8]; 2] = [b"kat", b"stream"];
        let mut h = Shake256::default();
        for p in parts {
            h.update(&(p.len() as u64).to_le_bytes());
            h.update(p);
        }
        let mut raw = h.finalize_xof();
        let mut x = Xof::new(&parts);
        // Interleave word reads with odd-sized and multi-block byte reads.
        for len in [8usize, 3, 8, 1000, 8, 544, 5, 8, 8, 2000] {
            let mut want = vec![0u8; len];
            raw.read(&mut want);
            let got = if len == 8 { x.u64().to_le_bytes().to_vec() } else {
                let mut g = vec![0u8; len];
                x.bytes(&mut g);
                g
            };
            assert_eq!(got, want, "len={len}");
        }
    }

    #[test]
    fn fill_m31_is_repeated_m31_including_rejections() {
        let mk = || {
            let mut x = Xof::new(&[b"fill"]);
            // Plant rejected words (low 31 bits all ones) in the buffered block, at its edges too.
            x.bytes(&mut [0u8; 3]);
            for at in [x.pos, x.pos + 8, x.pos + 80, XOF_BUF - 8] {
                x.buf[at..at + 8].copy_from_slice(&(u64::MAX - (1 << 40)).to_le_bytes());
            }
            x
        };
        let (mut a, mut b) = (mk(), mk());
        let mut bulk = vec![0u32; 1000];
        a.fill_m31(&mut bulk);
        let one: Vec<u32> = (0..1000).map(|_| b.m31()).collect();
        assert_eq!(bulk, one);
        assert_eq!(a.u64(), b.u64());
    }
}
