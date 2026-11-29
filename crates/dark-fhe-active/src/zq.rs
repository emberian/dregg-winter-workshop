// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Arithmetic modulo `Q5` on row-major matrices, and the labelled streams every party derives its
//! randomness from.

pub use dark_pouw::bonsai_ternary_pouw::{D_LWE5, H5, Q5};
use dark_pouw::par::par_chunks_mut;
use dark_pouw::xof::{ds, Digest, FieldStream, Ts};

#[inline(always)]
pub fn add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q5 { s - Q5 } else { s }
}

#[inline(always)]
pub fn sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + Q5 - b }
}

#[inline(always)]
pub fn neg(a: u64) -> u64 {
    if a == 0 { 0 } else { Q5 - a }
}

#[inline(always)]
pub fn mul(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % Q5 as u128) as u64
}

#[inline(always)]
pub fn from_i64(v: i64) -> u64 {
    v.rem_euclid(Q5 as i64) as u64
}

#[inline(always)]
pub fn from_i128(v: i128) -> u64 {
    v.rem_euclid(Q5 as i128) as u64
}

/// Representative in `(-Q5 / 2, Q5 / 2]`.
#[inline(always)]
pub fn center(v: u64) -> i64 {
    if v > H5 { v as i64 - Q5 as i64 } else { v as i64 }
}

pub fn add_vec(a: &[u64], b: &[u64]) -> Vec<u64> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| add(x, y)).collect()
}

pub fn sub_vec(a: &[u64], b: &[u64]) -> Vec<u64> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| sub(x, y)).collect()
}

/// A stream bound to `seed`, a label and a list of context words.
pub fn stream(seed: &Digest, label: &[u8], ctx: &[u64]) -> FieldStream {
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(seed).absorb_u64(label.len() as u64).absorb(label).absorb_u64(ctx.len() as u64);
    for &c in ctx {
        h.absorb_u64(c);
    }
    h.reader()
}

/// `len` uniform residues, row `r` of `row_len` entries from its own stream (so rows expand in parallel).
pub fn uniform_rows(seed: &Digest, label: &[u8], ctx: &[u64], rows: usize, row_len: usize) -> Vec<u64> {
    let mut out = vec![0u64; rows * row_len];
    par_chunks_mut(&mut out, row_len.max(1), |r, row| {
        let mut c = ctx.to_vec();
        c.push(r as u64);
        let mut st = stream(seed, label, &c);
        for v in row {
            *v = st.next_below(Q5);
        }
    });
    out
}

pub fn digest_u64(label: &[u8], ctx: &[u64], data: &[u64]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb_u64(label.len() as u64).absorb(label).absorb_u64(ctx.len() as u64);
    for &c in ctx {
        h.absorb_u64(c);
    }
    h.absorb_u64(data.len() as u64);
    let mut buf = Vec::with_capacity(8 * 4096);
    for chunk in data.chunks(4096) {
        buf.clear();
        for &v in chunk {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        h.absorb(&buf);
    }
    h.digest()
}

/// `a (rows x inner) * b (inner x cols) mod Q5`. Unreduced `u128` accumulation: `inner * Q5^2 < 2^128`.
pub fn matmul(a: &[u64], rows: usize, inner: usize, b: &[u64], cols: usize) -> Vec<u64> {
    assert_eq!(a.len(), rows * inner);
    assert_eq!(b.len(), inner * cols);
    assert!(inner < (1 << 40));
    let mut out = vec![0u64; rows * cols];
    par_chunks_mut(&mut out, cols.max(1), |i, row| {
        let mut acc = vec![0u128; cols];
        for l in 0..inner {
            let av = a[i * inner + l] as u128;
            if av == 0 {
                continue;
            }
            for (x, &bv) in acc.iter_mut().zip(&b[l * cols..(l + 1) * cols]) {
                *x += av * bv as u128;
            }
        }
        for (dst, x) in row.iter_mut().zip(acc) {
            *dst = (x % Q5 as u128) as u64;
        }
    });
    out
}

/// `a (rows x inner, residues) * s (inner x cols, small signed) mod Q5`, with `a` taken centered.
pub fn matmul_small_right<T: Copy + Into<i64> + Sync>(a: &[u64], rows: usize, inner: usize, s: &[T], cols: usize) -> Vec<u64> {
    assert_eq!(a.len(), rows * inner);
    assert_eq!(s.len(), inner * cols);
    let mut out = vec![0u64; rows * cols];
    par_chunks_mut(&mut out, cols.max(1), |i, row| {
        let mut acc = vec![0i128; cols];
        for l in 0..inner {
            let av = center(a[i * inner + l]) as i128;
            for (x, &sv) in acc.iter_mut().zip(&s[l * cols..(l + 1) * cols]) {
                let sv: i64 = sv.into();
                if sv != 0 {
                    *x += av * sv as i128;
                }
            }
        }
        for (dst, x) in row.iter_mut().zip(acc) {
            *dst = from_i128(x);
        }
    });
    out
}

/// `s (rows x inner, small signed) * b (inner x cols, residues) mod Q5`.
pub fn matmul_small_left<T: Copy + Into<i64> + Sync>(s: &[T], rows: usize, inner: usize, b: &[u64], cols: usize) -> Vec<u64> {
    assert_eq!(s.len(), rows * inner);
    assert_eq!(b.len(), inner * cols);
    let mut out = vec![0u64; rows * cols];
    par_chunks_mut(&mut out, cols.max(1), |i, row| {
        let mut acc = vec![0i128; cols];
        for l in 0..inner {
            let sv: i64 = s[i * inner + l].into();
            if sv == 0 {
                continue;
            }
            for (x, &bv) in acc.iter_mut().zip(&b[l * cols..(l + 1) * cols]) {
                *x += sv as i128 * bv as i128;
            }
        }
        for (dst, x) in row.iter_mut().zip(acc) {
            *dst = from_i128(x);
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matmul_variants_agree_with_schoolbook() {
        let seed = [7u8; 32];
        let (r, l, c) = (3, 5, 4);
        let a = uniform_rows(&seed, b"a", &[], r, l);
        let b = uniform_rows(&seed, b"b", &[], l, c);
        let m = matmul(&a, r, l, &b, c);
        for i in 0..r {
            for j in 0..c {
                let want = (0..l).fold(0u64, |s, x| add(s, mul(a[i * l + x], b[x * c + j])));
                assert_eq!(m[i * c + j], want);
            }
        }
        let small: Vec<i8> = (0..l * c).map(|i| (i % 3) as i8 - 1).collect();
        let small_res: Vec<u64> = small.iter().map(|&v| from_i64(v as i64)).collect();
        assert_eq!(matmul_small_right(&a, r, l, &small, c), matmul(&a, r, l, &small_res, c));
        let small_l: Vec<i8> = (0..r * l).map(|i| (i % 5) as i8 - 2).collect();
        let small_l_res: Vec<u64> = small_l.iter().map(|&v| from_i64(v as i64)).collect();
        assert_eq!(matmul_small_left(&small_l, r, l, &b, c), matmul(&small_l_res, r, l, &b, c));
        assert_eq!(center(from_i64(-5)), -5);
        assert_eq!(center(H5), H5 as i64);
        assert_eq!(center(H5 + 1), -(H5 as i64));
    }
}
