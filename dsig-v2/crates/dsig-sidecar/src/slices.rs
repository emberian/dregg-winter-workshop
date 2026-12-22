//! The prover's passes over slices of scalars: folds, sum-check sums, `eq` tables and linear
//! combinations, each on one thread (callers split the work over [`dsig_field::par`]).
//!
//! A field with eight-lane kernels ([`PrimeField::lanes`]) runs them on whole groups of eight and
//! the scalar code on the rest; both give the same canonical values.

use core::mem::MaybeUninit;

use crate::field::{PrimeField, Scalar};

#[cfg(target_arch = "x86_64")]
use crate::lanes::{Lanes, W};

/// The kernels for `S`, whose memory is then `BASE_SLOTS` elements of four words: a
/// [`crate::field::MontFp`] is its words, a [`crate::field::Ext2`] its two slots in order.
#[cfg(target_arch = "x86_64")]
#[inline]
pub(crate) fn lanes<S: Scalar>() -> Option<&'static Lanes> {
    let k = S::Base::lanes()?;
    assert!(core::mem::size_of::<S>() == S::BASE_SLOTS * core::mem::size_of::<W>());
    Some(k)
}

/// The sums of a kernel's `N` accumulators of eight lanes, as base elements.
#[cfg(target_arch = "x86_64")]
fn add_lanes<B: PrimeField, const N: usize>(out: &[[W; 8]; N]) -> [B; N] {
    core::array::from_fn(|k| {
        // SAFETY: `B` is four words ([`lanes`]) and the kernel stored canonical values.
        let v = unsafe { core::slice::from_raw_parts(out[k].as_ptr().cast::<B>(), 8) };
        v.iter().fold(B::ZERO, |a, &b| a + b)
    })
}

/// `Σ a b` from `Σ a0 b0`, `Σ a1 b1`, `Σ (a0 + a1)(b0 + b1)` over the quadratic extension.
#[cfg(target_arch = "x86_64")]
fn karatsuba<S: Scalar>([a, b, m]: [S::Base; 3]) -> S {
    let i = S::from_base_slots(&[<S::Base as PrimeField>::ZERO, <S::Base as PrimeField>::ONE]);
    S::from_base_slots(&[a, m - a - b]) + (i * i).mul_base(b)
}

/// `dst[i] = src[2i] + r (src[2i + 1] - src[2i])`.
pub fn fold<S: Scalar>(src: &[S], r: S, dst: &mut [MaybeUninit<S>]) {
    let n = dst.len();
    assert!(src.len() == 2 * n);
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        // SAFETY: the lengths above; the kernels exist only where the CPU runs them.
        done = unsafe { (k.fold[S::BASE_SLOTS - 1])(src.as_ptr().cast(), (&raw const r).cast(), dst.as_mut_ptr().cast(), n) };
    }
    for i in done..n {
        let (a, b) = (src[2 * i], src[2 * i + 1]);
        dst[i].write(a + r * (b - a));
    }
}

/// [`fold`] into the first half of `v`, which is truncated to it.
pub fn fold_in_place<S: Scalar>(v: &mut Vec<S>, r: S) {
    let n = v.len() / 2;
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        let p = v.as_mut_ptr();
        // SAFETY: `v` holds `2n` scalars, and the kernel reads each group before it writes below it.
        done = unsafe { (k.fold[S::BASE_SLOTS - 1])(p.cast_const().cast(), (&raw const r).cast(), p.cast(), n) };
    }
    for i in done..n {
        let (a, b) = (v[2 * i], v[2 * i + 1]);
        v[i] = a + r * (b - a);
    }
    v.truncate(n);
}

/// [`fold`] of a base-field table.
pub fn fold_base<S: Scalar>(src: &[S::Base], r: S, dst: &mut [MaybeUninit<S>]) {
    let n = dst.len();
    assert!(src.len() == 2 * n);
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        // SAFETY: as in `fold`.
        done = unsafe { (k.fold_base[S::BASE_SLOTS - 1])(src.as_ptr().cast(), (&raw const r).cast(), dst.as_mut_ptr().cast(), n) };
    }
    for i in done..n {
        let (a, b) = (src[2 * i], src[2 * i + 1]);
        dst[i].write(S::from_base(a) + r.mul_base(b - a));
    }
}

/// `(Σ f0 v0, Σ f1 v1, Σ (2 f1 - f0)(2 v1 - v0))` over the pairs of two tables.
pub fn sums<S: Scalar>(f: &[S], v: &[S]) -> [S; 3] {
    let n = f.len() / 2;
    assert!(v.len() == f.len());
    #[allow(unused_mut)]
    let (mut done, mut head) = (0, [S::ZERO; 3]);
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        let (f, v) = (f.as_ptr().cast(), v.as_ptr().cast());
        // SAFETY: both tables hold `2n` scalars; three accumulators a base slot squared.
        if S::BASE_SLOTS == 1 {
            let mut out = [[[0u64; 4]; 8]; 3];
            done = unsafe { (k.sums[0])(f, v, n, out.as_mut_ptr()) };
            head = add_lanes::<S::Base, 3>(&out).map(S::from_base);
        } else {
            let mut out = [[[0u64; 4]; 8]; 9];
            done = unsafe { (k.sums[1])(f, v, n, out.as_mut_ptr()) };
            let s = add_lanes::<S::Base, 9>(&out);
            head = core::array::from_fn(|j| karatsuba::<S>([s[3 * j], s[3 * j + 1], s[3 * j + 2]]));
        }
    }
    let (mut a0, mut a1, mut a2) = (S::wide_zero(), S::wide_zero(), S::wide_zero());
    for i in done..n {
        let ((f0, f1), (v0, v1)) = ((f[2 * i], f[2 * i + 1]), (v[2 * i], v[2 * i + 1]));
        S::wide_add_prod(&mut a0, f0, v0);
        S::wide_add_prod(&mut a1, f1, v1);
        S::wide_add_prod(&mut a2, f1.double() - f0, v1.double() - v0);
    }
    add3(head, [S::wide_reduce(a0), S::wide_reduce(a1), S::wide_reduce(a2)])
}

/// [`sums`] with a base-field `v`.
pub fn sums_base<S: Scalar>(f: &[S], v: &[S::Base]) -> [S; 3] {
    let n = f.len() / 2;
    assert!(v.len() == f.len());
    #[allow(unused_mut)]
    let (mut done, mut head) = (0, [S::ZERO; 3]);
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        let (f, v) = (f.as_ptr().cast(), v.as_ptr().cast());
        // SAFETY: both tables hold `2n` entries; three accumulators a slot of `f`.
        if S::BASE_SLOTS == 1 {
            let mut out = [[[0u64; 4]; 8]; 3];
            done = unsafe { (k.sums_base[0])(f, v, n, out.as_mut_ptr()) };
            head = add_lanes::<S::Base, 3>(&out).map(S::from_base);
        } else {
            let mut out = [[[0u64; 4]; 8]; 6];
            done = unsafe { (k.sums_base[1])(f, v, n, out.as_mut_ptr()) };
            let s = add_lanes::<S::Base, 6>(&out);
            head = core::array::from_fn(|j| S::from_base_slots(&s[2 * j..2 * j + 2]));
        }
    }
    let (mut a0, mut a1, mut a2) = (S::wide_zero(), S::wide_zero(), S::wide_zero());
    for i in done..n {
        let ((f0, f1), (v0, v1)) = ((f[2 * i], f[2 * i + 1]), (v[2 * i], v[2 * i + 1]));
        S::wide_add_prod_base(&mut a0, f0, v0);
        S::wide_add_prod_base(&mut a1, f1, v1);
        S::wide_add_prod_base(&mut a2, f1.double() - f0, PrimeField::double(v1) - v0);
    }
    add3(head, [S::wide_reduce(a0), S::wide_reduce(a1), S::wide_reduce(a2)])
}

/// The entrywise sum of two triples.
#[inline]
pub fn add3<S: Scalar>(a: [S; 3], b: [S; 3]) -> [S; 3] {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}

/// `dst[i] = x[i] s + y[i] t`.
pub fn lin2<S: Scalar>(x: &[S], s: S, y: &[S], t: S, dst: &mut [MaybeUninit<S>]) {
    let n = dst.len();
    assert!(x.len() == n && y.len() == n);
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        // SAFETY: the lengths above.
        done = unsafe {
            (k.lin2[S::BASE_SLOTS - 1])(
                x.as_ptr().cast(),
                (&raw const s).cast(),
                y.as_ptr().cast(),
                (&raw const t).cast(),
                dst.as_mut_ptr().cast(),
                n,
            )
        };
    }
    for i in done..n {
        dst[i].write(x[i] * s + y[i] * t);
    }
}

/// `dst[i] += x[i] s`.
pub fn axpy<S: Scalar>(x: &[S], s: S, dst: &mut [S]) {
    let n = dst.len();
    assert!(x.len() == n);
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        // SAFETY: the lengths above.
        done = unsafe { (k.axpy[S::BASE_SLOTS - 1])(x.as_ptr().cast(), (&raw const s).cast(), dst.as_mut_ptr().cast(), n) };
    }
    for i in done..n {
        dst[i] += x[i] * s;
    }
}

/// One variable of an `eq` table: `hi[i] = lo[i] r`, `lo[i] -= hi[i]`.
pub fn eq_split<S: Scalar>(lo: &mut [S], hi: &mut [S], r: S) {
    let n = lo.len();
    assert!(hi.len() == n);
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        // SAFETY: the lengths above; two exclusive borrows do not overlap.
        done = unsafe { (k.eq_split[S::BASE_SLOTS - 1])(lo.as_mut_ptr().cast(), hi.as_mut_ptr().cast(), (&raw const r).cast(), n) };
    }
    for (l, h) in lo[done..].iter_mut().zip(&mut hi[done..]) {
        *h = *l * r;
        *l -= *h;
    }
}

/// `dst[i][j] += Σ_c w[c][j] rows[stride c + i]`: two weighted sums of base-field rows.
pub fn combine<S: Scalar>(rows: &[S::Base], stride: usize, w: &[[S; 2]], dst: &mut [[S; 2]]) {
    let n = dst.len();
    assert!(n <= stride && (w.is_empty() || rows.len() >= (w.len() - 1) * stride + n));
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        for (g, w) in w.chunks(32).enumerate() {
            // SAFETY: the rows and lengths above, 32 rows at a time.
            done = unsafe {
                (k.combine)(
                    rows.as_ptr().add(32 * g * stride).cast(),
                    stride,
                    w.len(),
                    w.as_ptr().cast(),
                    2 * S::BASE_SLOTS,
                    dst.as_mut_ptr().cast(),
                    n,
                )
            };
        }
    }
    for (i, d) in dst.iter_mut().enumerate().skip(done) {
        for (j, d) in d.iter_mut().enumerate() {
            let mut acc = S::wide_zero();
            for (c, w) in w.iter().enumerate() {
                S::wide_add_prod_base(&mut acc, w[j], rows[stride * c + i]);
            }
            *d += S::wide_reduce(acc);
        }
    }
}

/// `Σ_i x[i] v[i]`.
pub fn dot_base<S: Scalar>(x: &[S], v: &[S::Base]) -> S {
    let n = x.len();
    assert!(v.len() == n);
    #[allow(unused_mut)]
    let (mut done, mut head) = (0, S::ZERO);
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<S>() {
        let mut out = [[[0u64; 4]; 8]; 2];
        // SAFETY: the lengths above; one accumulator a slot.
        done = unsafe { (k.dot_base[S::BASE_SLOTS - 1])(x.as_ptr().cast(), v.as_ptr().cast(), n, out.as_mut_ptr()) };
        head = S::from_base_slots(&add_lanes::<S::Base, 2>(&out)[..S::BASE_SLOTS]);
    }
    let mut acc = S::wide_zero();
    for (&x, &v) in x[done..].iter().zip(&v[done..]) {
        S::wide_add_prod_base(&mut acc, x, v);
    }
    head + S::wide_reduce(acc)
}

/// `out[i] = pts[i] + s` on the curve `y² = x³ + a2 x² + a4 x` for whole groups of eight affine
/// points, none of them `±s`; how many were done (none without kernels).
#[allow(unused_variables)]
pub fn add_point<B: PrimeField + Scalar<Base = B>>(a2: B, pts: &[[B; 2]], s: (B, B), out: &mut [[B; 2]]) -> usize {
    assert!(pts.len() == out.len());
    #[cfg(target_arch = "x86_64")]
    if let Some(k) = lanes::<B>().filter(|_| pts.len() >= 8) {
        let (n, s) = (pts.len(), [s.0, s.1]);
        let mut pre: Vec<[u64; 40]> = Vec::with_capacity(n / 8);
        let mut acc = [B::default(); 8];
        // SAFETY: the lengths above; `B` is four words, so the arrays are the kernels' types, and
        // the second pass reads the `n / 8` prefixes the first one wrote.
        unsafe {
            let done = (k.add_point.0)(pts.as_ptr().cast(), (&raw const s).cast(), n, pre.as_mut_ptr(), (&raw mut acc).cast());
            assert!(acc.iter().all(|x| !PrimeField::is_zero(*x)), "coset point equals a step multiple");
            B::batch_inverse(&mut acc);
            (k.add_point.1)(
                pts.as_ptr().cast(),
                (&raw const s).cast(),
                (&raw const a2).cast(),
                done,
                pre.as_ptr(),
                (&raw const acc).cast(),
                out.as_mut_ptr().cast(),
            );
            return done;
        }
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Fp25519, Fp25519Ext2, FpBls381Ext2, FpSecp256k1, FpSecp256k1Ext2};
    use dsig_field::rng::XofRng;

    /// Every pass against its definition, at lengths around the groups of eight and past the
    /// accumulators' carry interval, on random entries and on all-`-1` ones (the largest limbs).
    fn check<S: Scalar>() {
        let mut rng = XofRng::from_seed([0x5a; 32]);
        for n in [1usize, 7, 8, 9, 40, 263, 600] {
            for top in [false, true] {
                let neg = <S::Base as PrimeField>::NEG_ONE;
                let mut base = |_| if top { neg } else { <S::Base as PrimeField>::sample_rng(&mut rng) };
                let mut scalar = |i| {
                    let slots: Vec<S::Base> = (0..S::BASE_SLOTS).map(|_| base(i)).collect();
                    S::from_base_slots(&slots)
                };
                let (f, v): (Vec<S>, Vec<S>) = ((0..2 * n).map(&mut scalar).collect(), (0..2 * n).map(&mut scalar).collect());
                let (r, s) = (scalar(0), scalar(0));
                let w: Vec<[S; 2]> = (0..35).map(|_| [scalar(0), scalar(0)]).collect();
                let b: Vec<S::Base> = (0..2 * n).map(&mut base).collect();
                let rows: Vec<S::Base> = (0..35 * n).map(&mut base).collect();
                let run = |f: &dyn Fn(&mut [MaybeUninit<S>])| -> Vec<S> {
                    let mut out = Vec::with_capacity(n);
                    f(&mut out.spare_capacity_mut()[..n]);
                    // SAFETY: the pass wrote every entry.
                    unsafe { out.set_len(n) };
                    out
                };
                let want: Vec<S> = (0..n).map(|i| f[2 * i] + r * (f[2 * i + 1] - f[2 * i])).collect();
                assert_eq!(run(&|d| fold(&f, r, d)), want);
                let mut g = f.clone();
                fold_in_place(&mut g, r);
                assert_eq!(g, want);
                let want: Vec<S> = (0..n).map(|i| S::from_base(b[2 * i]) + r.mul_base(b[2 * i + 1] - b[2 * i])).collect();
                assert_eq!(run(&|d| fold_base(&b, r, d)), want);
                let sum = |v: &dyn Fn(usize) -> S| {
                    (0..n).fold([S::ZERO; 3], |acc, i| {
                        let (f0, f1, v0, v1) = (f[2 * i], f[2 * i + 1], v(2 * i), v(2 * i + 1));
                        add3(acc, [f0 * v0, f1 * v1, (f1.double() - f0) * (v1.double() - v0)])
                    })
                };
                assert_eq!(sums(&f, &v), sum(&|i| v[i]));
                assert_eq!(sums_base(&f, &b), sum(&|i| S::from_base(b[i])));
                let want: Vec<S> = (0..n).map(|i| f[i] * r + v[i] * s).collect();
                assert_eq!(run(&|d| lin2(&f[..n], r, &v[..n], s, d)), want);
                let mut g = f[..n].to_vec();
                axpy(&v[..n], s, &mut g);
                assert_eq!(g, (0..n).map(|i| f[i] + v[i] * s).collect::<Vec<_>>());
                let (mut lo, mut hi) = (f[..n].to_vec(), vec![S::ZERO; n]);
                eq_split(&mut lo, &mut hi, r);
                assert_eq!(hi, (0..n).map(|i| f[i] * r).collect::<Vec<_>>());
                assert_eq!(lo, (0..n).map(|i| f[i] - f[i] * r).collect::<Vec<_>>());
                let mut d: Vec<[S; 2]> = f[..n].iter().zip(&v).map(|(&a, &b)| [a, b]).collect();
                combine(&rows, n, &w, &mut d);
                for (i, d) in d.iter().enumerate() {
                    for j in 0..2 {
                        let start = if j == 0 { f[i] } else { v[i] };
                        assert_eq!(d[j], (0..w.len()).fold(start, |a, c| a + w[c][j].mul_base(rows[n * c + i])));
                    }
                }
                assert_eq!(dot_base(&f, &b), (0..2 * n).fold(S::ZERO, |a, i| a + f[i].mul_base(b[i])));
            }
        }
    }

    #[test]
    fn slice_passes_are_their_definitions() {
        check::<Fp25519>();
        check::<Fp25519Ext2>();
        check::<FpSecp256k1>();
        check::<FpSecp256k1Ext2>();
        check::<FpBls381Ext2>();
    }
}
