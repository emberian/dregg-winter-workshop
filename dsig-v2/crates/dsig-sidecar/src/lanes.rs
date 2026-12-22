//! Eight-lane arithmetic modulo `p = 2^K - E` on AVX-512 IFMA, over slices of elements held as
//! their values in four 64-bit words ([`crate::field::Form::Value`]: `2^255 - 19` and secp256k1's
//! prime).
//!
//! The words are split into five 52-bit limbs, a product's ten columns are summed without carries
//! (`vpmadd52luq`, `vpmadd52huq`), and one reduction serves a whole sum of products:
//! `2^260 = C = E 2^(260 - K)` folds the high columns, then `2^K = E` the bits left above `K`.
//! Every kernel stores canonical values, so its output words are those of the scalar field code.
//!
//! **Bounds.** An operand of a product has limbs below `2^52` (a value below `2^260`), so one
//! product adds at most `10 · 2^52` to a column. [`reduce`] takes columns below `2^60`;
//! accumulators that take more than sixteen products are carried ([`settle`]) every 32.
//!
//! A kernel works on whole groups of eight and returns how many entries it did; its caller
//! ([`crate::domain`]) finishes the rest with the scalar code. `X` is the number of base slots of a
//! scalar: 1 for the field itself, 2 for its quadratic extension `c0 + c1 i`, `i^2 = NR`.

use core::arch::x86_64::*;

/// An element: its value, little-endian words.
pub type W = [u64; 4];

/// `p = 2^K - E` and the extension's non-residue.
trait Prime {
    const K: u32;
    const E: u64;
    const NR: i64;
    /// `2^260 mod p`.
    const C: u64 = Self::E << (260 - Self::K);
    /// Bits of the top limb.
    const TOP: u32 = Self::K - 208;
    /// `2p` with `2^52` borrowed into every limb from the one above: at least any canonical
    /// element's limbs, limb by limb.
    const BIAS: [u64; 5] = [
        (2 << 52) - 2 * Self::E,
        (2 << 52) - 2,
        (2 << 52) - 2,
        (2 << 52) - 2,
        (2 << Self::TOP) - 2,
    ];
}

struct P25519;
impl Prime for P25519 {
    const K: u32 = 255;
    const E: u64 = 19;
    const NR: i64 = 2;
}

struct PSecp256k1;
impl Prime for PSecp256k1 {
    const K: u32 = 256;
    const E: u64 = (1 << 32) + 977;
    const NR: i64 = -1;
}

const M52: u64 = (1 << 52) - 1;

type V = [__m512i; 5];
type Acc = [__m512i; 10];

/// The kernels of one prime; pairs are indexed by `X - 1`.
///
/// Every function requires AVX-512 F and IFMA (checked by [`kernels`]), pointers to initialized
/// elements at every index it reads, and writable ones where it writes.
pub struct Lanes {
    /// `(src, r, dst, n)`: `dst[i] = src[2i] + r (src[2i + 1] - src[2i])`, ascending, so `dst` may
    /// be `src`.
    pub fold: [unsafe fn(*const W, *const W, *mut W, usize) -> usize; 2],
    /// [`Self::fold`] of base-field pairs by a scalar.
    pub fold_base: [unsafe fn(*const W, *const W, *mut W, usize) -> usize; 2],
    /// `(f, v, n, out)`: the sums over `n` pairs of `f0 v0`, `f1 v1`, `(2 f1 - f0)(2 v1 - v0)`, each
    /// as eight lanes to add; at `X = 2` each product as `a0 b0`, `a1 b1`, `(a0 + a1)(b0 + b1)`.
    pub sums: [unsafe fn(*const W, *const W, usize, *mut [W; 8]) -> usize; 2],
    /// [`Self::sums`] with a base-field `v`: at `X = 2` each product as `a0 b`, `a1 b`.
    pub sums_base: [unsafe fn(*const W, *const W, usize, *mut [W; 8]) -> usize; 2],
    /// `(x, s, y, t, dst, n)`: `dst[i] = x[i] s + y[i] t`.
    pub lin2: [unsafe fn(*const W, *const W, *const W, *const W, *mut W, usize) -> usize; 2],
    /// `(x, s, dst, n)`: `dst[i] += x[i] s`.
    pub axpy: [unsafe fn(*const W, *const W, *mut W, usize) -> usize; 2],
    /// `(lo, hi, r, n)`: `hi[i] = lo[i] r`, `lo[i] -= hi[i]`.
    pub eq_split: [unsafe fn(*mut W, *mut W, *const W, usize) -> usize; 2],
    /// `(rows, stride, m, w, k, dst, n)`: `dst[k i + j] += Σ_(c < m) w[k c + j] rows[stride c + i]`
    /// for `j < k`, `i < n`; `m <= 32`.
    pub combine: unsafe fn(*const W, usize, usize, *const W, usize, *mut W, usize) -> usize,
    /// `(x, v, n, out)`: `Σ_i x[i] v[i]` of scalars `x` and base-field `v`, a slot as eight lanes.
    pub dot_base: [unsafe fn(*const W, *const W, usize, *mut [W; 8]) -> usize; 2],
    /// `(pts, sx, n, pre, acc)`, then `(pts, s, a2, n, pre, inv, out)`: the affine points
    /// `pts[i] + s` ([`add_prefix`], [`add_finish`]).
    pub add_point: (
        unsafe fn(*const [W; 2], *const W, usize, *mut [u64; 40], *mut [W; 8]) -> usize,
        unsafe fn(*const [W; 2], *const [W; 2], *const W, usize, *const [u64; 40], *const [W; 8], *mut [W; 2]),
    ),
    /// One radix-`2^R` step of the encoding above the lowest three layers ([`upper`]), `R - 1`
    /// the index: `(src, dst, h, i0, i1, tw)`.
    pub upper: [unsafe fn(*const W, *mut W, usize, usize, usize, &[[W; 2]]); 3],
    /// The lowest three layers ([`bottom`]): `(buf, slots, g0, g1, tw)`.
    pub bottom: unsafe fn(*mut W, usize, usize, usize, &[[*const W; 2]; 3]),
}

macro_rules! lanes {
    ($p:ty) => {
        Lanes {
            fold: [fold::<$p, 1>, fold::<$p, 2>],
            fold_base: [fold::<$p, 1>, fold_base::<$p>],
            sums: [sums::<$p>, sums_ext::<$p>],
            sums_base: [sums::<$p>, sums_ext_base::<$p>],
            lin2: [lin2::<$p, 1>, lin2::<$p, 2>],
            axpy: [axpy::<$p, 1>, axpy::<$p, 2>],
            eq_split: [eq_split::<$p, 1>, eq_split::<$p, 2>],
            combine: combine::<$p>,
            dot_base: [dot_base::<$p, 1>, dot_base::<$p, 2>],
            add_point: (add_prefix::<$p>, add_finish::<$p>),
            upper: [upper::<$p, 1, 2>, upper::<$p, 2, 4>, upper::<$p, 3, 8>],
            bottom: bottom::<$p>,
        }
    };
}

static LANES_25519: Lanes = lanes!(P25519);
static LANES_SECP256K1: Lanes = lanes!(PSecp256k1);

/// The kernels for the four-word modulus `p`, when they have it and the CPU has AVX-512 IFMA.
pub fn kernels(p: &[u64]) -> Option<&'static Lanes> {
    static HAS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let has = *HAS.get_or_init(|| is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512ifma"));
    let value = |e: u64, top: u64| p == [0u64.wrapping_sub(e), u64::MAX, u64::MAX, top];
    if !has {
        None
    } else if value(P25519::E, u64::MAX >> 1) {
        Some(&LANES_25519)
    } else if value(PSecp256k1::E, u64::MAX) {
        Some(&LANES_SECP256K1)
    } else {
        None
    }
}

// ------------------------------------------------------------------------------------------------
// Limbs
// ------------------------------------------------------------------------------------------------

#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn c(x: u64) -> __m512i {
    _mm512_set1_epi64(x as i64)
}

/// The five limbs of four words.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn split(w: [__m512i; 4]) -> V {
    let m = c(M52);
    // `m & (x | y)`
    const T: i32 = 0xe0;
    [
        _mm512_and_si512(w[0], m),
        _mm512_ternarylogic_epi64::<T>(m, _mm512_srli_epi64::<52>(w[0]), _mm512_slli_epi64::<12>(w[1])),
        _mm512_ternarylogic_epi64::<T>(m, _mm512_srli_epi64::<40>(w[1]), _mm512_slli_epi64::<24>(w[2])),
        _mm512_ternarylogic_epi64::<T>(m, _mm512_srli_epi64::<28>(w[2]), _mm512_slli_epi64::<36>(w[3])),
        _mm512_srli_epi64::<16>(w[3]),
    ]
}

/// The elements at `p, p + step, ..`, one a lane.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn load(p: *const W, step: usize) -> V {
    // SAFETY: the caller's eight elements are initialized.
    unsafe {
        let two = |i: usize| {
            _mm512_inserti64x4::<1>(
                _mm512_castsi256_si512(_mm256_loadu_si256(p.add(i * step).cast())),
                _mm256_loadu_si256(p.add((i + 4) * step).cast()),
            )
        };
        let (a, b, x, d) = (two(0), two(1), two(2), two(3));
        let (t0, t1) = (_mm512_unpacklo_epi64(a, b), _mm512_unpackhi_epi64(a, b));
        let (t2, t3) = (_mm512_unpacklo_epi64(x, d), _mm512_unpackhi_epi64(x, d));
        let lo = _mm512_setr_epi64(0, 1, 8, 9, 4, 5, 12, 13);
        let hi = _mm512_setr_epi64(2, 3, 10, 11, 6, 7, 14, 15);
        split([
            _mm512_permutex2var_epi64(t0, lo, t2),
            _mm512_permutex2var_epi64(t1, lo, t3),
            _mm512_permutex2var_epi64(t0, hi, t2),
            _mm512_permutex2var_epi64(t1, hi, t3),
        ])
    }
}

/// Store the lanes of canonical limbs at `p, p + step, ..`.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn store(p: *mut W, step: usize, v: V) {
    let w0 = _mm512_or_si512(v[0], _mm512_slli_epi64::<52>(v[1]));
    let w1 = _mm512_or_si512(_mm512_srli_epi64::<12>(v[1]), _mm512_slli_epi64::<40>(v[2]));
    let w2 = _mm512_or_si512(_mm512_srli_epi64::<24>(v[2]), _mm512_slli_epi64::<28>(v[3]));
    let w3 = _mm512_or_si512(_mm512_srli_epi64::<36>(v[3]), _mm512_slli_epi64::<16>(v[4]));
    let (u0, u1) = (_mm512_unpacklo_epi64(w0, w1), _mm512_unpackhi_epi64(w0, w1));
    let (u2, u3) = (_mm512_unpacklo_epi64(w2, w3), _mm512_unpackhi_epi64(w2, w3));
    let lo = _mm512_setr_epi64(0, 1, 8, 9, 4, 5, 12, 13);
    let hi = _mm512_setr_epi64(2, 3, 10, 11, 6, 7, 14, 15);
    let rows = [
        _mm512_permutex2var_epi64(u0, lo, u2),
        _mm512_permutex2var_epi64(u1, lo, u3),
        _mm512_permutex2var_epi64(u0, hi, u2),
        _mm512_permutex2var_epi64(u1, hi, u3),
    ];
    for (i, r) in rows.into_iter().enumerate() {
        // SAFETY: the caller's eight elements are writable.
        unsafe {
            _mm256_storeu_si256(p.add(i * step).cast(), _mm512_castsi512_si256(r));
            _mm256_storeu_si256(p.add((i + 4) * step).cast(), _mm512_extracti64x4_epi64::<1>(r));
        }
    }
}

/// One element in every lane.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn splat(w: &W) -> V {
    [
        c(w[0] & M52),
        c((w[0] >> 52 | w[1] << 12) & M52),
        c((w[1] >> 40 | w[2] << 24) & M52),
        c((w[2] >> 28 | w[3] << 36) & M52),
        c(w[3] >> 16),
    ]
}

/// `NR w`, below `2^260`, in every lane.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn splat_nr<P: Prime>(w: &W) -> V {
    let x = splat(w);
    let z = _mm512_setzero_si512();
    match P::NR {
        2 => add::<P>(&x, &x),
        -1 => sub::<P>(&[z; 5], &x),
        _ => unreachable!("a non-residue without a kernel"),
    }
}

/// Carry limbs below `2^63` up to a top limb that keeps the rest.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn carry(mut r: V) -> V {
    let m = c(M52);
    for i in 0..4 {
        r[i + 1] = _mm512_add_epi64(r[i + 1], _mm512_srli_epi64::<52>(r[i]));
        r[i] = _mm512_and_si512(r[i], m);
    }
    r
}

/// `a + b`, below `2^260` for canonical operands.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn add<P: Prime>(a: &V, b: &V) -> V {
    let mut r = *a;
    for i in 0..5 {
        r[i] = _mm512_add_epi64(a[i], b[i]);
    }
    carry(r)
}

/// `a - b + 2p`, for canonical `b`.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn sub<P: Prime>(a: &V, b: &V) -> V {
    let mut r = *a;
    for i in 0..5 {
        r[i] = _mm512_sub_epi64(_mm512_add_epi64(a[i], c(P::BIAS[i])), b[i]);
    }
    carry(r)
}

/// `2b - a + 2p`: the line through `a` at 0 and `b` at 1, at 2.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn at_two<P: Prime>(a: &V, b: &V) -> V {
    let mut r = *a;
    for i in 0..5 {
        r[i] = _mm512_sub_epi64(_mm512_add_epi64(_mm512_slli_epi64::<1>(b[i]), c(P::BIAS[i])), a[i]);
    }
    carry(r)
}

/// `z += a b`.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn mul_acc(z: &mut Acc, a: &V, b: &V) {
    for i in 0..5 {
        for j in 0..5 {
            z[i + j] = _mm512_madd52lo_epu64(z[i + j], a[i], b[j]);
            z[i + j + 1] = _mm512_madd52hi_epu64(z[i + j + 1], a[i], b[j]);
        }
    }
}

/// The columns of `a` alone.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn columns(a: &V) -> Acc {
    let z = _mm512_setzero_si512();
    [a[0], a[1], a[2], a[3], a[4], z, z, z, z, z]
}

#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn zero() -> Acc {
    [_mm512_setzero_si512(); 10]
}

/// Carry an accumulator's columns so that it takes 32 more products: every column but the last
/// below `2^52`, the last below `2^52` for sums of fewer than `2^40` products.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn settle(z: &mut Acc) {
    let m = c(M52);
    for i in 0..9 {
        z[i + 1] = _mm512_add_epi64(z[i + 1], _mm512_srli_epi64::<52>(z[i]));
        z[i] = _mm512_and_si512(z[i], m);
    }
}

/// Limbs of `z mod p` below `2^K + 2^86`, the lowest two not carried, for columns below `2^60`:
/// the high columns' carried limbs times `C` (the carry out of them is below `2^8`, so the sixth
/// column stays below `2^46`), then the bits above `K` (below `2^51`) times `E`.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn reduce<P: Prime>(z: &Acc) -> V {
    let (m, k) = (c(M52), c(P::C));
    let mut h = [_mm512_setzero_si512(); 6];
    for i in 0..5 {
        let t = _mm512_add_epi64(z[5 + i], h[i]);
        h[i] = _mm512_and_si512(t, m);
        h[i + 1] = _mm512_srli_epi64::<52>(t);
    }
    let mut r = [z[0], z[1], z[2], z[3], z[4], _mm512_setzero_si512()];
    for i in 0..5 {
        r[i] = _mm512_madd52lo_epu64(r[i], h[i], k);
        r[i + 1] = _mm512_madd52hi_epu64(r[i + 1], h[i], k);
    }
    r[5] = _mm512_madd52lo_epu64(r[5], h[5], k);
    let mut v = carry([r[0], r[1], r[2], r[3], r[4]]);
    let top = _mm512_add_epi64(
        _mm512_srl_epi64(v[4], _mm_cvtsi64_si128(P::TOP as i64)),
        _mm512_sll_epi64(r[5], _mm_cvtsi64_si128((260 - P::K) as i64)),
    );
    v[4] = _mm512_and_si512(v[4], c((1 << P::TOP) - 1));
    v[0] = _mm512_madd52lo_epu64(v[0], top, c(P::E));
    v[1] = _mm512_madd52hi_epu64(v[1], top, c(P::E));
    v
}

/// The canonical value of [`reduce`]'s limbs: `v < 2p` is at least `p` exactly when `v + E`
/// reaches `2^K`, and then `v - p = v + E - 2^K`.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn canon<P: Prime>(mut v: V) -> V {
    let mut q = c(P::E);
    for x in &v[..4] {
        q = _mm512_srli_epi64::<52>(_mm512_add_epi64(q, *x));
    }
    q = _mm512_srl_epi64(_mm512_add_epi64(q, v[4]), _mm_cvtsi64_si128(P::TOP as i64));
    v[0] = _mm512_madd52lo_epu64(v[0], q, c(P::E));
    v = carry(v);
    v[4] = _mm512_and_si512(v[4], c((1 << P::TOP) - 1));
    v
}

#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn finish<P: Prime>(z: &Acc) -> V {
    canon::<P>(reduce::<P>(z))
}

// ------------------------------------------------------------------------------------------------
// Tables
// ------------------------------------------------------------------------------------------------

/// A scalar in every lane: its slots, and `NR` times its second slot.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn splat_scalar<P: Prime, const X: usize>(r: *const W) -> [V; 3] {
    // SAFETY: `r` holds `X` elements.
    unsafe {
        let r0 = splat(&*r);
        if X == 1 { [r0, r0, r0] } else { [r0, splat(&*r.add(1)), splat_nr::<P>(&*r.add(1))] }
    }
}

/// `z += a s` slot by slot, `s` from [`splat_scalar`].
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn mul_scalar<const X: usize>(z: &mut [Acc; X], a: &[V; X], s: &[V; 3]) {
    mul_acc(&mut z[0], &a[0], &s[0]);
    if X == 2 {
        mul_acc(&mut z[0], &a[1], &s[2]);
        mul_acc(&mut z[1], &a[0], &s[1]);
        mul_acc(&mut z[1], &a[1], &s[0]);
    }
}

/// The slots of the eight scalars at `p, p + step, ..` (steps in scalars).
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn load_scalar<const X: usize>(p: *const W, step: usize) -> [V; X] {
    let mut out = [[_mm512_setzero_si512(); 5]; X];
    for (s, o) in out.iter_mut().enumerate() {
        // SAFETY: the caller's eight scalars are initialized.
        *o = unsafe { load(p.add(s), step * X) };
    }
    out
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn fold<P: Prime, const X: usize>(src: *const W, r: *const W, dst: *mut W, n: usize) -> usize {
    // SAFETY: `src` holds `2n` scalars, `dst` `n`; group `i` is read before `dst[i ..]` is written.
    unsafe {
        let r = splat_scalar::<P, X>(r);
        let n = n / 8 * 8;
        for i in (0..n).step_by(8) {
            let a = load_scalar::<X>(src.add(2 * i * X), 2);
            let b = load_scalar::<X>(src.add((2 * i + 1) * X), 2);
            let mut z = [zero(); X];
            let mut d = a;
            for s in 0..X {
                z[s] = columns(&a[s]);
                d[s] = sub::<P>(&b[s], &a[s]);
            }
            mul_scalar(&mut z, &d, &r);
            for (s, z) in z.iter().enumerate() {
                store(dst.add(i * X + s), X, finish::<P>(z));
            }
        }
        n
    }
}

/// `dst[i] = src[2i] + r (src[2i + 1] - src[2i])` for base-field `src` and `r` in the extension.
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn fold_base<P: Prime>(src: *const W, r: *const W, dst: *mut W, n: usize) -> usize {
    // SAFETY: `src` holds `2n` elements, `dst` `2n`.
    unsafe {
        let (r0, r1) = (splat(&*r), splat(&*r.add(1)));
        let n = n / 8 * 8;
        for i in (0..n).step_by(8) {
            let a = load(src.add(2 * i), 2);
            let d = sub::<P>(&load(src.add(2 * i + 1), 2), &a);
            let (mut z0, mut z1) = (columns(&a), zero());
            mul_acc(&mut z0, &d, &r0);
            mul_acc(&mut z1, &d, &r1);
            store(dst.add(2 * i), 2, finish::<P>(&z0));
            store(dst.add(2 * i + 1), 2, finish::<P>(&z1));
        }
        n
    }
}

/// Products per accumulator between two [`settle`]s.
const SETTLE: usize = 32;

/// Write each accumulator's lanes.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn write_sums<P: Prime>(acc: &mut [Acc], out: *mut [W; 8]) {
    for (k, z) in acc.iter_mut().enumerate() {
        settle(z);
        // SAFETY: `out` holds one entry per accumulator.
        unsafe { store(out.add(k).cast(), 1, finish::<P>(z)) };
    }
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn sums<P: Prime>(f: *const W, v: *const W, n: usize, out: *mut [W; 8]) -> usize {
    // SAFETY: `f` and `v` hold `2n` elements, `out` three entries.
    unsafe {
        let n = n / 8 * 8;
        let mut z = [zero(); 3];
        for i in (0..n).step_by(8) {
            let (f0, f1) = (load(f.add(2 * i), 2), load(f.add(2 * i + 1), 2));
            let (v0, v1) = (load(v.add(2 * i), 2), load(v.add(2 * i + 1), 2));
            mul_acc(&mut z[0], &f0, &v0);
            mul_acc(&mut z[1], &f1, &v1);
            mul_acc(&mut z[2], &at_two::<P>(&f0, &f1), &at_two::<P>(&v0, &v1));
            if (i / 8) % SETTLE == SETTLE - 1 {
                z.iter_mut().for_each(|z| settle(z));
            }
        }
        write_sums::<P>(&mut z, out);
        n
    }
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn sums_ext<P: Prime>(f: *const W, v: *const W, n: usize, out: *mut [W; 8]) -> usize {
    // SAFETY: `f` and `v` hold `2n` extension elements, `out` nine entries.
    unsafe {
        let n = n / 8 * 8;
        let mut z = [zero(); 9];
        for i in (0..n).step_by(8) {
            let (f0, f1) = (load_scalar::<2>(f.add(4 * i), 2), load_scalar::<2>(f.add(4 * i + 2), 2));
            let (v0, v1) = (load_scalar::<2>(v.add(4 * i), 2), load_scalar::<2>(v.add(4 * i + 2), 2));
            let f2 = [at_two::<P>(&f0[0], &f1[0]), at_two::<P>(&f0[1], &f1[1])];
            let v2 = [at_two::<P>(&v0[0], &v1[0]), at_two::<P>(&v0[1], &v1[1])];
            for (k, (a, b)) in [(&f0, &v0), (&f1, &v1), (&f2, &v2)].into_iter().enumerate() {
                mul_acc(&mut z[3 * k], &a[0], &b[0]);
                mul_acc(&mut z[3 * k + 1], &a[1], &b[1]);
                mul_acc(&mut z[3 * k + 2], &add::<P>(&a[0], &a[1]), &add::<P>(&b[0], &b[1]));
            }
            if (i / 8) % SETTLE == SETTLE - 1 {
                z.iter_mut().for_each(|z| settle(z));
            }
        }
        write_sums::<P>(&mut z, out);
        n
    }
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn sums_ext_base<P: Prime>(f: *const W, v: *const W, n: usize, out: *mut [W; 8]) -> usize {
    // SAFETY: `f` holds `2n` extension elements, `v` `2n` base elements, `out` six entries.
    unsafe {
        let n = n / 8 * 8;
        let mut z = [zero(); 6];
        for i in (0..n).step_by(8) {
            let (v0, v1) = (load(v.add(2 * i), 2), load(v.add(2 * i + 1), 2));
            let v2 = at_two::<P>(&v0, &v1);
            for s in 0..2 {
                let (f0, f1) = (load(f.add(4 * i + s), 4), load(f.add(4 * i + 2 + s), 4));
                mul_acc(&mut z[s], &f0, &v0);
                mul_acc(&mut z[2 + s], &f1, &v1);
                mul_acc(&mut z[4 + s], &at_two::<P>(&f0, &f1), &v2);
            }
            if (i / 8) % SETTLE == SETTLE - 1 {
                z.iter_mut().for_each(|z| settle(z));
            }
        }
        write_sums::<P>(&mut z, out);
        n
    }
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn lin2<P: Prime, const X: usize>(x: *const W, s: *const W, y: *const W, t: *const W, dst: *mut W, n: usize) -> usize {
    // SAFETY: `x`, `y` and `dst` hold `n` scalars.
    unsafe {
        let (s, t) = (splat_scalar::<P, X>(s), splat_scalar::<P, X>(t));
        let n = n / 8 * 8;
        for i in (0..n).step_by(8) {
            let mut z = [zero(); X];
            mul_scalar(&mut z, &load_scalar::<X>(x.add(i * X), 1), &s);
            mul_scalar(&mut z, &load_scalar::<X>(y.add(i * X), 1), &t);
            for (k, z) in z.iter().enumerate() {
                store(dst.add(i * X + k), X, finish::<P>(z));
            }
        }
        n
    }
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn axpy<P: Prime, const X: usize>(x: *const W, s: *const W, dst: *mut W, n: usize) -> usize {
    // SAFETY: `x` and `dst` hold `n` scalars.
    unsafe {
        let s = splat_scalar::<P, X>(s);
        let n = n / 8 * 8;
        for i in (0..n).step_by(8) {
            let old = load_scalar::<X>(dst.add(i * X), 1);
            let mut z = [zero(); X];
            for k in 0..X {
                z[k] = columns(&old[k]);
            }
            mul_scalar(&mut z, &load_scalar::<X>(x.add(i * X), 1), &s);
            for (k, z) in z.iter().enumerate() {
                store(dst.add(i * X + k), X, finish::<P>(z));
            }
        }
        n
    }
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn eq_split<P: Prime, const X: usize>(lo: *mut W, hi: *mut W, r: *const W, n: usize) -> usize {
    // SAFETY: `lo` and `hi` hold `n` scalars each and do not overlap.
    unsafe {
        let r = splat_scalar::<P, X>(r);
        let n = n / 8 * 8;
        for i in (0..n).step_by(8) {
            let l = load_scalar::<X>(lo.add(i * X), 1);
            let mut z = [zero(); X];
            mul_scalar(&mut z, &l, &r);
            for k in 0..X {
                let h = finish::<P>(&z[k]);
                store(hi.add(i * X + k), X, h);
                // `l - h + 2p < 4p`: its columns reduce like a product's.
                store(lo.add(i * X + k), X, finish::<P>(&columns(&sub::<P>(&l[k], &h))));
            }
        }
        n
    }
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn combine<P: Prime>(rows: *const W, stride: usize, m: usize, w: *const W, k: usize, dst: *mut W, n: usize) -> usize {
    assert!(m <= SETTLE);
    // SAFETY: `rows` holds `n` elements at each of `m` strides, `w` `k m` elements, `dst` `k n`.
    unsafe {
        let mut ws = [[[0u64; 5]; 4]; SETTLE];
        assert!(k <= 4);
        for (i, row) in ws.iter_mut().enumerate().take(m) {
            for (j, l) in row.iter_mut().enumerate().take(k) {
                let x = &*w.add(k * i + j);
                *l = [x[0] & M52, (x[0] >> 52 | x[1] << 12) & M52, (x[1] >> 40 | x[2] << 24) & M52, (x[2] >> 28 | x[3] << 36) & M52, x[3] >> 16];
            }
        }
        let n = n / 8 * 8;
        let mut v = [[_mm512_setzero_si512(); 5]; SETTLE];
        for i in (0..n).step_by(8) {
            for (r, v) in v.iter_mut().enumerate().take(m) {
                *v = load(rows.add(r * stride + i), 1);
            }
            for j in 0..k {
                let at = dst.add(k * i + j);
                let mut z = columns(&load(at, k));
                for (v, w) in v.iter().zip(&ws).take(m) {
                    let w = &w[j];
                    mul_acc(&mut z, v, &[c(w[0]), c(w[1]), c(w[2]), c(w[3]), c(w[4])]);
                }
                settle(&mut z);
                store(at, k, finish::<P>(&z));
            }
        }
        n
    }
}

#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn dot_base<P: Prime, const X: usize>(x: *const W, v: *const W, n: usize, out: *mut [W; 8]) -> usize {
    // SAFETY: `x` holds `n` scalars, `v` `n` elements, `out` `X` entries.
    unsafe {
        let n = n / 8 * 8;
        let mut z = [zero(); X];
        for i in (0..n).step_by(8) {
            let b = load(v.add(i), 1);
            let a = load_scalar::<X>(x.add(i * X), 1);
            for s in 0..X {
                mul_acc(&mut z[s], &a[s], &b);
            }
            if (i / 8) % SETTLE == SETTLE - 1 {
                z.iter_mut().for_each(|z| settle(z));
            }
        }
        write_sums::<P>(&mut z, out);
        n
    }
}

// ------------------------------------------------------------------------------------------------
// Curve points
// ------------------------------------------------------------------------------------------------

/// `a b`, limbs carried (below `2^K + 2^86`).
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn mul<P: Prime>(a: &V, b: &V) -> V {
    let mut z = zero();
    mul_acc(&mut z, a, b);
    carry(reduce::<P>(&z))
}

/// The forward pass of eight interleaved batch inversions of `sx - x_i`: `pre[i / 8]` the products
/// before group `i / 8` (carried limbs), `acc` the whole products.
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn add_prefix<P: Prime>(pts: *const [W; 2], sx: *const W, n: usize, pre: *mut [u64; 40], acc: *mut [W; 8]) -> usize {
    // SAFETY: `pts` holds `n` points, `pre` `n / 8` entries.
    unsafe {
        let sx = splat(&*sx);
        let n = n / 8 * 8;
        let mut p = splat(&[1, 0, 0, 0]);
        for i in (0..n).step_by(8) {
            pre.add(i / 8).cast::<V>().write_unaligned(p);
            p = mul::<P>(&p, &sub::<P>(&sx, &load(pts.add(i).cast(), 2)));
        }
        store(acc.cast(), 1, canon::<P>(p));
        n
    }
}

/// The backward pass, from the inverses `inv` of [`add_prefix`]'s products: with
/// `λ = (sy - y) / (sx - x)`, `out[i] = (λ² - a2 - x - sx, λ (x - x3) - y)`.
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn add_finish<P: Prime>(
    pts: *const [W; 2],
    s: *const [W; 2],
    a2: *const W,
    n: usize,
    pre: *const [u64; 40],
    inv: *const [W; 8],
    out: *mut [W; 2],
) {
    // SAFETY: as in `add_prefix`; `out` holds `n` points.
    unsafe {
        let (sx, sy, a2) = (splat(&(*s)[0]), splat(&(*s)[1]), splat(&*a2));
        let z = [_mm512_setzero_si512(); 5];
        // `-(a2 + sx) + 4p`.
        let shift = sub::<P>(&sub::<P>(&z, &a2), &sx);
        let mut inv = load(inv.cast(), 1);
        for i in (0..n).step_by(8).rev() {
            let (x, y) = (load(pts.add(i).cast(), 2), load(pts.add(i).cast::<W>().add(1), 2));
            let d = mul::<P>(&inv, &pre.add(i / 8).cast::<V>().read_unaligned());
            inv = mul::<P>(&inv, &sub::<P>(&sx, &x));
            let l = mul::<P>(&d, &sub::<P>(&sy, &y));
            let mut sq = columns(&sub::<P>(&shift, &x));
            mul_acc(&mut sq, &l, &l);
            let x3 = finish::<P>(&sq);
            let mut w = columns(&sub::<P>(&z, &y));
            mul_acc(&mut w, &l, &sub::<P>(&x, &x3));
            store(out.add(i).cast(), 2, x3);
            store(out.add(i).cast::<W>().add(1), 2, finish::<P>(&w));
        }
    }
}

// ------------------------------------------------------------------------------------------------
// The encoding
// ------------------------------------------------------------------------------------------------

/// `u + v t`, not canonical (below `2^K + 2^86`, limbs carried): an operand of the next layer.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn step<P: Prime>(u: &V, v: &V, t: &V) -> V {
    let mut z = columns(u);
    mul_acc(&mut z, v, t);
    carry(reduce::<P>(&z))
}

/// The layers `R - 1 .. 0` of a radix-`2^R` step on the vectors `x[0 .. 2^R]`: sub-layer `s` has
/// `2^(R - 1 - s)` blocks of `2^(s + 1)` vectors, block `b`'s twiddles `(t0, t1)` at
/// `tw[2^(R - 1 - s) - 1 + b]`, and a pair `(u, v)` becomes `(u + v t0, u + v t1)`.
#[inline]
#[target_feature(enable = "avx512f,avx512ifma")]
fn butterflies<P: Prime, const N: usize>(x: &mut [V; N], tw: &[[V; 2]; 7]) {
    let mut half = N / 2;
    let mut at = 0;
    while half > 0 {
        let blocks = N / (2 * half);
        for b in 0..blocks {
            let [t0, t1] = &tw[at + b];
            for i in 0..half {
                let (u, v) = (x[2 * half * b + i], x[2 * half * b + half + i]);
                x[2 * half * b + i] = step::<P>(&u, &v, t0);
                x[2 * half * b + half + i] = step::<P>(&u, &v, t1);
            }
        }
        at += blocks;
        half /= 2;
    }
}

/// `R` layers of one block of `2^R h` elements, over the columns `i0 .. i1` (multiples of eight) of
/// its `N = 2^R` rows of `h`, from `src` into `dst` (which may be `src`); the twiddles in the order
/// of [`butterflies`].
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn upper<P: Prime, const R: usize, const N: usize>(src: *const W, dst: *mut W, h: usize, i0: usize, i1: usize, tw: &[[W; 2]]) {
    assert!(N == 1 << R && tw.len() == N - 1);
    // SAFETY: `src` and `dst` hold the block; the caller's columns are its own.
    unsafe {
        let z = [_mm512_setzero_si512(); 5];
        let mut t = [[z; 2]; 7];
        for (t, w) in t.iter_mut().zip(tw) {
            *t = [splat(&w[0]), splat(&w[1])];
        }
        for i in (i0..i1).step_by(8) {
            let mut x = [z; N];
            for (k, x) in x.iter_mut().enumerate() {
                *x = load(src.add(k * h + i), 1);
            }
            butterflies::<P, N>(&mut x, &t);
            for (k, x) in x.iter().enumerate() {
                store(dst.add(k * h + i), 1, canon::<P>(*x));
            }
        }
    }
}

/// The lowest three layers of the groups `g0 .. g1` (multiples of eight) of eight scalars of `slots`
/// base slots: `tw[s] = [tw0, tw1]` of layer `s`, block `b` of group `g` at `g 2^(2 - s) + b`.
#[target_feature(enable = "avx512f,avx512ifma")]
unsafe fn bottom<P: Prime>(buf: *mut W, slots: usize, g0: usize, g1: usize, tw: &[[*const W; 2]; 3]) {
    // SAFETY: `buf` holds the groups, `tw` their twiddles.
    unsafe {
        let z = [_mm512_setzero_si512(); 5];
        for g in (g0..g1).step_by(8) {
            let mut t = [[z; 2]; 7];
            let mut at = 0;
            for s in (0..3).rev() {
                let blocks = 4usize >> s;
                for b in 0..blocks {
                    t[at + b] = [load(tw[s][0].add(g * blocks + b), blocks), load(tw[s][1].add(g * blocks + b), blocks)];
                }
                at += blocks;
            }
            for slot in 0..slots {
                let p = buf.add(8 * g * slots + slot);
                let mut x = [z; 8];
                for (k, x) in x.iter_mut().enumerate() {
                    *x = load(p.add(k * slots), 8 * slots);
                }
                butterflies::<P, 8>(&mut x, &t);
                for (k, x) in x.iter().enumerate() {
                    store(p.add(k * slots), 8 * slots, canon::<P>(*x));
                }
            }
        }
    }
}
