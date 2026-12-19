//! The 192-bit binary challenge field `E = GF(2^64)[Z] / (Z^3 + Z + 1)`, `|E| = 2^192`, over the
//! same `GF(2^64)` as [`BinExt`] (Lean `Dsig.BinField.SwitchField.K192`, irreducibility
//! `irreducible_mK192`).
//!
//! `Z^3 + Z + 1` is irreducible over `GF(2)` and `gcd(3, 64) = 1`, so it stays irreducible over
//! `GF(2^64)` (the unit tests run Rabin's test on it). A product is the 6-product Karatsuba
//! (`a_i b_i` and `(a_i + a_j)(b_i + b_j)`), folded by `Z^3 = Z + 1` in `u128`, then each of the
//! three coefficients reduced modulo `X^64 + X^4 + X^3 + X + 1`; the slice kernels add products
//! unreduced and reduce once, as [`BinExt`]'s do. Backends: portable, `PCLMULQDQ` (SSE and VEX),
//! eight elements a step on `AVX-512 + VPCLMULQDQ`, and `PMULL`.

use super::*;

/// Encoded byte width of a [`BinExt192`] element (`3 * 8 = 24` bytes).
pub const BIN_EXT192_BYTES: usize = 24;

/// An element `c0 + c1 Z + c2 Z^2` of `GF(2^192)`.
#[repr(transparent)]
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct BinExt192(pub [GF2_64; 3]);

const _: () = assert!(core::mem::size_of::<BinExt192>() == BIN_EXT192_BYTES && core::mem::align_of::<BinExt192>() == 8);

impl fmt::Debug for BinExt192 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BinExt192({:?})", self.0.map(|x| x.0))
    }
}

/// The three folded, unreduced coefficients of `a b` from the carryless products `p_i = a_i b_i`
/// and `m_ij = (a_i + a_j)(b_i + b_j)`: with `c_0 .. c_4` the product's coefficients before the
/// fold (`c_0 = p_0`, `c_1 = m_01 + p_0 + p_1`, `c_2 = m_02 + p_0 + p_1 + p_2`,
/// `c_3 = m_12 + p_1 + p_2`, `c_4 = p_2`), `Z^3 = Z + 1` and `Z^4 = Z^2 + Z` give
/// `(c_0 + c_3, c_1 + c_3 + c_4, c_2 + c_4)`.
#[inline(always)]
fn combine3(p0: u128, p1: u128, p2: u128, m01: u128, m02: u128, m12: u128) -> [u128; 3] {
    [p0 ^ p1 ^ p2 ^ m12, p0 ^ m01 ^ m12, p0 ^ p1 ^ m02]
}

/// The 6-product Karatsuba over `GF(2^64)[Z]/(Z^3+Z+1)` on 64-bit words, folded, unreduced.
#[inline(always)]
fn karatsuba3(a: &[GF2_64; 3], b: &[GF2_64; 3], clmul: impl Fn(u64, u64) -> u128) -> [u128; 3] {
    let (a0, a1, a2) = (a[0].0, a[1].0, a[2].0);
    let (b0, b1, b2) = (b[0].0, b[1].0, b[2].0);
    combine3(
        clmul(a0, b0),
        clmul(a1, b1),
        clmul(a2, b2),
        clmul(a0 ^ a1, b0 ^ b1),
        clmul(a0 ^ a2, b0 ^ b2),
        clmul(a1 ^ a2, b1 ^ b2),
    )
}

impl Limbs for BinExt192 {
    #[inline(always)]
    fn xor(&self, o: &Self) -> Self {
        BinExt192([GF2_64(self.0[0].0 ^ o.0[0].0), GF2_64(self.0[1].0 ^ o.0[1].0), GF2_64(self.0[2].0 ^ o.0[2].0)])
    }
    #[inline(always)]
    fn xor_word0(&mut self, w: u64) {
        self.0[0].0 ^= w;
    }
}

/// Software constant-time carryless products ([`clmul_imul`]) and reductions ([`reduce128`]).
struct Portable192;

impl Backend for Portable192 {
    type E = BinExt192;
    type Acc = [u128; 3];
    #[inline(always)]
    unsafe fn zero() -> Self::Acc {
        [0; 3]
    }
    #[inline(always)]
    unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
        [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]]
    }
    #[inline(always)]
    unsafe fn mul(a: &BinExt192, b: &BinExt192) -> Self::Acc {
        karatsuba3(&a.0, &b.0, clmul_imul)
    }
    #[inline(always)]
    unsafe fn mul_gf64(a: &BinExt192, s: u64) -> Self::Acc {
        [clmul_imul(a.0[0].0, s), clmul_imul(a.0[1].0, s), clmul_imul(a.0[2].0, s)]
    }
    #[inline(always)]
    unsafe fn square(a: &BinExt192) -> Self::Acc {
        let s = [clmul_imul(a.0[0].0, a.0[0].0), clmul_imul(a.0[1].0, a.0[1].0), clmul_imul(a.0[2].0, a.0[2].0)];
        [s[0], s[2], s[1] ^ s[2]]
    }
    #[inline(always)]
    unsafe fn reduce(x: Self::Acc) -> BinExt192 {
        BinExt192([GF2_64(reduce128(x[0])), GF2_64(reduce128(x[1])), GF2_64(reduce128(x[2]))])
    }
}

kernels!(portable, BinExt192, Portable192);

#[cfg(target_arch = "x86_64")]
mod x86_192 {
    use core::arch::x86_64::*;

    use super::super::x86_simd::reduce_pair_shifts;
    use super::{Backend, BinExt192, GF2_64};

    /// `PCLMULQDQ` on 128-bit registers, one coefficient a register: limbs `(0, 1)` in one load,
    /// `(1, 2)` in another, so the sums `(a_0 + a_1, a_1 + a_2)` take one XOR and `a_0 + a_2` one more.
    pub(super) struct Pclmul192;

    impl Backend for Pclmul192 {
        type E = BinExt192;
        type Acc = [__m128i; 3];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { [_mm_setzero_si128(); 3] }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe { [_mm_xor_si128(x[0], y[0]), _mm_xor_si128(x[1], y[1]), _mm_xor_si128(x[2], y[2])] }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt192, b: &BinExt192) -> Self::Acc {
            // SAFETY: `a` and `b` are three contiguous `u64` limbs; every load stays inside them.
            unsafe {
                let (pa, pb) = (a.0.as_ptr().cast::<u64>(), b.0.as_ptr().cast::<u64>());
                let (a01, a12, a2) = (_mm_loadu_si128(pa.cast()), _mm_loadu_si128(pa.add(1).cast()), _mm_loadl_epi64(pa.add(2).cast()));
                let (b01, b12, b2) = (_mm_loadu_si128(pb.cast()), _mm_loadu_si128(pb.add(1).cast()), _mm_loadl_epi64(pb.add(2).cast()));
                let (sa, sb) = (_mm_xor_si128(a01, a12), _mm_xor_si128(b01, b12));
                let (ta, tb) = (_mm_xor_si128(a01, a2), _mm_xor_si128(b01, b2));
                let p0 = _mm_clmulepi64_si128::<0x00>(a01, b01);
                let p1 = _mm_clmulepi64_si128::<0x11>(a01, b01);
                let p2 = _mm_clmulepi64_si128::<0x00>(a2, b2);
                let m01 = _mm_clmulepi64_si128::<0x00>(sa, sb);
                let m12 = _mm_clmulepi64_si128::<0x11>(sa, sb);
                let m02 = _mm_clmulepi64_si128::<0x00>(ta, tb);
                let p01 = _mm_xor_si128(p0, p1);
                [
                    _mm_xor_si128(_mm_xor_si128(p01, p2), m12),
                    _mm_xor_si128(_mm_xor_si128(p0, m01), m12),
                    _mm_xor_si128(p01, m02),
                ]
            }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt192, s: u64) -> Self::Acc {
            // SAFETY: `a` is three contiguous `u64` limbs.
            unsafe {
                let pa = a.0.as_ptr().cast::<u64>();
                let vs = _mm_set1_epi64x(s as i64);
                let (a01, a2) = (_mm_loadu_si128(pa.cast()), _mm_loadl_epi64(pa.add(2).cast()));
                [
                    _mm_clmulepi64_si128::<0x00>(a01, vs),
                    _mm_clmulepi64_si128::<0x11>(a01, vs),
                    _mm_clmulepi64_si128::<0x00>(a2, vs),
                ]
            }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt192) -> Self::Acc {
            // SAFETY: `a` is three contiguous `u64` limbs.
            unsafe {
                let pa = a.0.as_ptr().cast::<u64>();
                let (a01, a2) = (_mm_loadu_si128(pa.cast()), _mm_loadl_epi64(pa.add(2).cast()));
                let s0 = _mm_clmulepi64_si128::<0x00>(a01, a01);
                let s1 = _mm_clmulepi64_si128::<0x11>(a01, a01);
                let s2 = _mm_clmulepi64_si128::<0x00>(a2, a2);
                [s0, s2, _mm_xor_si128(s1, s2)]
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt192 {
            unsafe {
                let r01 = reduce_pair_shifts(x[0], x[1]);
                let r2 = reduce_pair_shifts(x[2], x[2]);
                let mut out = [0u64; 3];
                // SAFETY: one 16-byte store into `out[0..2]`.
                _mm_storeu_si128(out.as_mut_ptr().cast(), r01);
                out[2] = _mm_cvtsi128_si64(r2) as u64;
                BinExt192([GF2_64(out[0]), GF2_64(out[1]), GF2_64(out[2])])
            }
        }
    }
    /// [`Pclmul192`] for one product on its own, inline in its caller (`singles!`): the limbs go to
    /// the registers word by word and the result leaves them word by word. The 16-byte loads of
    /// [`Pclmul192`] at words `0..2` and `1..3` overlap, so on an operand just written (a value
    /// copied into a call, the last product) at least one of them spans two stores and waits for
    /// them to retire: measured on Zen 5, a product by value through them took 14 ns against 11 ns
    /// for the 15 products of `GF(2^320)`.
    pub(super) struct Pclmul192Single;

    impl Backend for Pclmul192Single {
        type E = BinExt192;
        type Acc = [__m128i; 3];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { Pclmul192::zero() }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe { Pclmul192::add(x, y) }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt192, b: &BinExt192) -> Self::Acc {
            let (a0, a1, a2) = (a.0[0].0, a.0[1].0, a.0[2].0);
            let (b0, b1, b2) = (b.0[0].0, b.0[1].0, b.0[2].0);
            unsafe {
                let (a01, b01) = (_mm_set_epi64x(a1 as i64, a0 as i64), _mm_set_epi64x(b1 as i64, b0 as i64));
                let (sa, sb) = (_mm_set_epi64x((a1 ^ a2) as i64, (a0 ^ a1) as i64), _mm_set_epi64x((b1 ^ b2) as i64, (b0 ^ b1) as i64));
                // Limb 2 in the low word and `limb 0 + limb 2` in the high word.
                let (ta, tb) = (_mm_set_epi64x((a0 ^ a2) as i64, a2 as i64), _mm_set_epi64x((b0 ^ b2) as i64, b2 as i64));
                let p0 = _mm_clmulepi64_si128::<0x00>(a01, b01);
                let p1 = _mm_clmulepi64_si128::<0x11>(a01, b01);
                let p2 = _mm_clmulepi64_si128::<0x00>(ta, tb);
                let m01 = _mm_clmulepi64_si128::<0x00>(sa, sb);
                let m12 = _mm_clmulepi64_si128::<0x11>(sa, sb);
                let m02 = _mm_clmulepi64_si128::<0x11>(ta, tb);
                let p01 = _mm_xor_si128(p0, p1);
                [
                    _mm_xor_si128(_mm_xor_si128(p01, p2), m12),
                    _mm_xor_si128(_mm_xor_si128(p0, m01), m12),
                    _mm_xor_si128(p01, m02),
                ]
            }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt192, s: u64) -> Self::Acc {
            unsafe {
                let vs = _mm_set_epi64x(0, s as i64);
                let a01 = _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64);
                [
                    _mm_clmulepi64_si128::<0x00>(a01, vs),
                    _mm_clmulepi64_si128::<0x01>(a01, vs),
                    _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a.0[2].0 as i64), vs),
                ]
            }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt192) -> Self::Acc {
            unsafe {
                let a01 = _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64);
                let a2 = _mm_set_epi64x(0, a.0[2].0 as i64);
                let s0 = _mm_clmulepi64_si128::<0x00>(a01, a01);
                let s1 = _mm_clmulepi64_si128::<0x11>(a01, a01);
                let s2 = _mm_clmulepi64_si128::<0x00>(a2, a2);
                [s0, s2, _mm_xor_si128(s1, s2)]
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt192 {
            unsafe {
                let r01 = reduce_pair_shifts(x[0], x[1]);
                let r2 = reduce_pair_shifts(x[2], x[2]);
                BinExt192([
                    GF2_64(_mm_cvtsi128_si64(r01) as u64),
                    GF2_64(_mm_cvtsi128_si64(_mm_unpackhi_epi64(r01, r01)) as u64),
                    GF2_64(_mm_cvtsi128_si64(r2) as u64),
                ])
            }
        }
    }

}

#[cfg(target_arch = "x86_64")]
kernels!(pclmul, BinExt192, x86_192::Pclmul192, "pclmulqdq");
#[cfg(target_arch = "x86_64")]
kernels!(pclmul_avx2, BinExt192, x86_192::Pclmul192, "pclmulqdq,avx2");

/// The slice kernels of a backend that takes `W` elements a step (`avx512`, `vpclmul`), written
/// once over its helpers: `V` (`W` elements), `A` (`W` unreduced products), `G` (`W` scalars of
/// `GF(2^64)`), `load`/`store`/`load_pairs`, `load_g`/`load_g_pairs`/`gxor`, `splat`, `vxor`,
/// `add_g0` (a scalar added to limb 0), `load_tw`, `pre`/`vmul`/`mul_g`, `zero`/`add`, `reduce` and
/// `hsum` (the sum of the `W` products, as the accumulator of the narrow backend `N`, which runs
/// a slice's last `len mod W` elements or pairs).
#[cfg(target_arch = "x86_64")]
macro_rules! wide_kernels {
    ($feat:literal) => {
        // For the tests, and for builds without the carryless multiply as a target feature.
        #[allow(unused_imports)]
        pub(super) use super::pclmul_avx2::{mul, mul_gf64, square};

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn dot(a: &[BinExt192], b: &[BinExt192]) -> BinExt192 {
            let n = a.len();
            let mut acc = zero();
            let mut i = 0;
            while i + W <= n {
                acc = add(acc, vmul(unsafe { load(a.as_ptr().add(i)) }, &pre(unsafe { load(b.as_ptr().add(i)) })));
                i += W;
            }
            let mut t = hsum(acc);
            while i < n {
                t = unsafe { N::add(t, N::mul(&a[i], &b[i])) };
                i += 1;
            }
            unsafe { N::reduce(t) }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn dot_gf64(a: &[BinExt192], b: &[GF2_64]) -> BinExt192 {
            let n = a.len();
            let mut acc = zero();
            let mut i = 0;
            while i + W <= n {
                acc = add(acc, mul_g(unsafe { load(a.as_ptr().add(i)) }, unsafe { load_g(b.as_ptr().add(i)) }));
                i += W;
            }
            let mut t = hsum(acc);
            while i < n {
                t = unsafe { N::add(t, N::mul_gf64(&a[i], b[i].0)) };
                i += 1;
            }
            unsafe { N::reduce(t) }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn pair_products(a: &[BinExt192], b: &[BinExt192]) -> [BinExt192; 3] {
            let pairs = a.len() / 2;
            let (mut c0, mut c1, mut c2) = (zero(), zero(), zero());
            let mut j = 0;
            while j + W <= pairs {
                let (ae, ao) = unsafe { load_pairs(a.as_ptr().add(2 * j)) };
                let (be, bo) = unsafe { load_pairs(b.as_ptr().add(2 * j)) };
                c0 = add(c0, vmul(ae, &pre(be)));
                c1 = add(c1, vmul(ao, &pre(bo)));
                c2 = add(c2, vmul(vxor(ae, ao), &pre(vxor(be, bo))));
                j += W;
            }
            let (mut t0, mut t1, mut t2) = (hsum(c0), hsum(c1), hsum(c2));
            while j < pairs {
                let (a0, a1, b0, b1) = (&a[2 * j], &a[2 * j + 1], &b[2 * j], &b[2 * j + 1]);
                unsafe {
                    t0 = N::add(t0, N::mul(a0, b0));
                    t1 = N::add(t1, N::mul(a1, b1));
                    t2 = N::add(t2, N::mul(&a0.xor(a1), &b0.xor(b1)));
                }
                j += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t1), N::reduce(t2)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn pair_products_c02(a: &[BinExt192], b: &[BinExt192]) -> [BinExt192; 2] {
            let pairs = a.len() / 2;
            let (mut c0, mut c2) = (zero(), zero());
            let mut j = 0;
            while j + W <= pairs {
                let (ae, ao) = unsafe { load_pairs(a.as_ptr().add(2 * j)) };
                let (be, bo) = unsafe { load_pairs(b.as_ptr().add(2 * j)) };
                c0 = add(c0, vmul(ae, &pre(be)));
                c2 = add(c2, vmul(vxor(ae, ao), &pre(vxor(be, bo))));
                j += W;
            }
            let (mut t0, mut t2) = (hsum(c0), hsum(c2));
            while j < pairs {
                let (a0, a1, b0, b1) = (&a[2 * j], &a[2 * j + 1], &b[2 * j], &b[2 * j + 1]);
                unsafe {
                    t0 = N::add(t0, N::mul(a0, b0));
                    t2 = N::add(t2, N::mul(&a0.xor(a1), &b0.xor(b1)));
                }
                j += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t2)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn pair_products_c02_gf64(a: &[BinExt192], b: &[GF2_64]) -> [BinExt192; 2] {
            let pairs = a.len() / 2;
            let (mut c0, mut c2) = (zero(), zero());
            let mut j = 0;
            while j + W <= pairs {
                let (ae, ao) = unsafe { load_pairs(a.as_ptr().add(2 * j)) };
                let (be, bo) = unsafe { load_g_pairs(b.as_ptr().add(2 * j)) };
                c0 = add(c0, mul_g(ae, be));
                c2 = add(c2, mul_g(vxor(ae, ao), gxor(be, bo)));
                j += W;
            }
            let (mut t0, mut t2) = (hsum(c0), hsum(c2));
            while j < pairs {
                let (a0, a1, b0, b1) = (&a[2 * j], &a[2 * j + 1], b[2 * j].0, b[2 * j + 1].0);
                unsafe {
                    t0 = N::add(t0, N::mul_gf64(a0, b0));
                    t2 = N::add(t2, N::mul_gf64(&a0.xor(a1), b0 ^ b1));
                }
                j += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t2)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn pair_dot_diff(a0: &[BinExt192], a1: &[BinExt192], b0: &[BinExt192], b1: &[BinExt192]) -> [BinExt192; 2] {
            let n = a0.len();
            let (mut c0, mut c2) = (zero(), zero());
            let mut i = 0;
            while i + W <= n {
                let (x0, x1) = unsafe { (load(a0.as_ptr().add(i)), load(a1.as_ptr().add(i))) };
                let (y0, y1) = unsafe { (load(b0.as_ptr().add(i)), load(b1.as_ptr().add(i))) };
                c0 = add(c0, vmul(x0, &pre(y0)));
                c2 = add(c2, vmul(vxor(x0, x1), &pre(vxor(y0, y1))));
                i += W;
            }
            let (mut t0, mut t2) = (hsum(c0), hsum(c2));
            while i < n {
                unsafe {
                    t0 = N::add(t0, N::mul(&a0[i], &b0[i]));
                    t2 = N::add(t2, N::mul(&a0[i].xor(&a1[i]), &b0[i].xor(&b1[i])));
                }
                i += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t2)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn pair_dot_diff_gf64(a0: &[BinExt192], a1: &[BinExt192], b0: &[GF2_64], b1: &[GF2_64]) -> [BinExt192; 2] {
            let n = a0.len();
            let (mut c0, mut c2) = (zero(), zero());
            let mut i = 0;
            while i + W <= n {
                let (x0, x1) = unsafe { (load(a0.as_ptr().add(i)), load(a1.as_ptr().add(i))) };
                let (y0, y1) = unsafe { (load_g(b0.as_ptr().add(i)), load_g(b1.as_ptr().add(i))) };
                c0 = add(c0, mul_g(x0, y0));
                c2 = add(c2, mul_g(vxor(x0, x1), gxor(y0, y1)));
                i += W;
            }
            let (mut t0, mut t2) = (hsum(c0), hsum(c2));
            while i < n {
                unsafe {
                    t0 = N::add(t0, N::mul_gf64(&a0[i], b0[i].0));
                    t2 = N::add(t2, N::mul_gf64(&a0[i].xor(&a1[i]), b0[i].0 ^ b1[i].0));
                }
                i += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t2)] }
        }

        /// The products `a_(2j) b_(2j)` (`v0`), `a_(2j+1) b_(2j+1)` (`v1`) and of the pair
        /// differences (`v2`) of pairs `j .. j + W`, reduced.
        #[inline]
        #[target_feature(enable = $feat)]
        unsafe fn pair_values(a: &[BinExt192], b: &[BinExt192], j: usize) -> (V, V, V) {
            let (ae, ao) = unsafe { load_pairs(a.as_ptr().add(2 * j)) };
            let (be, bo) = unsafe { load_pairs(b.as_ptr().add(2 * j)) };
            (reduce(vmul(ae, &pre(be))), reduce(vmul(ao, &pre(bo))), reduce(vmul(vxor(ae, ao), &pre(vxor(be, bo)))))
        }

        /// [`pair_values`] of one pair `j` on the narrow backend.
        #[inline(always)]
        unsafe fn pair_values1(a: &[BinExt192], b: &[BinExt192], j: usize) -> [BinExt192; 3] {
            let (a0, a1, b0, b1) = (&a[2 * j], &a[2 * j + 1], &b[2 * j], &b[2 * j + 1]);
            unsafe { [N::reduce(N::mul(a0, b0)), N::reduce(N::mul(a1, b1)), N::reduce(N::mul(&a0.xor(a1), &b0.xor(b1)))] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn weighted_pair_products(w: &[BinExt192], a: &[BinExt192], b: &[BinExt192]) -> [BinExt192; 2] {
            let pairs = w.len();
            let (mut c0, mut c2) = (zero(), zero());
            let mut j = 0;
            while j + W <= pairs {
                let wp = pre(unsafe { load(w.as_ptr().add(j)) });
                let (v0, _, v2) = unsafe { pair_values(a, b, j) };
                c0 = add(c0, vmul(v0, &wp));
                c2 = add(c2, vmul(v2, &wp));
                j += W;
            }
            let (mut t0, mut t2) = (hsum(c0), hsum(c2));
            while j < pairs {
                let [v0, _, v2] = unsafe { pair_values1(a, b, j) };
                unsafe {
                    t0 = N::add(t0, N::mul(&w[j], &v0));
                    t2 = N::add(t2, N::mul(&w[j], &v2));
                }
                j += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t2)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn weighted_pair_products_01inf(w: &[BinExt192], a: &[BinExt192], b: &[BinExt192]) -> [BinExt192; 3] {
            let pairs = w.len();
            let (mut c0, mut c1, mut c2) = (zero(), zero(), zero());
            let mut j = 0;
            while j + W <= pairs {
                let wp = pre(unsafe { load(w.as_ptr().add(j)) });
                let (v0, v1, v2) = unsafe { pair_values(a, b, j) };
                c0 = add(c0, vmul(v0, &wp));
                c1 = add(c1, vmul(v1, &wp));
                c2 = add(c2, vmul(v2, &wp));
                j += W;
            }
            let (mut t0, mut t1, mut t2) = (hsum(c0), hsum(c1), hsum(c2));
            while j < pairs {
                let [v0, v1, v2] = unsafe { pair_values1(a, b, j) };
                unsafe {
                    t0 = N::add(t0, N::mul(&w[j], &v0));
                    t1 = N::add(t1, N::mul(&w[j], &v1));
                    t2 = N::add(t2, N::mul(&w[j], &v2));
                }
                j += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t1), N::reduce(t2)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn weighted_zerocheck_t0_tinf(
            w: &[BinExt192],
            a: &[BinExt192],
            b: &[BinExt192],
            c: &[BinExt192],
        ) -> [BinExt192; 2] {
            let pairs = w.len();
            let (mut c0, mut c2) = (zero(), zero());
            let mut j = 0;
            while j + W <= pairs {
                let wp = pre(unsafe { load(w.as_ptr().add(j)) });
                let (v0, _, v2) = unsafe { pair_values(a, b, j) };
                let (ce, _) = unsafe { load_pairs(c.as_ptr().add(2 * j)) };
                c0 = add(c0, vmul(vxor(v0, ce), &wp));
                c2 = add(c2, vmul(v2, &wp));
                j += W;
            }
            let (mut t0, mut t2) = (hsum(c0), hsum(c2));
            while j < pairs {
                let [v0, _, v2] = unsafe { pair_values1(a, b, j) };
                unsafe {
                    t0 = N::add(t0, N::mul(&w[j], &v0.xor(&c[2 * j])));
                    t2 = N::add(t2, N::mul(&w[j], &v2));
                }
                j += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t2)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn weighted_diff_products(w: &[BinExt192], a: &[BinExt192], b: &[BinExt192]) -> BinExt192 {
            let pairs = w.len();
            let mut c2 = zero();
            let mut j = 0;
            while j + W <= pairs {
                let wv = unsafe { load(w.as_ptr().add(j)) };
                let (ae, ao) = unsafe { load_pairs(a.as_ptr().add(2 * j)) };
                let (be, bo) = unsafe { load_pairs(b.as_ptr().add(2 * j)) };
                let v2 = reduce(vmul(vxor(ae, ao), &pre(vxor(be, bo))));
                c2 = add(c2, vmul(v2, &pre(wv)));
                j += W;
            }
            let mut t2 = hsum(c2);
            while j < pairs {
                let [_, _, v2] = unsafe { pair_values1(a, b, j) };
                t2 = unsafe { N::add(t2, N::mul(&w[j], &v2)) };
                j += 1;
            }
            unsafe { N::reduce(t2) }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn mul_gf64_add(s: BinExt192, src: &[GF2_64], dst: &mut [BinExt192]) {
            let n = dst.len();
            let sv = splat(&s);
            let mut i = 0;
            while i + W <= n {
                let cur = unsafe { load(dst.as_ptr().add(i)) };
                let prod = reduce(mul_g(sv, unsafe { load_g(src.as_ptr().add(i)) }));
                unsafe { store(dst.as_mut_ptr().add(i), vxor(cur, prod)) };
                i += W;
            }
            while i < n {
                dst[i] = dst[i].xor(&unsafe { N::reduce(N::mul_gf64(&s, src[i].0)) });
                i += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn fold(src: &[BinExt192], r: BinExt192, dst: &mut [BinExt192]) {
            let n = dst.len();
            let rp = pre(splat(&r));
            let mut j = 0;
            while j + W <= n {
                let (e, o) = unsafe { load_pairs(src.as_ptr().add(2 * j)) };
                let out = vxor(e, reduce(vmul(vxor(e, o), &rp)));
                unsafe { store(dst.as_mut_ptr().add(j), out) };
                j += W;
            }
            while j < n {
                let d = src[2 * j].xor(&src[2 * j + 1]);
                dst[j] = src[2 * j].xor(&unsafe { N::reduce(N::mul(&r, &d)) });
                j += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn fold_gf64(src: &[GF2_64], r: BinExt192, dst: &mut [BinExt192]) {
            let n = dst.len();
            let rv = splat(&r);
            let mut j = 0;
            while j + W <= n {
                let (e, o) = unsafe { load_g_pairs(src.as_ptr().add(2 * j)) };
                let mut out = reduce(mul_g(rv, gxor(e, o)));
                out = add_g0(out, e);
                unsafe { store(dst.as_mut_ptr().add(j), out) };
                j += W;
            }
            while j < n {
                let mut v = unsafe { N::reduce(N::mul_gf64(&r, src[2 * j].0 ^ src[2 * j + 1].0)) };
                v.xor_word0(src[2 * j].0);
                dst[j] = v;
                j += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn fold_pair(src0: &[BinExt192], src1: &[BinExt192], r: BinExt192, dst: &mut [BinExt192]) {
            let n = dst.len();
            let rp = pre(splat(&r));
            let mut i = 0;
            while i + W <= n {
                let (v0, v1) = unsafe { (load(src0.as_ptr().add(i)), load(src1.as_ptr().add(i))) };
                unsafe { store(dst.as_mut_ptr().add(i), vxor(v0, reduce(vmul(vxor(v0, v1), &rp)))) };
                i += W;
            }
            while i < n {
                let d = src0[i].xor(&src1[i]);
                dst[i] = src0[i].xor(&unsafe { N::reduce(N::mul(&r, &d)) });
                i += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn fold_pair_gf64(src0: &[GF2_64], src1: &[GF2_64], r: BinExt192, dst: &mut [BinExt192]) {
            let n = dst.len();
            let rv = splat(&r);
            let mut i = 0;
            while i + W <= n {
                let (g0, g1) = unsafe { (load_g(src0.as_ptr().add(i)), load_g(src1.as_ptr().add(i))) };
                let mut out = reduce(mul_g(rv, gxor(g0, g1)));
                out = add_g0(out, g0);
                unsafe { store(dst.as_mut_ptr().add(i), out) };
                i += W;
            }
            while i < n {
                let mut v = unsafe { N::reduce(N::mul_gf64(&r, src0[i].0 ^ src1[i].0)) };
                v.xor_word0(src0[i].0);
                dst[i] = v;
                i += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn scale(s: BinExt192, src: &[BinExt192], dst: &mut [BinExt192]) {
            let n = dst.len();
            let sp = pre(splat(&s));
            let mut i = 0;
            while i + W <= n {
                let out = reduce(vmul(unsafe { load(src.as_ptr().add(i)) }, &sp));
                unsafe { store(dst.as_mut_ptr().add(i), out) };
                i += W;
            }
            while i < n {
                dst[i] = unsafe { N::reduce(N::mul(&s, &src[i])) };
                i += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn mul_add(s: BinExt192, src: &[BinExt192], dst: &mut [BinExt192]) {
            let n = dst.len();
            let sp = pre(splat(&s));
            let mut i = 0;
            while i + W <= n {
                let cur = unsafe { load(dst.as_ptr().add(i)) };
                let prod = reduce(vmul(unsafe { load(src.as_ptr().add(i)) }, &sp));
                unsafe { store(dst.as_mut_ptr().add(i), vxor(cur, prod)) };
                i += W;
            }
            while i < n {
                dst[i] = dst[i].xor(&unsafe { N::reduce(N::mul(&s, &src[i])) });
                i += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn dot2_shared_lhs(a: &[BinExt192], b0: &[BinExt192], b1: &[BinExt192]) -> [BinExt192; 2] {
            let n = a.len();
            let (mut c0, mut c1) = (zero(), zero());
            let mut i = 0;
            while i + W <= n {
                let ap = pre(unsafe { load(a.as_ptr().add(i)) });
                c0 = add(c0, vmul(unsafe { load(b0.as_ptr().add(i)) }, &ap));
                c1 = add(c1, vmul(unsafe { load(b1.as_ptr().add(i)) }, &ap));
                i += W;
            }
            let (mut t0, mut t1) = (hsum(c0), hsum(c1));
            while i < n {
                unsafe {
                    t0 = N::add(t0, N::mul(&a[i], &b0[i]));
                    t1 = N::add(t1, N::mul(&a[i], &b1[i]));
                }
                i += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t1)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn dot3_shared_lhs(a: &[BinExt192], b0: &[BinExt192], b1: &[BinExt192], b2: &[BinExt192]) -> [BinExt192; 3] {
            let n = a.len();
            let (mut c0, mut c1, mut c2) = (zero(), zero(), zero());
            let mut i = 0;
            while i + W <= n {
                let ap = pre(unsafe { load(a.as_ptr().add(i)) });
                c0 = add(c0, vmul(unsafe { load(b0.as_ptr().add(i)) }, &ap));
                c1 = add(c1, vmul(unsafe { load(b1.as_ptr().add(i)) }, &ap));
                c2 = add(c2, vmul(unsafe { load(b2.as_ptr().add(i)) }, &ap));
                i += W;
            }
            let (mut t0, mut t1, mut t2) = (hsum(c0), hsum(c1), hsum(c2));
            while i < n {
                unsafe {
                    t0 = N::add(t0, N::mul(&a[i], &b0[i]));
                    t1 = N::add(t1, N::mul(&a[i], &b1[i]));
                    t2 = N::add(t2, N::mul(&a[i], &b2[i]));
                }
                i += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t1), N::reduce(t2)] }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn coset_fold_ext(
            src: &[BinExt192],
            r: BinExt192,
            lut: &[[GF2_64; 256]; 4],
            j_start: usize,
            dst: &mut [BinExt192],
        ) {
            let n = dst.len();
            let rv = splat(&r);
            let mut tw = [0u64; W];
            let mut k = 0;
            while k + W <= n {
                for (u, t) in tw.iter_mut().enumerate() {
                    *t = twiddle(lut, j_start + k + u);
                }
                let factor = add_g0(rv, load_tw(&tw));
                let (e, o) = unsafe { load_pairs(src.as_ptr().add(2 * k)) };
                let out = vxor(e, reduce(vmul(vxor(e, o), &pre(factor))));
                unsafe { store(dst.as_mut_ptr().add(k), out) };
                k += W;
            }
            while k < n {
                let mut factor = r;
                factor.xor_word0(twiddle(lut, j_start + k));
                let d = src[2 * k].xor(&src[2 * k + 1]);
                dst[k] = src[2 * k].xor(&unsafe { N::reduce(N::mul(&factor, &d)) });
                k += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn lerp_gf64_ext(s_a: BinExt192, a: &[GF2_64], s_b: BinExt192, b: &[BinExt192], dst: &mut [BinExt192]) {
            let n = dst.len();
            let (sa, sbp) = (splat(&s_a), pre(splat(&s_b)));
            let mut i = 0;
            while i + W <= n {
                let acc = add(mul_g(sa, unsafe { load_g(a.as_ptr().add(i)) }), vmul(unsafe { load(b.as_ptr().add(i)) }, &sbp));
                unsafe { store(dst.as_mut_ptr().add(i), reduce(acc)) };
                i += W;
            }
            while i < n {
                dst[i] = unsafe { N::reduce(N::add(N::mul_gf64(&s_a, a[i].0), N::mul(&s_b, &b[i]))) };
                i += 1;
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn mul_slice(a: &[BinExt192], b: &[BinExt192], dst: &mut [BinExt192]) {
            let n = dst.len();
            let mut i = 0;
            while i + W <= n {
                let out = reduce(vmul(unsafe { load(a.as_ptr().add(i)) }, &pre(unsafe { load(b.as_ptr().add(i)) })));
                unsafe { store(dst.as_mut_ptr().add(i), out) };
                i += W;
            }
            while i < n {
                dst[i] = unsafe { N::reduce(N::mul(&a[i], &b[i])) };
                i += 1;
            }
        }

        /// [`super::super::product3_with`], `W` pairs a step.
        #[target_feature(enable = $feat)]
        pub(super) unsafe fn product3(a: &[BinExt192], b: &[BinExt192], c: &[BinExt192]) -> [BinExt192; 3] {
            let pairs = a.len() / 2;
            let (mut c0, mut c2, mut c3) = (zero(), zero(), zero());
            let mut j = 0;
            while j + W <= pairs {
                let (ae, ao) = unsafe { load_pairs(a.as_ptr().add(2 * j)) };
                let (be, bo) = unsafe { load_pairs(b.as_ptr().add(2 * j)) };
                let (ce, co) = unsafe { load_pairs(c.as_ptr().add(2 * j)) };
                let (xa, xb, xc) = (vmul_x(vxor(ae, ao)), vmul_x(vxor(be, bo)), vmul_x(vxor(ce, co)));
                c0 = add(c0, vmul(reduce(vmul(ae, &pre(be))), &pre(ce)));
                c2 = add(c2, vmul(reduce(vmul(vxor(ae, xa), &pre(vxor(be, xb)))), &pre(vxor(ce, xc))));
                c3 = add(c3, vmul(reduce(vmul(vxor(ao, xa), &pre(vxor(bo, xb)))), &pre(vxor(co, xc))));
                j += W;
            }
            let (mut t0, mut t2, mut t3) = (hsum(c0), hsum(c2), hsum(c3));
            while j < pairs {
                let r = 2 * j..2 * j + 2;
                unsafe {
                    let t = super::product3_pair_with::<N>(&a[r.clone()], &b[r.clone()], &c[r]);
                    t0 = N::add(t0, t[0]);
                    t2 = N::add(t2, t[1]);
                    t3 = N::add(t3, t[2]);
                }
                j += 1;
            }
            unsafe { [N::reduce(t0), N::reduce(t2), N::reduce(t3)] }
        }

        /// Folds `1..k` of one fiber whose `2^(k-1)` symbols after fold 0 are in `buf`, in place;
        /// `g[t]` is fold `t`'s factor at the fiber's first pair.
        #[inline]
        #[target_feature(enable = $feat)]
        unsafe fn fiber_rest(plan: &FiberFold<BinExt192>, g: &[BinExt192], buf: &mut [BinExt192]) -> BinExt192 {
            let p = buf.as_mut_ptr();
            for t in 1..plan.k {
                let lo = &plan.lo[t];
                let pairs = lo.len();
                let gv = splat(&g[t]);
                let mut q = 0;
                // Pairs `q .. q + W` read symbols `2 q .. 2 q + 2 W` and write `q .. q + W`, which the
                // pairs before them have read.
                while q + W <= pairs {
                    let (e, o) = unsafe { load_pairs(p.add(2 * q)) };
                    let f = vxor(gv, unsafe { load(lo.as_ptr().add(q)) });
                    let out = vxor(e, reduce(vmul(vxor(e, o), &pre(f))));
                    unsafe { store(p.add(q), out) };
                    q += W;
                }
                while q < pairs {
                    let (lo_s, hi_s) = (buf[2 * q], buf[2 * q + 1]);
                    buf[q] = lo_s.xor(&unsafe { N::reduce(N::mul(&g[t].xor(&lo[q]), &lo_s.xor(&hi_s))) });
                    q += 1;
                }
            }
            buf[0]
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn fold_fibers_gf64(plan: &FiberFold<BinExt192>, first: usize, code: &[GF2_64], dst: &mut [BinExt192]) {
            let k = plan.k;
            if (1usize << (k - 1)) < W {
                // Fold 0 of a fiber of fewer than `2 W` symbols does not fill a vector.
                return unsafe { super::pclmul_avx2::fold_fibers_gf64(plan, first, code, dst) };
            }
            assert_eq!(code.len(), dst.len() << k);
            let mut g = Vec::with_capacity(k);
            for t in 0..k {
                g.push(plan.at_fiber(t, first));
            }
            let mut buf = vec![BinExt192::ZERO; 1 << (k - 1)];
            let lo0 = &plan.lo[0];
            for i in 0..dst.len() {
                let fiber = &code[i << k..(i + 1) << k];
                let gv = splat(&g[0]);
                for q in (0..lo0.len()).step_by(W) {
                    let (e, o) = unsafe { load_g_pairs(fiber.as_ptr().add(2 * q)) };
                    let f = vxor(gv, unsafe { load(lo0.as_ptr().add(q)) });
                    let mut out = reduce(mul_g(f, gxor(e, o)));
                    out = add_g0(out, e);
                    unsafe { store(buf.as_mut_ptr().add(q), out) };
                }
                dst[i] = unsafe { fiber_rest(plan, &g, &mut buf) };
                if let Some(r) = plan.step(first + i) {
                    for t in 0..k {
                        g[t] = g[t].xor(&plan.run[t][r]);
                    }
                }
            }
        }

        #[target_feature(enable = $feat)]
        pub(super) unsafe fn fold_fibers(plan: &FiberFold<BinExt192>, first: usize, code: &[BinExt192], dst: &mut [BinExt192]) {
            let k = plan.k;
            if (1usize << (k - 1)) < W {
                // Fold 0 of a fiber of fewer than `2 W` symbols does not fill a vector.
                return unsafe { super::pclmul_avx2::fold_fibers(plan, first, code, dst) };
            }
            assert_eq!(code.len(), dst.len() << k);
            let mut g = Vec::with_capacity(k);
            for t in 0..k {
                g.push(plan.at_fiber(t, first));
            }
            let mut buf = vec![BinExt192::ZERO; 1 << (k - 1)];
            let lo0 = &plan.lo[0];
            for i in 0..dst.len() {
                let fiber = &code[i << k..(i + 1) << k];
                let gv = splat(&g[0]);
                for q in (0..lo0.len()).step_by(W) {
                    let (e, o) = unsafe { load_pairs(fiber.as_ptr().add(2 * q)) };
                    let f = vxor(gv, unsafe { load(lo0.as_ptr().add(q)) });
                    let out = vxor(e, reduce(vmul(vxor(e, o), &pre(f))));
                    unsafe { store(buf.as_mut_ptr().add(q), out) };
                }
                dst[i] = unsafe { fiber_rest(plan, &g, &mut buf) };
                if let Some(r) = plan.step(first + i) {
                    for t in 0..k {
                        g[t] = g[t].xor(&plan.run[t][r]);
                    }
                }
            }
        }

        /// One vector of elements through [`load`] and [`store`] (the tests' check of the plane layout).
        #[cfg(test)]
        #[target_feature(enable = $feat)]
        pub(super) unsafe fn round_trip(src: &[BinExt192; W]) -> [BinExt192; W] {
            let mut out = [BinExt192::ZERO; W];
            unsafe { store(out.as_mut_ptr(), load(src.as_ptr())) };
            out
        }
    };
}

/// Eight elements a step on `AVX-512F + AVX-512VL + VPCLMULQDQ`, in word planes: plane `l` of a
/// vector holds limb `l` of its eight elements, so the even elements sit in the low words of the
/// 128-bit lanes and the odd ones in the high words, and `vpclmulqdq` with selector `0x00` (`0x11`)
/// takes the four even (odd) products of a plane pair at once. An unreduced product is three
/// coefficients of the even elements and three of the odd ones; the shift reduction of a pair
/// `(even, odd)` writes plane `l` back in element order. A slice's last `len mod 8` elements (or
/// pairs) run on [`x86_192::Pclmul192`].
#[cfg(target_arch = "x86_64")]
mod avx512 {
    use core::arch::x86_64::*;

    use super::super::avx512_vpclmul::{hxor4_128, reduce_pair_zmm};
    use super::x86_192::Pclmul192 as N;
    use super::{Backend, BinExt192, FiberFold, GF2_64, Limbs};

    /// Eight elements as three word planes.
    type V = [__m512i; 3];
    /// Eight unreduced products: the folded coefficients `0, 1, 2` of the even elements, then of
    /// the odd ones.
    type A = [__m512i; 6];

    /// A right operand with its limb-pair sums `(b_0 + b_1, b_0 + b_2, b_1 + b_2)`.
    #[derive(Clone, Copy)]
    struct Pre {
        b: V,
        s: V,
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn xor3(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        _mm512_ternarylogic_epi64::<0x96>(a, b, c)
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn vxor(a: V, b: V) -> V {
        [_mm512_xor_si512(a[0], b[0]), _mm512_xor_si512(a[1], b[1]), _mm512_xor_si512(a[2], b[2])]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn zero() -> A {
        [_mm512_setzero_si512(); 6]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn add(x: A, y: A) -> A {
        [
            _mm512_xor_si512(x[0], y[0]),
            _mm512_xor_si512(x[1], y[1]),
            _mm512_xor_si512(x[2], y[2]),
            _mm512_xor_si512(x[3], y[3]),
            _mm512_xor_si512(x[4], y[4]),
            _mm512_xor_si512(x[5], y[5]),
        ]
    }

    /// Elements `p .. p + 8` (24 words) as planes.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    unsafe fn load(p: *const BinExt192) -> V {
        let q = p.cast::<u64>();
        // SAFETY: the caller guarantees eight readable elements at `p`.
        let (w0, w1, w2) =
            unsafe { (_mm512_loadu_si512(q.cast()), _mm512_loadu_si512(q.add(8).cast()), _mm512_loadu_si512(q.add(16).cast())) };
        // Plane `l` is words `3 i + l`: those below 16 from `(w0, w1)`, the rest from `w2`.
        let t0 = _mm512_permutex2var_epi64(w0, _mm512_set_epi64(0, 0, 15, 12, 9, 6, 3, 0), w1);
        let t1 = _mm512_permutex2var_epi64(w0, _mm512_set_epi64(0, 0, 0, 13, 10, 7, 4, 1), w1);
        let t2 = _mm512_permutex2var_epi64(w0, _mm512_set_epi64(0, 0, 0, 14, 11, 8, 5, 2), w1);
        [
            _mm512_mask_permutexvar_epi64(t0, 0xC0, _mm512_set_epi64(5, 2, 0, 0, 0, 0, 0, 0), w2),
            _mm512_mask_permutexvar_epi64(t1, 0xE0, _mm512_set_epi64(6, 3, 0, 0, 0, 0, 0, 0), w2),
            _mm512_mask_permutexvar_epi64(t2, 0xE0, _mm512_set_epi64(7, 4, 1, 0, 0, 0, 0, 0), w2),
        ]
    }

    /// Planes back to elements `p .. p + 8`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    unsafe fn store(p: *mut BinExt192, v: V) {
        let q = p.cast::<u64>();
        // Word `j` is plane `j mod 3`'s entry `j / 3`: from `(plane 0, plane 1)`, then plane 2.
        let t0 = _mm512_permutex2var_epi64(v[0], _mm512_set_epi64(10, 2, 0, 9, 1, 0, 8, 0), v[1]);
        let t1 = _mm512_permutex2var_epi64(v[0], _mm512_set_epi64(5, 0, 12, 4, 0, 11, 3, 0), v[1]);
        let t2 = _mm512_permutex2var_epi64(v[0], _mm512_set_epi64(0, 15, 7, 0, 14, 6, 0, 13), v[1]);
        let o0 = _mm512_mask_permutexvar_epi64(t0, 0x24, _mm512_set_epi64(0, 0, 1, 0, 0, 0, 0, 0), v[2]);
        let o1 = _mm512_mask_permutexvar_epi64(t1, 0x49, _mm512_set_epi64(0, 4, 0, 0, 3, 0, 0, 2), v[2]);
        let o2 = _mm512_mask_permutexvar_epi64(t2, 0x92, _mm512_set_epi64(7, 0, 0, 6, 0, 0, 5, 0), v[2]);
        // SAFETY: the caller guarantees eight writable elements at `p`.
        unsafe {
            _mm512_storeu_si512(q.cast(), o0);
            _mm512_storeu_si512(q.add(8).cast(), o1);
            _mm512_storeu_si512(q.add(16).cast(), o2);
        }
    }

    /// Elements `p .. p + 16` as the planes of the even ones and of the odd ones.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    unsafe fn load_pairs(p: *const BinExt192) -> (V, V) {
        // SAFETY: the caller guarantees sixteen readable elements at `p`.
        let (a, b) = unsafe { (load(p), load(p.add(8))) };
        let even = _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0);
        let odd = _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1);
        (
            [
                _mm512_permutex2var_epi64(a[0], even, b[0]),
                _mm512_permutex2var_epi64(a[1], even, b[1]),
                _mm512_permutex2var_epi64(a[2], even, b[2]),
            ],
            [
                _mm512_permutex2var_epi64(a[0], odd, b[0]),
                _mm512_permutex2var_epi64(a[1], odd, b[1]),
                _mm512_permutex2var_epi64(a[2], odd, b[2]),
            ],
        )
    }

    /// Eight `GF(2^64)` scalars at `p`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    unsafe fn load_g(p: *const GF2_64) -> __m512i {
        // SAFETY: the caller guarantees eight readable scalars at `p`.
        unsafe { _mm512_loadu_si512(p.cast()) }
    }

    /// Scalars `p .. p + 16`, the even ones and the odd ones.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    unsafe fn load_g_pairs(p: *const GF2_64) -> (__m512i, __m512i) {
        // SAFETY: the caller guarantees sixteen readable scalars at `p`.
        let (a, b) = unsafe { (load_g(p), load_g(p.add(8))) };
        (
            _mm512_permutex2var_epi64(a, _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0), b),
            _mm512_permutex2var_epi64(a, _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1), b),
        )
    }

    /// One element in all eight places.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn splat(e: &BinExt192) -> V {
        [_mm512_set1_epi64(e.0[0].0 as i64), _mm512_set1_epi64(e.0[1].0 as i64), _mm512_set1_epi64(e.0[2].0 as i64)]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn pre(b: V) -> Pre {
        Pre { b, s: [_mm512_xor_si512(b[0], b[1]), _mm512_xor_si512(b[0], b[2]), _mm512_xor_si512(b[1], b[2])] }
    }

    /// The four products of the elements whose words `IMM` selects, folded, unreduced.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn half<const IMM: i32>(a: &V, sa: &V, b: &Pre) -> [__m512i; 3] {
        let p0 = _mm512_clmulepi64_epi128::<IMM>(a[0], b.b[0]);
        let p1 = _mm512_clmulepi64_epi128::<IMM>(a[1], b.b[1]);
        let p2 = _mm512_clmulepi64_epi128::<IMM>(a[2], b.b[2]);
        let m01 = _mm512_clmulepi64_epi128::<IMM>(sa[0], b.s[0]);
        let m02 = _mm512_clmulepi64_epi128::<IMM>(sa[1], b.s[1]);
        let m12 = _mm512_clmulepi64_epi128::<IMM>(sa[2], b.s[2]);
        [_mm512_xor_si512(xor3(p0, p1, p2), m12), xor3(p0, m01, m12), xor3(p0, p1, m02)]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn vmul(a: V, b: &Pre) -> A {
        let sa = [_mm512_xor_si512(a[0], a[1]), _mm512_xor_si512(a[0], a[2]), _mm512_xor_si512(a[1], a[2])];
        let e = half::<0x00>(&a, &sa, b);
        let o = half::<0x11>(&a, &sa, b);
        [e[0], e[1], e[2], o[0], o[1], o[2]]
    }

    /// `a_i s_i` for eight scalars `s`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn mul_g(a: V, s: __m512i) -> A {
        [
            _mm512_clmulepi64_epi128::<0x00>(a[0], s),
            _mm512_clmulepi64_epi128::<0x00>(a[1], s),
            _mm512_clmulepi64_epi128::<0x00>(a[2], s),
            _mm512_clmulepi64_epi128::<0x11>(a[0], s),
            _mm512_clmulepi64_epi128::<0x11>(a[1], s),
            _mm512_clmulepi64_epi128::<0x11>(a[2], s),
        ]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn reduce(x: A) -> V {
        [reduce_pair_zmm(x[0], x[3]), reduce_pair_zmm(x[1], x[4]), reduce_pair_zmm(x[2], x[5])]
    }

    /// The sum of the eight products, as the narrow backend's accumulator.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn hsum(x: A) -> [__m128i; 3] {
        [
            hxor4_128(_mm512_xor_si512(x[0], x[3])),
            hxor4_128(_mm512_xor_si512(x[1], x[4])),
            hxor4_128(_mm512_xor_si512(x[2], x[5])),
        ]
    }

    /// Elements a step.
    const W: usize = 8;

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn gxor(a: __m512i, b: __m512i) -> __m512i {
        _mm512_xor_si512(a, b)
    }

    /// `v + g`, the scalars `g` in `GF(2^64)`: plane 0 only.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn add_g0(v: V, g: __m512i) -> V {
        [_mm512_xor_si512(v[0], g), v[1], v[2]]
    }

    /// Eight elements times `X` of `GF(2^64)`, limb by limb.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn vmul_x(v: V) -> V {
        #[inline]
        #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
        fn mx(x: __m512i) -> __m512i {
            let carry = _mm512_and_si512(_mm512_srai_epi64::<63>(x), _mm512_set1_epi64(crate::gf64::MOD_POLY_LOW as i64));
            _mm512_xor_si512(_mm512_slli_epi64::<1>(x), carry)
        }
        [mx(v[0]), mx(v[1]), mx(v[2])]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn load_tw(tw: &[u64; W]) -> __m512i {
        // SAFETY: `tw` is eight words.
        unsafe { _mm512_loadu_si512(tw.as_ptr().cast()) }
    }

    #[inline(always)]
    fn twiddle(lut: &[[GF2_64; 256]; 4], j: usize) -> u64 {
        let jb = (j as u32).to_le_bytes();
        lut[0][jb[0] as usize].0 ^ lut[1][jb[1] as usize].0 ^ lut[2][jb[2] as usize].0 ^ lut[3][jb[3] as usize].0
    }

    wide_kernels!("avx512f,avx512vl,vpclmulqdq");
}

/// Two elements a step on `VPCLMULQDQ + AVX2` (a CPU with 256-bit `vpclmulqdq` and no AVX-512),
/// one element a 128-bit lane, read where it lies: a vector is three registers holding its
/// elements' limbs `(0, 1)`, `(1, 2)` and `2`, each lane loaded straight from its element (no
/// shuffle crosses a lane). The six carryless products of two elements are six `vpclmulqdq`:
/// selectors `0x00` and `0x11` on the `(0, 1)` registers and on their sums with the `(1, 2)`
/// ones (`a_0 + a_1`, `a_1 + a_2`), `0x00` on limb 2 and on `limb 0 + limb 2`. An unreduced
/// product is three coefficients a lane; the shift reduction of `(c_0, c_1)` is a lane's limbs
/// `(0, 1)` in place. A slice's last element (or pair) runs on [`x86_192::Pclmul192`].
#[cfg(target_arch = "x86_64")]
mod vpclmul {
    use core::arch::x86_64::*;

    use super::x86_192::Pclmul192 as N;
    use super::{Backend, BinExt192, FiberFold, GF2_64, Limbs};

    /// Elements a step.
    const W: usize = 2;
    /// Two elements: limbs `(0, 1)`, limbs `(1, 2)`, limb 2 in the low word (the high word of the
    /// third register is never read).
    type V = [__m256i; 3];
    /// Two unreduced products: the folded coefficients `0, 1, 2`, one product a lane.
    type A = [__m256i; 3];

    /// A right operand: its limbs `(0, 1)` and `2`, and the sums `(b_0 + b_1, b_1 + b_2)` and
    /// `b_0 + b_2`.
    #[derive(Clone, Copy)]
    struct Pre {
        b01: __m256i,
        b2: __m256i,
        sb: __m256i,
        tb: __m256i,
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn vxor(a: V, b: V) -> V {
        [_mm256_xor_si256(a[0], b[0]), _mm256_xor_si256(a[1], b[1]), _mm256_xor_si256(a[2], b[2])]
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn gxor(a: __m256i, b: __m256i) -> __m256i {
        _mm256_xor_si256(a, b)
    }

    /// `v + g`, the scalars `g` in `GF(2^64)` (low word of each lane, the high word zero): limb 0.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn add_g0(v: V, g: __m256i) -> V {
        [_mm256_xor_si256(v[0], g), v[1], v[2]]
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn zero() -> A {
        [_mm256_setzero_si256(); 3]
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn add(x: A, y: A) -> A {
        [_mm256_xor_si256(x[0], y[0]), _mm256_xor_si256(x[1], y[1]), _mm256_xor_si256(x[2], y[2])]
    }

    /// The elements at `a` (low lane) and `b` (high lane).
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    unsafe fn load2(a: *const BinExt192, b: *const BinExt192) -> V {
        let (a, b) = (a.cast::<u64>(), b.cast::<u64>());
        // SAFETY: the caller guarantees one readable element (three words) at each pointer; the
        // loads read words `0..2`, `1..3` and `2`.
        unsafe {
            [
                _mm256_set_m128i(_mm_loadu_si128(b.cast()), _mm_loadu_si128(a.cast())),
                _mm256_set_m128i(_mm_loadu_si128(b.add(1).cast()), _mm_loadu_si128(a.add(1).cast())),
                _mm256_set_m128i(_mm_loadl_epi64(b.add(2).cast()), _mm_loadl_epi64(a.add(2).cast())),
            ]
        }
    }

    /// Elements `p .. p + 2`.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    unsafe fn load(p: *const BinExt192) -> V {
        // SAFETY: the caller guarantees two readable elements at `p`.
        unsafe { load2(p, p.add(1)) }
    }

    /// Elements `p .. p + 4` as the even ones and the odd ones.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    unsafe fn load_pairs(p: *const BinExt192) -> (V, V) {
        // SAFETY: the caller guarantees four readable elements at `p`.
        unsafe { (load2(p, p.add(2)), load2(p.add(1), p.add(3))) }
    }

    /// Limbs `(0, 1)` and `2` of each lane to elements `p .. p + 2`.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    unsafe fn store(p: *mut BinExt192, v: V) {
        let q = p.cast::<u64>();
        // SAFETY: the caller guarantees two writable elements (six words) at `p`.
        unsafe {
            _mm_storeu_si128(q.cast(), _mm256_castsi256_si128(v[0]));
            _mm_storel_epi64(q.add(2).cast(), _mm256_castsi256_si128(v[2]));
            _mm_storeu_si128(q.add(3).cast(), _mm256_extracti128_si256::<1>(v[0]));
            _mm_storel_epi64(q.add(5).cast(), _mm256_extracti128_si256::<1>(v[2]));
        }
    }

    /// The scalars at `a` and `b`, each in the low word of its lane.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    unsafe fn load_g2(a: *const GF2_64, b: *const GF2_64) -> __m256i {
        // SAFETY: the caller guarantees one readable scalar at each pointer.
        unsafe { _mm256_set_m128i(_mm_loadl_epi64(b.cast()), _mm_loadl_epi64(a.cast())) }
    }

    /// Two `GF(2^64)` scalars at `p`.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    unsafe fn load_g(p: *const GF2_64) -> __m256i {
        // SAFETY: the caller guarantees two readable scalars at `p`.
        unsafe { load_g2(p, p.add(1)) }
    }

    /// Scalars `p .. p + 4`, the even ones and the odd ones.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    unsafe fn load_g_pairs(p: *const GF2_64) -> (__m256i, __m256i) {
        // SAFETY: the caller guarantees four readable scalars at `p`.
        unsafe { (load_g2(p, p.add(2)), load_g2(p.add(1), p.add(3))) }
    }

    /// Two elements times `X` of `GF(2^64)`, word by word of each register.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn vmul_x(v: V) -> V {
        #[inline]
        #[target_feature(enable = "vpclmulqdq,avx2")]
        fn mx(x: __m256i) -> __m256i {
            let carry = _mm256_and_si256(_mm256_cmpgt_epi64(_mm256_setzero_si256(), x), _mm256_set1_epi64x(crate::gf64::MOD_POLY_LOW as i64));
            _mm256_xor_si256(_mm256_slli_epi64::<1>(x), carry)
        }
        [mx(v[0]), mx(v[1]), mx(v[2])]
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn load_tw(tw: &[u64; W]) -> __m256i {
        // SAFETY: `tw` is two words.
        unsafe { _mm256_set_m128i(_mm_loadl_epi64(tw.as_ptr().add(1).cast()), _mm_loadl_epi64(tw.as_ptr().cast())) }
    }

    /// One element in both lanes.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn splat(e: &BinExt192) -> V {
        let p = e.0.as_ptr().cast::<u64>();
        // SAFETY: `e` is three contiguous words.
        unsafe {
            [
                _mm256_broadcastsi128_si256(_mm_loadu_si128(p.cast())),
                _mm256_broadcastsi128_si256(_mm_loadu_si128(p.add(1).cast())),
                _mm256_broadcastsi128_si256(_mm_loadl_epi64(p.add(2).cast())),
            ]
        }
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn pre(b: V) -> Pre {
        Pre { b01: b[0], b2: b[2], sb: _mm256_xor_si256(b[0], b[1]), tb: _mm256_xor_si256(b[0], b[2]) }
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn vmul(a: V, b: &Pre) -> A {
        let sa = _mm256_xor_si256(a[0], a[1]);
        let ta = _mm256_xor_si256(a[0], a[2]);
        let p0 = _mm256_clmulepi64_epi128::<0x00>(a[0], b.b01);
        let p1 = _mm256_clmulepi64_epi128::<0x11>(a[0], b.b01);
        let p2 = _mm256_clmulepi64_epi128::<0x00>(a[2], b.b2);
        let m01 = _mm256_clmulepi64_epi128::<0x00>(sa, b.sb);
        let m12 = _mm256_clmulepi64_epi128::<0x11>(sa, b.sb);
        let m02 = _mm256_clmulepi64_epi128::<0x00>(ta, b.tb);
        let p01 = _mm256_xor_si256(p0, p1);
        [
            _mm256_xor_si256(_mm256_xor_si256(p01, p2), m12),
            _mm256_xor_si256(_mm256_xor_si256(p0, m01), m12),
            _mm256_xor_si256(p01, m02),
        ]
    }

    /// `a_i s_i` for two scalars `s` (the low word of each lane).
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn mul_g(a: V, s: __m256i) -> A {
        [
            _mm256_clmulepi64_epi128::<0x00>(a[0], s),
            _mm256_clmulepi64_epi128::<0x01>(a[0], s),
            _mm256_clmulepi64_epi128::<0x00>(a[2], s),
        ]
    }

    /// Per lane, the 128-bit coefficients `a` and `b` reduced: `[r_a, r_b]`
    /// ([`super::super::x86_simd::reduce_pair_shifts`] on 256 bits).
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn reduce_pair(a: __m256i, b: __m256i) -> __m256i {
        let l = _mm256_unpacklo_epi64(a, b);
        let h = _mm256_unpackhi_epi64(a, b);
        let g = _mm256_xor_si256(
            _mm256_xor_si256(h, _mm256_srli_epi64::<63>(h)),
            _mm256_xor_si256(_mm256_srli_epi64::<61>(h), _mm256_srli_epi64::<60>(h)),
        );
        let lg = _mm256_xor_si256(l, g);
        let g1 = _mm256_xor_si256(_mm256_slli_epi64::<1>(g), _mm256_slli_epi64::<3>(g));
        _mm256_xor_si256(_mm256_xor_si256(lg, g1), _mm256_slli_epi64::<4>(g))
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn reduce(x: A) -> V {
        let r01 = reduce_pair(x[0], x[1]);
        let r22 = reduce_pair(x[2], x[2]);
        [r01, _mm256_unpackhi_epi64(r01, r22), r22]
    }

    /// The sum of the two products, as the narrow backend's accumulator.
    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn hsum(x: A) -> [__m128i; 3] {
        [
            _mm_xor_si128(_mm256_castsi256_si128(x[0]), _mm256_extracti128_si256::<1>(x[0])),
            _mm_xor_si128(_mm256_castsi256_si128(x[1]), _mm256_extracti128_si256::<1>(x[1])),
            _mm_xor_si128(_mm256_castsi256_si128(x[2]), _mm256_extracti128_si256::<1>(x[2])),
        ]
    }

    #[inline(always)]
    fn twiddle(lut: &[[GF2_64; 256]; 4], j: usize) -> u64 {
        let jb = (j as u32).to_le_bytes();
        lut[0][jb[0] as usize].0 ^ lut[1][jb[1] as usize].0 ^ lut[2][jb[2] as usize].0 ^ lut[3][jb[3] as usize].0
    }

    wide_kernels!("vpclmulqdq,avx2");
}

#[cfg(target_arch = "aarch64")]
mod arm_192 {
    use core::arch::aarch64::*;

    use super::super::arm_simd::reduce_pair_arm;
    use super::{Backend, BinExt192, GF2_64};

    #[inline(always)]
    unsafe fn v(x: u128) -> uint64x2_t {
        // SAFETY: a little-endian `u128` has the bit layout of `uint64x2_t` (`(lo, hi)`).
        unsafe { core::mem::transmute(x) }
    }

    /// `PMULL` (`vmull_p64`) products in 128-bit vector accumulators, shift reductions.
    pub(super) struct Pmull192;

    impl Backend for Pmull192 {
        type E = BinExt192;
        type Acc = [uint64x2_t; 3];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            // SAFETY: every `Pmull192` entry point has enabled NEON and PMULL.
            [unsafe { vdupq_n_u64(0) }; 3]
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            // SAFETY: as above.
            unsafe { [veorq_u64(x[0], y[0]), veorq_u64(x[1], y[1]), veorq_u64(x[2], y[2])] }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt192, b: &BinExt192) -> Self::Acc {
            let (a0, a1, a2) = (a.0[0].0, a.0[1].0, a.0[2].0);
            let (b0, b1, b2) = (b.0[0].0, b.0[1].0, b.0[2].0);
            // SAFETY: as above.
            unsafe {
                let p0 = v(vmull_p64(a0, b0));
                let p1 = v(vmull_p64(a1, b1));
                let p2 = v(vmull_p64(a2, b2));
                let m01 = v(vmull_p64(a0 ^ a1, b0 ^ b1));
                let m02 = v(vmull_p64(a0 ^ a2, b0 ^ b2));
                let m12 = v(vmull_p64(a1 ^ a2, b1 ^ b2));
                let p01 = veorq_u64(p0, p1);
                [veorq_u64(veorq_u64(p01, p2), m12), veorq_u64(veorq_u64(p0, m01), m12), veorq_u64(p01, m02)]
            }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt192, s: u64) -> Self::Acc {
            // SAFETY: as above.
            unsafe { [v(vmull_p64(a.0[0].0, s)), v(vmull_p64(a.0[1].0, s)), v(vmull_p64(a.0[2].0, s))] }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt192) -> Self::Acc {
            // SAFETY: as above.
            unsafe {
                let s0 = v(vmull_p64(a.0[0].0, a.0[0].0));
                let s1 = v(vmull_p64(a.0[1].0, a.0[1].0));
                let s2 = v(vmull_p64(a.0[2].0, a.0[2].0));
                [s0, s2, veorq_u64(s1, s2)]
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt192 {
            // SAFETY: as above; one 16-byte store into `out[0..2]`.
            unsafe {
                let r01 = reduce_pair_arm(x[0], x[1]);
                let r2 = reduce_pair_arm(x[2], x[2]);
                let mut out = [0u64; 2];
                vst1q_u64(out.as_mut_ptr(), r01);
                BinExt192([GF2_64(out[0]), GF2_64(out[1]), GF2_64(vgetq_lane_u64::<0>(r2))])
            }
        }
    }
}

#[cfg(target_arch = "aarch64")]
kernels!(pmull, BinExt192, arm_192::Pmull192, "aes");

/// Run a kernel on the best backend of this CPU ([`simd_level`]).
macro_rules! dispatch192 {
    ($f:ident($($arg:expr),*)) => {{
        #[cfg(target_arch = "x86_64")]
        match simd_level() {
            // SAFETY: AVX-512F, AVX-512VL, and VPCLMULQDQ were detected.
            SimdLevel::Avx512Vpclmul => return unsafe { avx512::$f($($arg),*) },
            // SAFETY: VPCLMULQDQ and AVX2 were detected.
            SimdLevel::VpclmulAvx2 => return unsafe { vpclmul::$f($($arg),*) },
            // SAFETY: PCLMULQDQ and AVX2 were detected.
            SimdLevel::PclmulAvx2 => return unsafe { pclmul_avx2::$f($($arg),*) },
            // SAFETY: PCLMULQDQ was detected.
            SimdLevel::Pclmul => return unsafe { pclmul::$f($($arg),*) },
            SimdLevel::Portable => {}
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            // SAFETY: PMULL was detected.
            return unsafe { pmull::$f($($arg),*) };
        }
        #[allow(unreachable_code)]
        // SAFETY: the portable backend needs no CPU feature.
        unsafe { portable::$f($($arg),*) }
    }};
}

#[cfg(target_arch = "x86_64")]
singles!(BinExt192, x86_192::Pclmul192Single, (), dispatch192);
#[cfg(target_arch = "aarch64")]
singles!(BinExt192, (), arm_192::Pmull192, dispatch192);
#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
singles!(BinExt192, (), (), dispatch192);

impl BinExt192 {
    pub const ZERO: Self = Self([GF2_64::ZERO; 3]);
    pub const ONE: Self = Self([GF2_64::ONE, GF2_64::ZERO, GF2_64::ZERO]);
    pub const Z: Self = Self([GF2_64::ZERO, GF2_64::ONE, GF2_64::ZERO]);

    #[inline(always)]
    pub const fn from_gf64(c: GF2_64) -> Self {
        Self([c, GF2_64::ZERO, GF2_64::ZERO])
    }

    /// Multiply by a `GF(2^64)` scalar (3 carryless products).
    #[inline(always)]
    pub fn mul_gf64(self, s: GF2_64) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 3);
        mul_gf64_1(&self, s)
    }

    /// `self * c` for a polynomial `c` in `GF(2)[X]` of degree below 8, by shifts (as
    /// [`BinExt`]'s small nodes).
    #[inline(always)]
    fn mul_small(self, c: u64) -> Self {
        debug_assert!(c < 1 << 8);
        let (mut lo, mut hi) = ([0u64; 3], [0u64; 3]);
        let mut m = c;
        while m != 0 {
            let k = m.trailing_zeros();
            for l in 0..3 {
                lo[l] ^= self.0[l].0 << k;
                if k != 0 {
                    hi[l] ^= self.0[l].0 >> (64 - k);
                }
            }
            m &= m - 1;
        }
        Self(core::array::from_fn(|l| GF2_64(lo[l] ^ hi[l] ^ (hi[l] << 1) ^ (hi[l] << 3) ^ (hi[l] << 4))))
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtSquare, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 3);
        square1(&self)
    }

    /// `self^(2^(64 k))`, the Frobenius automorphism over `GF(2^64)`.
    pub fn frobenius(self, k: usize) -> Self {
        let m = &frobenius_matrices()[k % 3];
        let mut out = [0u128; 3];
        for (ci, row) in self.0.iter().zip(m) {
            for (o, mij) in out.iter_mut().zip(row) {
                *o ^= clmul_u64(ci.0, mij.0);
            }
        }
        Self(out.map(|v| GF2_64(reduce128(v))))
    }

    /// `self^q self^(q^2)`, `q = 2^64`: the norm over `GF(2^64)` divided by `self`.
    fn conjugate_product(self) -> Self {
        self.frobenius(1) * self.frobenius(2)
    }

    /// The norm `self^(1 + q + q^2)` to `GF(2^64)`.
    pub fn norm(self) -> GF2_64 {
        (self * self.conjugate_product()).0[0]
    }

    /// Multiplicative inverse (`0^-1 = 0`) through the norm to `GF(2^64)`.
    pub fn inverse(self) -> Self {
        if self == Self::ZERO {
            return Self::ZERO;
        }
        let conj = self.conjugate_product();
        let n = (self * conj).0[0];
        conj.mul_gf64(n.inverse())
    }

    /// Bit `k` (`0..192`) in the `F_2`-basis `X^b Z^d` (`k = 64 d + b`).
    #[inline(always)]
    pub const fn bit(self, k: usize) -> u64 {
        (self.0[k / 64].0 >> (k % 64)) & 1
    }

    /// Multiply by `X` in `GF(2^64)` on every limb, no carryless product.
    #[inline(always)]
    pub const fn mul_x(self) -> Self {
        #[inline(always)]
        const fn mx(v: u64) -> u64 {
            let mask = ((v as i64) >> 63) as u64;
            (v << 1) ^ (mask & crate::gf64::MOD_POLY_LOW)
        }
        Self([GF2_64(mx(self.0[0].0)), GF2_64(mx(self.0[1].0)), GF2_64(mx(self.0[2].0))])
    }

    /// Multiply by `Z` modulo `Z^3 + Z + 1`, no carryless product.
    #[inline(always)]
    pub const fn mul_z(self) -> Self {
        Self([self.0[2], GF2_64(self.0[0].0 ^ self.0[2].0), self.0[1]])
    }

    /// The `k`-th `F_2`-basis element (`k = 64 d + b`).
    #[inline(always)]
    pub const fn basis(k: usize) -> Self {
        let mut limbs = [GF2_64::ZERO; 3];
        limbs[k / 64] = GF2_64(1u64 << (k % 64));
        Self(limbs)
    }

    #[inline(always)]
    pub fn to_bytes(self) -> [u8; BIN_EXT192_BYTES] {
        let mut out = [0u8; BIN_EXT192_BYTES];
        for (chunk, c) in out.chunks_exact_mut(8).zip(self.0) {
            chunk.copy_from_slice(&c.to_bytes());
        }
        out
    }

    #[inline(always)]
    pub fn from_bytes(bytes: &[u8; BIN_EXT192_BYTES]) -> Self {
        let mut out = [GF2_64::ZERO; 3];
        for (o, chunk) in out.iter_mut().zip(bytes.chunks_exact(8)) {
            *o = GF2_64::from_bytes(chunk.try_into().unwrap());
        }
        Self(out)
    }
}

/// `frob[k][i] = (Z^i)^(q^k)`, `q = 2^64`, `k, i < 3`.
fn frobenius_matrices() -> &'static [[[GF2_64; 3]; 3]; 3] {
    static TAB: OnceLock<[[[GF2_64; 3]; 3]; 3]> = OnceLock::new();
    TAB.get_or_init(|| {
        let pow_q = |mut a: BinExt192| {
            for _ in 0..64 {
                a = a.square();
            }
            a
        };
        let mut table = [[[GF2_64::ZERO; 3]; 3]; 3];
        let mut zqk = BinExt192::Z;
        for row in &mut table {
            let mut power = BinExt192::ONE;
            for entry in row.iter_mut() {
                *entry = power.0;
                power *= zqk;
            }
            zqk = pow_q(zqk);
        }
        table
    })
}

impl Add for BinExt192 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([self.0[0] ^ rhs.0[0], self.0[1] ^ rhs.0[1], self.0[2] ^ rhs.0[2]])
    }
}

impl Sub for BinExt192 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl BitXor for BinExt192 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl Neg for BinExt192 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self
    }
}

impl Mul for BinExt192 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 6);
        mul1(&self, &rhs)
    }
}

impl AddAssign for BinExt192 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        for (a, b) in self.0.iter_mut().zip(rhs.0) {
            *a ^= b;
        }
    }
}

impl SubAssign for BinExt192 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self += rhs;
    }
}

impl BitXorAssign for BinExt192 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        *self += rhs;
    }
}

impl MulAssign for BinExt192 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl core::iter::Sum for BinExt192 {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl core::iter::Product for BinExt192 {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl dsig_field::Field for BinExt192 {
    const ZERO: Self = BinExt192::ZERO;
    const ONE: Self = BinExt192::ONE;

    #[inline]
    fn inverse(self) -> Self {
        BinExt192::inverse(self)
    }

    #[inline(always)]
    fn square(self) -> Self {
        BinExt192::square(self)
    }

    #[inline(always)]
    fn domain_node(i: u64) -> Self {
        BinExt192::from_gf64(GF2_64(i))
    }

    #[inline(always)]
    fn mul_node(self, i: u64) -> Self {
        if i < 1 << 8 { self.mul_small(i) } else { self.mul_gf64(GF2_64(i)) }
    }

    #[inline]
    fn fold_pairs(src: &[Self], r: Self, dst: &mut [Self]) {
        assert_eq!(src.len(), 2 * dst.len());
        count_products(dst.len(), 0);
        dispatch192!(fold(src, r, dst))
    }

    #[inline]
    fn pair_products(a: &[Self], b: &[Self]) -> [Self; 3] {
        assert!(a.len() == b.len() && a.len().is_multiple_of(2));
        count_products(3 * (a.len() / 2), 0);
        dispatch192!(pair_products(a, b))
    }

    #[inline]
    fn pair_products_c02(a: &[Self], b: &[Self]) -> [Self; 2] {
        assert!(a.len() == b.len() && a.len().is_multiple_of(2));
        count_products(2 * (a.len() / 2), 0);
        dispatch192!(pair_products_c02(a, b))
    }

    #[inline]
    fn scale_into(s: Self, src: &[Self], dst: &mut [Self]) {
        assert_eq!(src.len(), dst.len());
        count_products(dst.len(), 0);
        dispatch192!(scale(s, src, dst))
    }

    #[inline]
    fn mul_add_into(s: Self, src: &[Self], dst: &mut [Self]) {
        assert_eq!(src.len(), dst.len());
        count_products(dst.len(), 0);
        dispatch192!(mul_add(s, src, dst))
    }

    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }

    #[inline(always)]
    fn absorb_bytes(&self, sponge: &mut dsig_field::keccak::Sponge) {
        sponge.absorb(&self.to_bytes());
    }
}

impl dsig_field::FromXof for BinExt192 {
    #[inline]
    fn from_channel<C: dsig_field::WordChannel + ?Sized>(channel: &mut C) -> Self {
        let c0 = GF2_64(channel.draw_word());
        let c1 = GF2_64(channel.draw_word());
        BinExt192([c0, c1, GF2_64(channel.draw_word())])
    }
}

/// Count `products` products in the field (6 carryless each) and `scalars` by `GF(2^64)` (3 each).
#[inline(always)]
fn count_products(products: usize, scalars: usize) {
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, products as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, scalars as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, (6 * products + 3 * scalars) as u64);
}

impl ChallengeField for BinExt192 {
    const WORDS: usize = 3;
    const BITS: usize = 192;
    const BYTES: usize = BIN_EXT192_BYTES;
    const Y: Self = BinExt192::Z;
    /// `X^3 + Z` (Lean `Dsig.Spine.IntMulOrder.F192.generator`, `ofWords 8 1 0`).
    const GENERATOR: Self = BinExt192([GF2_64(8), GF2_64(1), GF2_64(0)]);
    /// `2^192 - 1` (Lean `Dsig.Spine.IntMulOrder.F192.orderFactors`).
    const ORDER_FACTORS: &'static [(u128, u32)] = &[
        (3, 2),
        (5, 1),
        (7, 1),
        (13, 1),
        (17, 1),
        (97, 1),
        (193, 1),
        (241, 1),
        (257, 1),
        (641, 1),
        (673, 1),
        (65537, 1),
        (6700417, 1),
        (22253377, 1),
        (18446744069414584321, 1),
    ];
    type Bits<T: Copy> = [T; 192];
    type Bytes = [u8; BIN_EXT192_BYTES];

    #[inline(always)]
    fn bits_array<T: Copy>(fill: T) -> [T; 192] {
        [fill; 192]
    }

    #[inline(always)]
    fn to_bytes(self) -> [u8; BIN_EXT192_BYTES] {
        BinExt192::to_bytes(self)
    }

    #[inline(always)]
    fn from_bytes(bytes: &[u8]) -> Self {
        BinExt192::from_bytes(bytes.try_into().expect("24 bytes"))
    }

    #[inline(always)]
    fn words(&self) -> &[GF2_64] {
        &self.0
    }

    #[inline(always)]
    fn words_mut(&mut self) -> &mut [GF2_64] {
        &mut self.0
    }

    #[inline(always)]
    fn from_words(words: &[GF2_64]) -> Self {
        BinExt192(words.try_into().expect("3 words"))
    }

    #[inline(always)]
    fn from_gf64(c: GF2_64) -> Self {
        BinExt192::from_gf64(c)
    }

    #[inline(always)]
    fn mul_gf64(self, s: GF2_64) -> Self {
        BinExt192::mul_gf64(self, s)
    }

    #[inline(always)]
    fn basis(k: usize) -> Self {
        BinExt192::basis(k)
    }

    #[inline(always)]
    fn bit(self, k: usize) -> u64 {
        BinExt192::bit(self, k)
    }

    #[inline(always)]
    fn mul_x(self) -> Self {
        BinExt192::mul_x(self)
    }

    #[inline(always)]
    fn mul_y(self) -> Self {
        BinExt192::mul_z(self)
    }

    #[inline]
    fn frobenius(self, k: usize) -> Self {
        BinExt192::frobenius(self, k)
    }

    #[inline]
    fn norm(self) -> GF2_64 {
        BinExt192::norm(self)
    }

    fn dot(a: &[Self], b: &[Self]) -> Self {
        assert_eq!(a.len(), b.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 6 * a.len() as u64);
        dispatch192!(dot(a, b))
    }

    fn dot_gf64(a: &[Self], b: &[GF2_64]) -> Self {
        assert_eq!(a.len(), b.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 3 * a.len() as u64);
        dispatch192!(dot_gf64(a, b))
    }

    fn pair_products_c02_gf64(a: &[Self], b: &[GF2_64]) -> [Self; 2] {
        assert!(a.len() == b.len() && a.len().is_multiple_of(2));
        count_products(0, 2 * (a.len() / 2));
        dispatch192!(pair_products_c02_gf64(a, b))
    }

    fn pair_dot_diff(a0: &[Self], a1: &[Self], b0: &[Self], b1: &[Self]) -> [Self; 2] {
        assert!(a0.len() == a1.len() && a0.len() == b0.len() && a0.len() == b1.len());
        count_products(2 * a0.len(), 0);
        dispatch192!(pair_dot_diff(a0, a1, b0, b1))
    }

    fn pair_dot_diff_gf64(a0: &[Self], a1: &[Self], b0: &[GF2_64], b1: &[GF2_64]) -> [Self; 2] {
        assert!(a0.len() == a1.len() && a0.len() == b0.len() && a0.len() == b1.len());
        count_products(0, 2 * a0.len());
        dispatch192!(pair_dot_diff_gf64(a0, a1, b0, b1))
    }

    fn weighted_pair_products(w: &[Self], a: &[Self], b: &[Self]) -> [Self; 2] {
        assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len());
        count_products(4 * w.len(), 0);
        dispatch192!(weighted_pair_products(w, a, b))
    }

    fn weighted_pair_products_01inf(w: &[Self], a: &[Self], b: &[Self]) -> [Self; 3] {
        assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len());
        count_products(6 * w.len(), 0);
        dispatch192!(weighted_pair_products_01inf(w, a, b))
    }

    fn weighted_zerocheck_t0_tinf(w: &[Self], a: &[Self], b: &[Self], c: &[Self]) -> [Self; 2] {
        assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len() && c.len() == 2 * w.len());
        count_products(4 * w.len(), 0);
        dispatch192!(weighted_zerocheck_t0_tinf(w, a, b, c))
    }

    fn weighted_diff_products(w: &[Self], a: &[Self], b: &[Self]) -> Self {
        assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len());
        count_products(2 * w.len(), 0);
        dispatch192!(weighted_diff_products(w, a, b))
    }

    fn mul_gf64_add_slice(s: Self, src: &[GF2_64], dst: &mut [Self]) {
        assert_eq!(src.len(), dst.len());
        count_products(0, dst.len());
        dispatch192!(mul_gf64_add(s, src, dst))
    }

    fn fold_gf64_slice(src: &[GF2_64], r: Self, dst: &mut [Self]) {
        assert_eq!(src.len(), 2 * dst.len());
        count_products(0, dst.len());
        dispatch192!(fold_gf64(src, r, dst))
    }

    fn fold_pair_slice(src0: &[Self], src1: &[Self], r: Self, dst: &mut [Self]) {
        assert!(src0.len() == dst.len() && src1.len() == dst.len());
        count_products(dst.len(), 0);
        dispatch192!(fold_pair(src0, src1, r, dst))
    }

    fn fold_pair_gf64_slice(src0: &[GF2_64], src1: &[GF2_64], r: Self, dst: &mut [Self]) {
        assert!(src0.len() == dst.len() && src1.len() == dst.len());
        count_products(0, dst.len());
        dispatch192!(fold_pair_gf64(src0, src1, r, dst))
    }

    fn dot2_shared_lhs(a: &[Self], b0: &[Self], b1: &[Self]) -> [Self; 2] {
        assert!(a.len() == b0.len() && a.len() == b1.len());
        count_products(2 * a.len(), 0);
        dispatch192!(dot2_shared_lhs(a, b0, b1))
    }

    fn dot3_shared_lhs(a: &[Self], b0: &[Self], b1: &[Self], b2: &[Self]) -> [Self; 3] {
        assert!(a.len() == b0.len() && a.len() == b1.len() && a.len() == b2.len());
        count_products(3 * a.len(), 0);
        dispatch192!(dot3_shared_lhs(a, b0, b1, b2))
    }

    fn coset_fold_ext_slice(src: &[Self], r: Self, lut: &[[GF2_64; 256]; 4], j_start: usize, dst: &mut [Self]) {
        assert_eq!(src.len(), 2 * dst.len());
        count_products(dst.len(), 0);
        dispatch192!(coset_fold_ext(src, r, lut, j_start, dst))
    }

    fn lerp_gf64_ext_slice(s_a: Self, a: &[GF2_64], s_b: Self, b: &[Self], dst: &mut [Self]) {
        assert!(a.len() == dst.len() && b.len() == dst.len());
        count_products(dst.len(), dst.len());
        dispatch192!(lerp_gf64_ext(s_a, a, s_b, b, dst))
    }

    fn mul_slice(a: &[Self], b: &[Self], dst: &mut [Self]) {
        assert!(a.len() == dst.len() && b.len() == dst.len());
        count_products(dst.len(), 0);
        dispatch192!(mul_slice(a, b, dst))
    }

    fn product3_evals(a: &[Self], b: &[Self], c: &[Self]) -> [Self; 3] {
        assert!(a.len() == b.len() && a.len() == c.len() && a.len().is_multiple_of(2));
        count_products(6 * (a.len() / 2), 0);
        dispatch192!(product3(a, b, c))
    }

    fn fold_fibers_gf64(plan: &FiberFold<Self>, first: usize, code: &[GF2_64], dst: &mut [Self]) {
        assert_eq!(code.len(), dst.len() << plan.k);
        let pairs = dst.len() << (plan.k - 1);
        count_products(pairs - dst.len(), pairs);
        dispatch192!(fold_fibers_gf64(plan, first, code, dst))
    }

    fn fold_fibers(plan: &FiberFold<Self>, first: usize, code: &[Self], dst: &mut [Self]) {
        assert_eq!(code.len(), dst.len() << plan.k);
        count_products((dst.len() << plan.k) - dst.len(), 0);
        dispatch192!(fold_fibers(plan, first, code, dst))
    }

    fn accelerated(state: &dyn crate::pcs::AcceleratedBinProverState) -> &dyn crate::pcs::AcceleratedOpening<Self> {
        state
    }

    fn verify_opening(
        binding: crate::pcs::Binding<'_>,
        params: &crate::pcs::BinPcsParams,
        commitment: &crate::pcs::BinCommitment,
        claims: &[(Vec<Self>, Self)],
        words: Option<&crate::pcs::WordClaim<Self>>,
        proof: &crate::pcs::BinPcsProof<Self>,
        wire: crate::pcs::FiberWire,
        t: &mut crate::BinTranscript,
    ) -> Result<(), crate::pcs::BinPcsError> {
        crate::pcs::verify_replay(binding, params, commitment, claims, words, proof, wire, t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_e(rng: &mut SplitMix64) -> BinExt192 {
        BinExt192([GF2_64(rng.next_u64()), GF2_64(rng.next_u64()), GF2_64(rng.next_u64())])
    }

    /// The product as polynomials over `GF2_64` (schoolbook, the field's own `GF(2^64)` product),
    /// then `Z^4 -> Z^2 + Z` and `Z^3 -> Z + 1`.
    fn schoolbook_mul(a: BinExt192, b: BinExt192) -> BinExt192 {
        let mut c = [GF2_64::ZERO; 5];
        for i in 0..3 {
            for j in 0..3 {
                c[i + j] += a.0[i] * b.0[j];
            }
        }
        for k in (3..5).rev() {
            let t = c[k];
            c[k] = GF2_64::ZERO;
            c[k - 2] += t;
            c[k - 3] += t;
        }
        BinExt192([c[0], c[1], c[2]])
    }

    /// Polynomials over `GF2_64`, lowest coefficient first, without trailing zeros.
    fn trim(mut p: Vec<GF2_64>) -> Vec<GF2_64> {
        while p.last() == Some(&GF2_64::ZERO) {
            p.pop();
        }
        p
    }

    fn poly_rem(a: &[GF2_64], m: &[GF2_64]) -> Vec<GF2_64> {
        let mut r = trim(a.to_vec());
        let lead_inv = m[m.len() - 1].inverse();
        while r.len() >= m.len() {
            let f = r[r.len() - 1] * lead_inv;
            let shift = r.len() - m.len();
            for (i, &mi) in m.iter().enumerate() {
                r[shift + i] += f * mi;
            }
            r = trim(r);
        }
        r
    }

    fn poly_gcd(a: &[GF2_64], b: &[GF2_64]) -> Vec<GF2_64> {
        let (mut a, mut b) = (trim(a.to_vec()), trim(b.to_vec()));
        while !b.is_empty() {
            let r = poly_rem(&a, &b);
            a = b;
            b = r;
        }
        a
    }

    /// Rabin's test of `f = Z^3 + Z + 1` over `GF(2^64)` (`q = 2^64`), computed in the ring
    /// `GF(2^64)[Z]/(f)` by the backends' own products: `Z^(q^3) = Z`, and `gcd(Z^q - Z, f) = 1`
    /// with the gcd taken by Euclid's algorithm on `GF2_64` polynomials (3 is prime, so `q^1` is
    /// the one proper divisor degree to test).
    #[test]
    fn z3_z_1_is_irreducible_over_gf64() {
        let pow_q = |mut a: BinExt192| {
            for _ in 0..64 {
                a = schoolbook_mul(a, a);
            }
            a
        };
        let zq = pow_q(BinExt192::Z);
        assert_eq!(pow_q(pow_q(zq)), BinExt192::Z, "Z^(q^3) = Z");
        let h = zq + BinExt192::Z;
        let f = [GF2_64::ONE, GF2_64::ONE, GF2_64::ZERO, GF2_64::ONE];
        let g = poly_gcd(&f, &h.0);
        assert_eq!(g.len(), 1, "gcd(Z^q - Z, f) is a nonzero constant: {g:?}");
        // The same holds through the dispatched backend's product.
        let mut zq2 = BinExt192::Z;
        for _ in 0..64 {
            zq2 = zq2.square();
        }
        assert_eq!(zq2, zq);
    }

    #[test]
    fn field_axioms_inverse_and_frobenius() {
        let mut rng = SplitMix64::new(192);
        for _ in 0..5_000 {
            let (a, b, c) = (rand_e(&mut rng), rand_e(&mut rng), rand_e(&mut rng));
            assert_eq!(a * b, schoolbook_mul(a, b));
            assert_eq!(a * b, b * a);
            assert_eq!(a.square(), schoolbook_mul(a, a));
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a * BinExt192::ONE, a);
            assert_eq!(a * a.inverse(), BinExt192::ONE);
            assert_eq!(BinExt192::from_bytes(&a.to_bytes()), a);
            let g = GF2_64(rng.next_u64());
            assert_eq!(a.mul_gf64(g), schoolbook_mul(a, BinExt192::from_gf64(g)));
            assert_eq!(a.mul_z(), schoolbook_mul(a, BinExt192::Z));
            assert_eq!(a.mul_x(), schoolbook_mul(a, BinExt192::from_gf64(GF2_64::X)));
            assert_eq!(a.frobenius(1), (0..64).fold(a, |x, _| x.square()));
            assert_eq!(a.frobenius(3), a);
            assert_eq!(BinExt192::from_gf64(a.norm()), a * a.frobenius(1) * a.frobenius(2));
        }
        assert_eq!(BinExt192::ZERO.inverse(), BinExt192::ZERO);
        // `x -> x^2` has order 192 on a random element: `x^(2^192) = x`, and neither `x^(2^96)`
        // nor `x^(2^64)` is `x` (the maximal proper divisors of 192 are 96 and 64).
        for _ in 0..16 {
            let a = rand_e(&mut rng);
            let squarings = |n: usize| (0..n).fold(a, |x, _| x.square());
            assert_eq!(squarings(192), a);
            assert_ne!(squarings(96), a);
            assert_ne!(squarings(64), a);
        }
        let mut rng = SplitMix64::new(77);
        use dsig_field::Field;
        for _ in 0..200 {
            let v = rand_e(&mut rng);
            for i in (0u64..256).chain([256, 257, 1 << 40, u64::MAX]) {
                assert_eq!(v.mul_node(i), schoolbook_mul(v, BinExt192::domain_node(i)), "node {i}");
            }
        }
    }

    /// Every kernel of every backend this CPU runs, against schoolbook products.
    #[test]
    fn every_backend_kernel_matches_schoolbook() {
        let mut rng = SplitMix64::new(1924);
        // Long enough for two eight-wide steps of the pair kernels and a tail of every length class.
        let n = 70;
        let a: Vec<BinExt192> = (0..n).map(|_| rand_e(&mut rng)).collect();
        let b: Vec<BinExt192> = (0..n).map(|_| rand_e(&mut rng)).collect();
        let g: Vec<GF2_64> = (0..n).map(|_| GF2_64(rng.next_u64())).collect();
        let s = rand_e(&mut rng);
        let e = BinExt192::from_gf64;
        let sum = |it: &mut dyn Iterator<Item = BinExt192>| it.fold(BinExt192::ZERO, |x, y| x + y);
        let half = n / 2;
        let want_dot = sum(&mut a.iter().zip(&b).map(|(x, y)| schoolbook_mul(*x, *y)));
        let want_dot_gf64 = sum(&mut a.iter().zip(&g).map(|(x, y)| schoolbook_mul(*x, e(*y))));
        let want_pairs = [
            sum(&mut (0..half).map(|j| schoolbook_mul(a[2 * j], b[2 * j]))),
            sum(&mut (0..half).map(|j| schoolbook_mul(a[2 * j + 1], b[2 * j + 1]))),
            sum(&mut (0..half).map(|j| schoolbook_mul(a[2 * j] + a[2 * j + 1], b[2 * j] + b[2 * j + 1]))),
        ];
        let want_fold: Vec<BinExt192> = (0..half).map(|j| a[2 * j] + schoolbook_mul(s, a[2 * j] + a[2 * j + 1])).collect();
        let want_scale: Vec<BinExt192> = b.iter().map(|x| schoolbook_mul(s, *x)).collect();
        let want_mul_add: Vec<BinExt192> = a.iter().zip(&want_scale).map(|(x, y)| *x + *y).collect();
        let want_c02_gf64 = [
            sum(&mut (0..half).map(|j| schoolbook_mul(a[2 * j], e(g[2 * j])))),
            sum(&mut (0..half).map(|j| schoolbook_mul(a[2 * j] + a[2 * j + 1], e(g[2 * j] + g[2 * j + 1])))),
        ];
        let want_pdd = [
            sum(&mut (0..half).map(|i| schoolbook_mul(a[i], b[i]))),
            sum(&mut (0..half).map(|i| schoolbook_mul(a[i] + a[half + i], b[i] + b[half + i]))),
        ];
        let want_pdd_gf64 = [
            sum(&mut (0..half).map(|i| schoolbook_mul(a[i], e(g[i])))),
            sum(&mut (0..half).map(|i| schoolbook_mul(a[i] + a[half + i], e(g[i] + g[half + i])))),
        ];
        let want_wpp = [
            sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j], b[2 * j])))),
            sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j] + a[2 * j + 1], b[2 * j] + b[2 * j + 1])))),
        ];
        let want_wpp01 = [
            want_wpp[0],
            sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j + 1], b[2 * j + 1])))),
            want_wpp[1],
        ];
        let want_wzc = [sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j], b[2 * j]) + a[2 * j]))), want_wpp[1]];
        let want_mga: Vec<BinExt192> = a.iter().zip(&g).map(|(&x, &y)| x + schoolbook_mul(s, e(y))).collect();
        let want_fg64: Vec<BinExt192> = (0..half).map(|j| e(g[2 * j]) + schoolbook_mul(s, e(g[2 * j] + g[2 * j + 1]))).collect();
        let want_fp: Vec<BinExt192> = (0..half).map(|i| a[i] + schoolbook_mul(s, a[i] + a[half + i])).collect();
        let want_fpg: Vec<BinExt192> = (0..half).map(|i| e(g[i]) + schoolbook_mul(s, e(g[i] + g[half + i]))).collect();
        let want_dot2 = [sum(&mut (0..half).map(|i| schoolbook_mul(a[i], b[i]))), sum(&mut (0..half).map(|i| schoolbook_mul(a[i], a[half + i])))];
        let want_dot3 = [want_dot2[0], want_dot2[1], sum(&mut (0..half).map(|i| schoolbook_mul(a[i], b[half + i])))];
        let mut lut = [[GF2_64::ZERO; 256]; 4];
        for (row, t) in lut.iter_mut().enumerate() {
            for (idx, x) in t.iter_mut().enumerate() {
                *x = GF2_64(g[(row * 13 + idx) % n].0 ^ ((row as u64) << 56) ^ (idx as u64));
            }
        }
        let j_start = 7usize;
        let want_cf: Vec<BinExt192> = (0..half)
            .map(|k| {
                let jb = ((j_start + k) as u32).to_le_bytes();
                let tw = lut[0][jb[0] as usize] ^ lut[1][jb[1] as usize] ^ lut[2][jb[2] as usize] ^ lut[3][jb[3] as usize];
                a[2 * k] + schoolbook_mul(e(tw) + s, a[2 * k] + a[2 * k + 1])
            })
            .collect();
        let s_b = a[0];
        let want_lerp: Vec<BinExt192> = (0..n).map(|i| schoolbook_mul(s, e(g[i])) + schoolbook_mul(s_b, b[i])).collect();
        let want_ms: Vec<BinExt192> = a.iter().zip(&b).map(|(x, y)| schoolbook_mul(*x, *y)).collect();
        // Fiber folds of every arity up to 64 symbols, from the first fiber and across carries of
        // the fiber index, against one schoolbook product per pair.
        let mut fiber_cases = Vec::new();
        for k in 1..=6usize {
            let fiber_bits = 5usize;
            let factors: Vec<(BinExt192, Vec<BinExt192>)> =
                (0..k).map(|t| (rand_e(&mut rng), (0..fiber_bits + k - 1 - t).map(|_| rand_e(&mut rng)).collect())).collect();
            let base: Vec<GF2_64> = (0..1usize << (fiber_bits + k)).map(|_| GF2_64(rng.next_u64())).collect();
            let ext: Vec<BinExt192> = (0..1usize << (fiber_bits + k)).map(|_| rand_e(&mut rng)).collect();
            let reference = |code: Vec<BinExt192>| {
                let mut cur = code;
                for (c, bits) in &factors {
                    cur = (0..cur.len() / 2)
                        .map(|j| {
                            let f = (0..bits.len()).filter(|i| j >> i & 1 == 1).fold(*c, |f, i| f + bits[i]);
                            cur[2 * j] + schoolbook_mul(f, cur[2 * j] + cur[2 * j + 1])
                        })
                        .collect();
                }
                cur
            };
            let want_base = reference(base.iter().map(|x| e(*x)).collect());
            let want_ext = reference(ext.clone());
            for (first, count) in [(0usize, 1usize << fiber_bits), (5, 22), (31, 1)] {
                fiber_cases.push((
                    FiberFold::new(&factors),
                    first,
                    base[first << k..(first + count) << k].to_vec(),
                    ext[first << k..(first + count) << k].to_vec(),
                    want_base[first..first + count].to_vec(),
                    want_ext[first..first + count].to_vec(),
                ));
            }
        }
        macro_rules! check {
            ($m:ident) => {{
                let name = stringify!($m);
                unsafe {
                    for k in 0..n {
                        assert_eq!($m::mul(&a[k], &b[k]), schoolbook_mul(a[k], b[k]), "{name} mul");
                        assert_eq!($m::mul_gf64(&a[k], g[k]), schoolbook_mul(a[k], e(g[k])), "{name} mul_gf64");
                        assert_eq!($m::square(&a[k]), schoolbook_mul(a[k], a[k]), "{name} square");
                    }
                    // Every length up to `n`, so each backend's tail runs at every remainder.
                    for len in 0..=n {
                        let want = sum(&mut a[..len].iter().zip(&b[..len]).map(|(x, y)| schoolbook_mul(*x, *y)));
                        assert_eq!($m::dot(&a[..len], &b[..len]), want, "{name} dot of {len}");
                    }
                    assert_eq!($m::dot(&a, &b), want_dot, "{name} dot");
                    assert_eq!($m::dot_gf64(&a, &g), want_dot_gf64, "{name} dot_gf64");
                    assert_eq!($m::pair_products(&a, &b), want_pairs, "{name} pair_products");
                    let mut out = vec![BinExt192::ZERO; half];
                    $m::fold(&a, s, &mut out);
                    assert_eq!(out, want_fold, "{name} fold");
                    let mut out = vec![BinExt192::ZERO; n];
                    $m::scale(s, &b, &mut out);
                    assert_eq!(out, want_scale, "{name} scale");
                    let mut out = a.clone();
                    $m::mul_add(s, &b, &mut out);
                    assert_eq!(out, want_mul_add, "{name} mul_add");
                    assert_eq!($m::pair_products_c02(&a, &b), [want_pairs[0], want_pairs[2]], "{name} pair_products_c02");
                    assert_eq!($m::pair_products_c02_gf64(&a, &g), want_c02_gf64, "{name} pair_products_c02_gf64");
                    assert_eq!($m::pair_dot_diff(&a[..half], &a[half..], &b[..half], &b[half..]), want_pdd, "{name} pair_dot_diff");
                    assert_eq!($m::pair_dot_diff_gf64(&a[..half], &a[half..], &g[..half], &g[half..]), want_pdd_gf64, "{name} pair_dot_diff_gf64");
                    assert_eq!($m::weighted_pair_products(&b[..half], &a, &b), want_wpp, "{name} weighted_pair_products");
                    assert_eq!($m::weighted_pair_products_01inf(&b[..half], &a, &b), want_wpp01, "{name} weighted_pair_products_01inf");
                    assert_eq!($m::weighted_zerocheck_t0_tinf(&b[..half], &a, &b, &a), want_wzc, "{name} weighted_zerocheck_t0_tinf");
                    assert_eq!($m::weighted_diff_products(&b[..half], &a, &b), want_wpp[1], "{name} weighted_diff_products");
                    let mut out = a.clone();
                    $m::mul_gf64_add(s, &g, &mut out);
                    assert_eq!(out, want_mga, "{name} mul_gf64_add");
                    let mut out = vec![BinExt192::ZERO; half];
                    $m::fold_gf64(&g, s, &mut out);
                    assert_eq!(out, want_fg64, "{name} fold_gf64");
                    let mut out = vec![BinExt192::ZERO; half];
                    $m::fold_pair(&a[..half], &a[half..], s, &mut out);
                    assert_eq!(out, want_fp, "{name} fold_pair");
                    let mut out = vec![BinExt192::ZERO; half];
                    $m::fold_pair_gf64(&g[..half], &g[half..], s, &mut out);
                    assert_eq!(out, want_fpg, "{name} fold_pair_gf64");
                    assert_eq!($m::dot2_shared_lhs(&a[..half], &b[..half], &a[half..]), want_dot2, "{name} dot2_shared_lhs");
                    assert_eq!($m::dot3_shared_lhs(&a[..half], &b[..half], &a[half..], &b[half..]), want_dot3, "{name} dot3_shared_lhs");
                    let mut out = vec![BinExt192::ZERO; half];
                    $m::coset_fold_ext(&a, s, &lut, j_start, &mut out);
                    assert_eq!(out, want_cf, "{name} coset_fold_ext");
                    let mut out = vec![BinExt192::ZERO; n];
                    $m::lerp_gf64_ext(s, &g, s_b, &b, &mut out);
                    assert_eq!(out, want_lerp, "{name} lerp_gf64_ext");
                    let mut out = vec![BinExt192::ZERO; n];
                    $m::mul_slice(&a, &b, &mut out);
                    assert_eq!(out, want_ms, "{name} mul_slice");
                    // Tables of every even length up to `n`, so each backend's tail runs at every remainder.
                    for len in (0..=n).step_by(2) {
                        let at = |t: &[BinExt192], j: usize, node: u64| t[2 * j] + schoolbook_mul(e(GF2_64(node)), t[2 * j] + t[2 * j + 1]);
                        let want3 = [0u64, 2, 3].map(|node| {
                            sum(&mut (0..len / 2).map(|j| schoolbook_mul(schoolbook_mul(at(&a, j, node), at(&b, j, node)), at(&want_scale, j, node))))
                        });
                        assert_eq!($m::product3(&a[..len], &b[..len], &want_scale[..len]), want3, "{name} product3 of {len}");
                    }
                    for (plan, first, base, ext, want_base, want_ext) in &fiber_cases {
                        let mut out = vec![BinExt192::ZERO; want_base.len()];
                        $m::fold_fibers_gf64(plan, *first, base, &mut out);
                        assert_eq!(&out, want_base, "{name} fold_fibers_gf64, k {} from fiber {first}", plan.folds());
                        $m::fold_fibers(plan, *first, ext, &mut out);
                        assert_eq!(&out, want_ext, "{name} fold_fibers, k {} from fiber {first}", plan.folds());
                    }
                }
            }};
        }
        check!(portable);
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("pclmulqdq") {
                check!(pclmul);
            }
            if std::arch::is_x86_feature_detected!("pclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                check!(pclmul_avx2);
            }
            if std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
                && std::arch::is_x86_feature_detected!("vpclmulqdq")
            {
                let eight: [BinExt192; 8] = core::array::from_fn(|i| a[i]);
                assert_eq!(unsafe { avx512::round_trip(&eight) }, eight, "avx512 plane layout");
                check!(avx512);
            }
            if std::arch::is_x86_feature_detected!("vpclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                let two: [BinExt192; 2] = [a[0], a[1]];
                assert_eq!(unsafe { vpclmul::round_trip(&two) }, two, "vpclmul lane layout");
                check!(vpclmul);
            }
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            check!(pmull);
        }
        // The dispatched trait functions.
        assert_eq!(<BinExt192 as ChallengeField>::dot(&a, &b), want_dot);
        assert_eq!(<BinExt192 as dsig_field::Field>::pair_products(&a, &b), want_pairs);
        let mut out = vec![BinExt192::ZERO; half];
        <BinExt192 as dsig_field::Field>::fold_pairs(&a, s, &mut out);
        assert_eq!(out, want_fold);
    }
}
