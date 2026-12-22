//! The summand's values at the mixed points of the pack skip, one state row at a time.
//!
//! On a row `(y, z)` (positions `j_x = 64 (x + 5 y) + z`, `x < 5`) with embeddings `e[x]` of
//! `u[j_x]`, a pack's quadratic part is `sum_x w[x] e[x + 1] e[x + 2]`, which is
//!
//! ```text
//!     e[2] (w[0] e[1] + w[1] e[3]) + e[4] (w[2] e[3] + w[3] e[0]) + w[4] (e[0] e[1])
//! ```
//!
//! (leanVM's `skip_clmul`). The two cofactors are linear in the embeddings, so they are formed on
//! the group's packs and extended over the grid like the embeddings themselves. The weights are
//! in the power basis of `s` ([`crate::power`]); the x86 kernel reduces each cofactor modulo the
//! minimal polynomial of `s` to five words, so a mixed point costs 16 carry-less products a row
//! (`5 + 5` for the cofactor terms, `1 + 5` for the last) where the five terms cost 30; the
//! portable kernel keeps six-word cofactors (18).

use dsig_field::keccak::bitsliced::Block;

use crate::power::{Poly5, Poly6, PowerBasis};
use crate::rmfe::embed;

/// The grid points of a pack skip: the order of [`Steps`]' XOR extension and the mixed points.
pub(crate) struct Steps<'a> {
    pub steps: &'a [(usize, usize, usize)],
    pub mixed: &'a [usize],
    /// The grid point of each pack of the group.
    pub binary: &'a [usize],
}

/// Per-task scratch: embeddings and cofactors on the grid.
pub(crate) struct Scratch {
    e: [Vec<u32>; 4],
    c1: Vec<Poly6>,
    c2: Vec<Poly6>,
    #[cfg(target_arch = "x86_64")]
    x86: x86::Grid,
}

impl Scratch {
    pub(crate) fn new(size: usize) -> Self {
        Self {
            e: core::array::from_fn(|_| vec![0; size]),
            c1: vec![[0; 6]; size],
            c2: vec![[0; 6]; size],
            #[cfg(target_arch = "x86_64")]
            x86: x86::Grid::new(size),
        }
    }
}

/// `w * e` for a power-basis element and an embedding (degree below 24), into six words.
#[inline(always)]
fn times(w: &Poly5, e: u32, out: &mut Poly6) {
    for k in 0..5 {
        let p = dsig_binfield::clmul::clmul_u64(w[k], e as u64);
        out[k] ^= p as u64;
        out[k + 1] ^= (p >> 64) as u64;
    }
}

/// Add row `(y, z)`'s mixed-point sums of the group to `acc` (one per mixed point).
#[allow(clippy::too_many_arguments)]
pub(crate) fn add_row<E: dsig_binfield::ChallengeField>(
    bs: &[&Block],
    locs: &[(usize, u32)],
    mask: u64,
    wpoly: &[Poly5],
    y: usize,
    z: usize,
    grid: &Steps<'_>,
    basis: &PowerBasis<E>,
    s: &mut Scratch,
    acc: &mut [Poly6],
) {
    #[cfg(target_arch = "x86_64")]
    if x86::available() {
        // SAFETY: `available` found PCLMULQDQ and SSSE3 on this CPU.
        unsafe { x86::add_row(bs, locs, mask, wpoly, y, z, grid, basis, &mut s.x86, acc) };
        return;
    }
    let _ = basis;
    add_row_portable(bs, locs, mask, wpoly, y, z, grid, s, acc)
}

#[allow(clippy::too_many_arguments)]
fn add_row_portable(
    bs: &[&Block],
    locs: &[(usize, u32)],
    mask: u64,
    wpoly: &[Poly5],
    y: usize,
    z: usize,
    grid: &Steps<'_>,
    s: &mut Scratch,
    acc: &mut [Poly6],
) {
    let j = |x: usize| 64 * (x + 5 * y) + z;
    let mut e3 = [0u32; 16];
    let Scratch { e, c1, c2, .. } = s;
    for (k, &(b, sh)) in locs.iter().enumerate() {
        let at = |x: usize| embed(((bs[b][j(x)] >> sh) & mask) as u16);
        let t = grid.binary[k];
        e[0][t] = at(0);
        e[1][t] = at(1);
        e[2][t] = at(2);
        e[3][t] = at(4);
        e3[k] = at(3);
    }
    let (w0, w1, w2, w3, w4) = (&wpoly[j(0)], &wpoly[j(1)], &wpoly[j(2)], &wpoly[j(3)], &wpoly[j(4)]);
    for (k, &t) in grid.binary.iter().enumerate() {
        let (mut a, mut b) = ([0u64; 6], [0u64; 6]);
        times(w0, e[1][t], &mut a);
        times(w1, e3[k], &mut a);
        times(w2, e3[k], &mut b);
        times(w3, e[0][t], &mut b);
        c1[t] = a;
        c2[t] = b;
    }
    for &(t, a, b) in grid.steps {
        for x in e.iter_mut() {
            x[t] = x[a] ^ x[b];
        }
        for w in 0..6 {
            c1[t][w] = c1[a][w] ^ c1[b][w];
            c2[t][w] = c2[a][w] ^ c2[b][w];
        }
    }
    add_points(&e[0], &e[1], &e[2], &e[3], c1, c2, w4, grid.mixed, acc);
}

/// `acc[m] += e2 c1 + e4 c2 + w4 (e0 e1)` at every mixed point `m`.
#[allow(clippy::too_many_arguments, dead_code)]
fn add_points(e0: &[u32], e1: &[u32], e2: &[u32], e4: &[u32], c1: &[Poly6], c2: &[Poly6], w4: &Poly5, mixed: &[usize], acc: &mut [Poly6]) {
    for (a, &t) in acc.iter_mut().zip(mixed) {
        let q = dsig_binfield::clmul::clmul_u64(e0[t] as u64, e1[t] as u64) as u64;
        for k in 0..6 {
            let p = dsig_binfield::clmul::clmul_u64(c1[t][k], e2[t] as u64) ^ dsig_binfield::clmul::clmul_u64(c2[t][k], e4[t] as u64);
            a[k] ^= p as u64;
            if k < 5 {
                a[k + 1] ^= (p >> 64) as u64;
            }
        }
        for k in 0..5 {
            let p = dsig_binfield::clmul::clmul_u64(w4[k], q);
            a[k] ^= p as u64;
            a[k + 1] ^= (p >> 64) as u64;
        }
    }
}

/// The row kernel on `PCLMULQDQ`: a grid point's four embeddings share one register and each
/// cofactor is three, so the extension is seven XORs a point; the cofactors are reduced to five
/// words, so a mixed point takes 16 carry-less products a row. Chosen at run time ([`available`]):
/// a build for the `x86_64` baseline, which is what the workspace builds, has it too.
#[cfg(target_arch = "x86_64")]
mod x86 {
    use core::arch::x86_64::*;

    use dsig_field::keccak::bitsliced::Block;

    use super::Steps;
    use crate::power::{Poly5, Poly6, PowerBasis};
    use crate::rmfe::embed;

    /// Per grid point: the embeddings `(e0, e1, e2, e4)`, then the two cofactors' word pairs.
    pub(crate) struct Grid(Vec<[__m128i; 7]>);

    impl Grid {
        pub(crate) fn new(size: usize) -> Self {
            // SAFETY: SSE2 is enabled at compile time.
            Self(vec![[unsafe { _mm_setzero_si128() }; 7]; size])
        }
    }

    /// `w * e` with `w` as word pairs `(w01, w23, w4)`: the products at even word offsets and,
    /// offset by one word, at odd ones.
    #[inline(always)]
    unsafe fn times(w: &[__m128i; 3], e: __m128i, even: &mut [__m128i; 3], odd: &mut [__m128i; 3]) {
        unsafe {
            even[0] = _mm_xor_si128(even[0], _mm_clmulepi64_si128::<0x00>(w[0], e));
            odd[0] = _mm_xor_si128(odd[0], _mm_clmulepi64_si128::<0x01>(w[0], e));
            even[1] = _mm_xor_si128(even[1], _mm_clmulepi64_si128::<0x00>(w[1], e));
            odd[1] = _mm_xor_si128(odd[1], _mm_clmulepi64_si128::<0x01>(w[1], e));
            even[2] = _mm_xor_si128(even[2], _mm_clmulepi64_si128::<0x00>(w[2], e));
        }
    }

    /// The even layout of `even + (odd shifted up a word)`; the word above six is zero.
    #[inline(always)]
    unsafe fn merge(even: &[__m128i; 3], odd: &[__m128i; 3]) -> [__m128i; 3] {
        unsafe {
            [
                _mm_xor_si128(even[0], _mm_slli_si128::<8>(odd[0])),
                _mm_xor_si128(even[1], _mm_alignr_epi8::<8>(odd[1], odd[0])),
                _mm_xor_si128(even[2], _mm_alignr_epi8::<8>(odd[2], odd[1])),
            ]
        }
    }

    #[inline(always)]
    unsafe fn pairs(w: &Poly5) -> [__m128i; 3] {
        unsafe {
            [
                _mm_loadu_si128(w.as_ptr().cast()),
                _mm_loadu_si128(w.as_ptr().add(2).cast()),
                _mm_cvtsi64_si128(w[4] as i64),
            ]
        }
    }

    /// Whether this process runs the kernel: the CPU has `PCLMULQDQ` and `SSSE3`, and
    /// `DSIG_CLMUL` has not chosen the portable tier (found once).
    pub(crate) fn available() -> bool {
        static AVAILABLE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *AVAILABLE.get_or_init(|| {
            dsig_binfield::clmul::clmul_tier() != "portable"
                && std::arch::is_x86_feature_detected!("pclmulqdq")
                && std::arch::is_x86_feature_detected!("ssse3")
        })
    }

    /// # Safety
    /// The CPU has `PCLMULQDQ` and `SSSE3` ([`available`]).
    #[allow(clippy::too_many_arguments)]
    #[target_feature(enable = "pclmulqdq,ssse3")]
    pub(crate) unsafe fn add_row<E: dsig_binfield::ChallengeField>(
        bs: &[&Block],
        locs: &[(usize, u32)],
        mask: u64,
        wpoly: &[Poly5],
        y: usize,
        z: usize,
        grid: &Steps<'_>,
        basis: &PowerBasis<E>,
        g: &mut Grid,
        acc: &mut [Poly6],
    ) {
        unsafe {
            // A cofactor (degree below 344) reduced modulo the minimal polynomial of `s` to five
            // words, as word pairs: its products with an embedding then take five carry-less
            // products, not six.
            let reduced = |c: [__m128i; 3]| -> [__m128i; 3] {
                let mut words = [0u64; 6];
                for (i, v) in c.iter().enumerate() {
                    _mm_storeu_si128(words.as_mut_ptr().add(2 * i).cast(), *v);
                }
                let r = basis.reduce(&words);
                [
                    _mm_loadu_si128(r.as_ptr().cast()),
                    _mm_loadu_si128(r.as_ptr().add(2).cast()),
                    _mm_cvtsi64_si128(r[4] as i64),
                ]
            };
            let j = |x: usize| 64 * (x + 5 * y) + z;
            let w: [[__m128i; 3]; 5] = core::array::from_fn(|x| pairs(&wpoly[j(x)]));
            let pts = g.0.as_mut_ptr();
            for (k, &(b, sh)) in locs.iter().enumerate() {
                let at = |x: usize| embed(((bs[b][j(x)] >> sh) & mask) as u16) as i32;
                let (e0, e1, e2, e3, e4) = (at(0), at(1), at(2), at(3), at(4));
                let (v1, v3, v0) = (_mm_cvtsi32_si128(e1), _mm_cvtsi32_si128(e3), _mm_cvtsi32_si128(e0));
                let zero = _mm_setzero_si128();
                let (mut ae, mut ao, mut be, mut bo) = ([zero; 3], [zero; 3], [zero; 3], [zero; 3]);
                times(&w[0], v1, &mut ae, &mut ao);
                times(&w[1], v3, &mut ae, &mut ao);
                times(&w[2], v3, &mut be, &mut bo);
                times(&w[3], v0, &mut be, &mut bo);
                let (c1, c2) = (reduced(merge(&ae, &ao)), reduced(merge(&be, &bo)));
                let p = &mut *pts.add(grid.binary[k]);
                *p = [_mm_setr_epi32(e0, e1, e2, e4), c1[0], c1[1], c1[2], c2[0], c2[1], c2[2]];
            }
            for &(t, a, b) in grid.steps {
                let (pa, pb, pt) = (&*pts.add(a), &*pts.add(b), &mut *pts.add(t));
                for i in 0..7 {
                    pt[i] = _mm_xor_si128(pa[i], pb[i]);
                }
            }
            let w4 = &w[4];
            for (a, &t) in acc.iter_mut().zip(grid.mixed) {
                let p = &*pts.add(t);
                let ev = p[0];
                // Lanes 0..4 are e0, e1, e2, e4: each alone in the low word for its product.
                let lo32 = _mm_set_epi64x(0, 0xffff_ffff);
                let q = _mm_clmulepi64_si128::<0x00>(_mm_and_si128(ev, lo32), _mm_and_si128(_mm_srli_si128::<4>(ev), lo32));
                let x2 = _mm_and_si128(_mm_srli_si128::<8>(ev), lo32);
                let x4 = _mm_srli_si128::<12>(ev);
                let zero = _mm_setzero_si128();
                let (mut even, mut odd) = ([zero; 3], [zero; 3]);
                // Cofactors of five words: word pair 2 has no high word.
                for i in 0..3 {
                    even[i] = _mm_xor_si128(_mm_clmulepi64_si128::<0x00>(p[1 + i], x2), _mm_clmulepi64_si128::<0x00>(p[4 + i], x4));
                }
                for i in 0..2 {
                    odd[i] = _mm_xor_si128(_mm_clmulepi64_si128::<0x01>(p[1 + i], x2), _mm_clmulepi64_si128::<0x01>(p[4 + i], x4));
                }
                times(w4, q, &mut even, &mut odd);
                let sum = merge(&even, &odd);
                for (i, v) in sum.iter().enumerate() {
                    let dst = a.as_mut_ptr().add(2 * i).cast::<__m128i>();
                    _mm_storeu_si128(dst, _mm_xor_si128(_mm_loadu_si128(dst), *v));
                }
            }
        }
    }
}
