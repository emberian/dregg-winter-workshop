// SPDX-License-Identifier: AGPL-3.0-or-later
//! The additive transform of [`CosetDomain`] on runs of `GF(2^64)`, for the host's prover.
//!
//! A twiddle of the domain is in `T_5 = GF(2^32)`, so it multiplies the two halves of a `GF(2^64)` value alike, and each product is a map of 32 bits that is linear
//! over `GF(2)`: a byte of the result is the sum of what each four bits of the factor give it, a look-up among sixteen bytes. A processor's shuffle makes
//! sixteen of those at once, where the tables of logarithms in [`crate::field`] are 400 KB and one product at a time. That is the form for the program on Solana, and
//! for the few products of a kind here that have no fixed factor.
//!
//! A twiddle is also linear in its index ([`CosetDomain::twiddle`]), and so are its tables: from one butterfly's to the next is one XOR of 512 bytes ([`Layers`]).

extern crate std;

use std::vec::Vec;

use crate::field::{CosetDomain, GF2_64};

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod v {
    use core::arch::wasm32::*;
    pub type V = v128;
    #[inline(always)]
    pub unsafe fn load(p: *const u8) -> V { unsafe { v128_load(p.cast()) } }
    #[inline(always)]
    pub unsafe fn store(p: *mut u8, x: V) { unsafe { v128_store(p.cast(), x) } }
    #[inline(always)]
    pub unsafe fn xor(a: V, b: V) -> V { v128_xor(a, b) }
    /// The low and the high four bits of each byte.
    #[inline(always)]
    pub unsafe fn nibbles(x: V) -> [V; 2] { [v128_and(x, u8x16_splat(15)), u8x16_shr(x, 4)] }
    /// `t[i]` for each byte `i < 16` of `at`.
    #[inline(always)]
    pub unsafe fn look(t: V, at: V) -> V { u8x16_swizzle(t, at) }
    /// The four 32-bit lanes of four vectors, transposed.
    #[inline(always)]
    pub unsafe fn transpose([a, b, c, d]: [V; 4]) -> [V; 4] {
        let (ab, ab2) = (u32x4_shuffle::<0, 4, 1, 5>(a, b), u32x4_shuffle::<2, 6, 3, 7>(a, b));
        let (cd, cd2) = (u32x4_shuffle::<0, 4, 1, 5>(c, d), u32x4_shuffle::<2, 6, 3, 7>(c, d));
        [u64x2_shuffle::<0, 2>(ab, cd), u64x2_shuffle::<1, 3>(ab, cd), u64x2_shuffle::<0, 2>(ab2, cd2), u64x2_shuffle::<1, 3>(ab2, cd2)]
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
mod v {
    use core::arch::aarch64::*;
    pub type V = uint8x16_t;
    #[inline(always)]
    pub unsafe fn load(p: *const u8) -> V { unsafe { vld1q_u8(p) } }
    #[inline(always)]
    pub unsafe fn store(p: *mut u8, x: V) { unsafe { vst1q_u8(p, x) } }
    #[inline(always)]
    pub unsafe fn xor(a: V, b: V) -> V { unsafe { veorq_u8(a, b) } }
    /// The low and the high four bits of each byte.
    #[inline(always)]
    pub unsafe fn nibbles(x: V) -> [V; 2] { unsafe { [vandq_u8(x, vdupq_n_u8(15)), vshrq_n_u8::<4>(x)] } }
    /// `t[i]` for each byte `i < 16` of `at`.
    #[inline(always)]
    pub unsafe fn look(t: V, at: V) -> V { unsafe { vqtbl1q_u8(t, at) } }
    /// The four 32-bit lanes of four vectors, transposed.
    #[inline(always)]
    pub unsafe fn transpose(x: [V; 4]) -> [V; 4] {
        unsafe {
            let [a, b, c, d] = x.map(|x| vreinterpretq_u32_u8(x));
            let (ab, ab2) = (vreinterpretq_u64_u32(vzip1q_u32(a, b)), vreinterpretq_u64_u32(vzip2q_u32(a, b)));
            let (cd, cd2) = (vreinterpretq_u64_u32(vzip1q_u32(c, d)), vreinterpretq_u64_u32(vzip2q_u32(c, d)));
            [vzip1q_u64(ab, cd), vzip2q_u64(ab, cd), vzip1q_u64(ab2, cd2), vzip2q_u64(ab2, cd2)].map(|x| vreinterpretq_u8_u64(x))
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod v {
    use core::arch::x86_64::*;
    pub type V = __m128i;
    #[inline(always)]
    pub unsafe fn load(p: *const u8) -> V { unsafe { _mm_loadu_si128(p.cast()) } }
    #[inline(always)]
    pub unsafe fn store(p: *mut u8, x: V) { unsafe { _mm_storeu_si128(p.cast(), x) } }
    #[inline(always)]
    pub unsafe fn xor(a: V, b: V) -> V { unsafe { _mm_xor_si128(a, b) } }
    /// The low and the high four bits of each byte.
    #[inline(always)]
    pub unsafe fn nibbles(x: V) -> [V; 2] {
        unsafe {
            let low = _mm_set1_epi8(15);
            [_mm_and_si128(x, low), _mm_and_si128(_mm_srli_epi16::<4>(x), low)]
        }
    }
    /// `t[i]` for each byte `i < 16` of `at`.
    #[inline(always)]
    pub unsafe fn look(t: V, at: V) -> V { unsafe { _mm_shuffle_epi8(t, at) } }
    /// The four 32-bit lanes of four vectors, transposed.
    #[inline(always)]
    pub unsafe fn transpose([a, b, c, d]: [V; 4]) -> [V; 4] {
        unsafe {
            let (ab, ab2) = (_mm_unpacklo_epi32(a, b), _mm_unpackhi_epi32(a, b));
            let (cd, cd2) = (_mm_unpacklo_epi32(c, d), _mm_unpackhi_epi32(c, d));
            [_mm_unpacklo_epi64(ab, cd), _mm_unpackhi_epi64(ab, cd), _mm_unpacklo_epi64(ab2, cd2), _mm_unpackhi_epi64(ab2, cd2)]
        }
    }
}

/// The product of a fixed factor of `T_5` and each value: by byte of the result, byte of the value and its low and high four bits, sixteen bytes.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct Times([[[[u8; 16]; 2]; 4]; 4]);

impl Times {
    fn new(factor: GF2_64) -> Self {
        assert!(factor.0 >> 32 == 0, "a twiddle of T_5");
        let mut t = [[[[0; 16]; 2]; 4]; 4];
        for bit in 0..32 {
            let image = (factor * GF2_64(1 << bit)).0.to_le_bytes();
            for (byte, by_byte) in t.iter_mut().enumerate() {
                let looks = by_byte[bit / 8][bit / 4 % 2].iter_mut().enumerate();
                looks.filter(|(value, _)| value >> (bit % 4) & 1 == 1).for_each(|(_, out)| *out ^= image[byte]);
            }
        }
        Self(t)
    }

    /// The factor becomes the sum of the two.
    #[cfg(any(all(target_arch = "wasm32", target_feature = "simd128"), all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
    #[inline(always)]
    fn add(&mut self, other: &Self) {
        let of = |t: &mut Self| -> *mut u64 { (&raw mut t.0).cast() };
        let (to, from) = (of(self), (&raw const other.0).cast::<u64>());
        for i in 0..size_of::<Self>() / 8 {
            // SAFETY: both are of this many `u64`s and aligned to 16 bytes.
            unsafe { *to.add(i) ^= *from.add(i) };
        }
    }

    /// `lo += factor hi`, `hi += lo` on eight values each.
    ///
    /// # Safety
    /// Eight values at each pointer, and on x86-64 a processor with SSSE3.
    #[cfg(any(all(target_arch = "wasm32", target_feature = "simd128"), all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
    #[inline(always)]
    unsafe fn butterfly8(&self, lo: *mut u64, hi: *mut u64) {
        // Bytes 0, 4, 8 and 12 first, then 1, 5, 9 and 13: its own inverse.
        const BY_BYTE: [u8; 16] = [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15];
        unsafe {
            let order = v::load(BY_BYTE.as_ptr());
            let at = |p: *mut u64, i: usize| p.cast::<u8>().add(16 * i);
            let x: [v::V; 4] = core::array::from_fn(|i| v::load(at(hi, i)));
            // Byte `b` of the sixteen halves, for each `b`.
            let planes = v::transpose(x.map(|x| v::look(x, order))).map(|p| v::nibbles(p));
            let product: [v::V; 4] = core::array::from_fn(|out| {
                let term = |b: usize, n: usize| v::look(v::load(self.0[out][b][n].as_ptr()), planes[b][n]);
                let pair = |b: usize| v::xor(term(b, 0), term(b, 1));
                v::xor(v::xor(pair(0), pair(1)), v::xor(pair(2), pair(3)))
            });
            let product = v::transpose(product).map(|p| v::look(p, order));
            for i in 0..4 {
                let l = v::xor(v::load(at(lo, i)), product[i]);
                v::store(at(lo, i), l);
                v::store(at(hi, i), v::xor(x[i], l));
            }
        }
    }

    /// `lo += factor hi`, `hi += lo`.
    ///
    /// # Safety
    /// As [`Self::butterfly8`].
    #[cfg(any(all(target_arch = "wasm32", target_feature = "simd128"), all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
    #[inline(always)]
    unsafe fn butterfly(&self, lo: &mut [u64], hi: &mut [u64]) {
        let whole = lo.len() / 8 * 8;
        for i in (0..whole).step_by(8) {
            // SAFETY: eight values from `i` on in both, which are of one length; the caller's processor.
            unsafe { self.butterfly8(lo[i..].as_mut_ptr(), hi[i..].as_mut_ptr()) };
        }
        let (lo, hi) = (&mut lo[whole..], &mut hi[whole..]);
        if !lo.is_empty() {
            // Word by word: a copy of a length that is not known is a call out of the module in a browser, and the lowest layers are all of these.
            let copy = |from: &[u64], to: &mut [u64]| {
                // SAFETY: a reference is good to read.
                from.iter().zip(to).for_each(|(x, y)| *y = unsafe { core::ptr::read_volatile(x) });
            };
            let (mut l, mut h) = ([0; 8], [0; 8]);
            copy(lo, &mut l);
            copy(hi, &mut h);
            // SAFETY: as above.
            unsafe { self.butterfly8(l.as_mut_ptr(), h.as_mut_ptr()) };
            copy(&l, lo);
            copy(&h, hi);
        }
    }
}

/// The transform's layers from one step of a domain on: what is added to a butterfly's twiddle for the next one.
pub struct Layers<'a> {
    dom: &'a CosetDomain,
    from: usize,
    /// By layer, and by the number of ones that the index ends in before it is counted up.
    next: Vec<Vec<Times>>,
}

impl<'a> Layers<'a> {
    /// Of polynomials of `2^m` coefficients on step `from` of `dom`.
    pub fn new(dom: &'a CosetDomain, from: usize, m: usize) -> Self {
        let next = (0..m)
            .map(|s| {
                let first = dom.twiddle(from + s, 0);
                (0..m - s - 1).map(|ones| Times::new(GF2_64(first.0 ^ dom.twiddle(from + s, (2 << ones) - 1).0))).collect()
            })
            .collect();
        Self { dom, from, next }
    }

    /// The values on block `block` of `2^m` consecutive points, for the novel-basis coefficients that `out` holds, `limbs` `u64`s an element.
    pub fn encode(&self, block: usize, limbs: usize, out: &mut [u64]) {
        assert_eq!(out.len(), limbs << self.next.len(), "a block");
        #[cfg(any(all(target_arch = "wasm32", target_feature = "simd128"), all(target_arch = "aarch64", target_endian = "little")))]
        // SAFETY: the target has the instructions.
        return unsafe { self.run(block, limbs, out) };
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("ssse3") {
            #[target_feature(enable = "ssse3")]
            unsafe fn run(layers: &Layers<'_>, block: usize, limbs: usize, out: &mut [u64]) {
                // SAFETY: the caller found the feature.
                unsafe { layers.run(block, limbs, out) }
            }
            // SAFETY: just found.
            return unsafe { run(self, block, limbs, out) };
        }
        #[allow(unreachable_code)]
        self.by_logarithms(block, limbs, out)
    }

    /// # Safety
    /// As [`Times::butterfly8`].
    #[cfg(any(all(target_arch = "wasm32", target_feature = "simd128"), all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
    #[inline(always)]
    unsafe fn run(&self, block: usize, limbs: usize, out: &mut [u64]) {
        let m = self.next.len();
        for (s, next) in self.next.iter().enumerate().rev() {
            let half = limbs << s;
            let mut times = Times::new(self.dom.twiddle(self.from + s, block << (m - s - 1)));
            for (j, pair) in out.chunks_exact_mut(2 * half).enumerate() {
                if j != 0 {
                    times.add(&next[j.trailing_zeros() as usize]);
                }
                let (lo, hi) = pair.split_at_mut(half);
                // SAFETY: the caller's.
                unsafe { times.butterfly(lo, hi) };
            }
        }
    }

    /// The same without the instructions: on another processor, and what the tests hold the rest to.
    #[allow(dead_code)]
    fn by_logarithms(&self, block: usize, limbs: usize, out: &mut [u64]) {
        let m = self.next.len();
        for s in (0..m).rev() {
            let half = limbs << s;
            for (j, pair) in out.chunks_exact_mut(2 * half).enumerate() {
                let times = crate::field::PreMulGf64::new(self.dom.twiddle(self.from + s, block << (m - s - 1) | j));
                let (lo, hi) = pair.split_at_mut(half);
                for (l, h) in lo.iter_mut().zip(hi) {
                    *l ^= times.mul(GF2_64(*h)).0;
                    *h ^= *l;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::XofRng;

    #[test]
    fn the_lanes_encode_as_the_logarithms_do() {
        let mut rng = XofRng::from_seed([3; 32]);
        for (d, from, m, limbs) in [(20, 0, 9, 1), (20, 11, 8, 3), (12, 3, 7, 5), (6, 0, 1, 3), (5, 2, 0, 5)] {
            let dom = CosetDomain::disjoint(d, from + m + 1);
            let layers = Layers::new(&dom, from, m);
            for block in [0, 1, (1 << (d - from - m)) - 1] {
                let coeffs: Vec<u64> = (0..limbs << m).map(|_| rng.next_u64()).collect();
                let (mut a, mut b) = (coeffs.clone(), coeffs);
                layers.encode(block, limbs, &mut a);
                layers.by_logarithms(block, limbs, &mut b);
                assert_eq!(a, b, "2^{m} coefficients of {limbs} limbs on step {from} of 2^{d} points, block {block}");
            }
        }
    }
}
