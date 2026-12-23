//! Proof-of-work grinding on TurboSHAKE256, shared by the binary and Circle-P256 provers.
//!
//! The PoW digest of a 32-byte seed `s` and a nonce `n` is
//! `TurboSHAKE256(s || n_le, DOMAIN_IDEAL_ORACLE)`, and a nonce clears `bits` when the low `bits`
//! bits of the first 8 output bytes are zero. The 40-byte input fits one rate block, so the
//! digest is one `Keccak-p[1600, 12]` of [`pow_state`], read from lane 0.
//!
//! [`pow_scan`] runs `WIDTH` nonces in lockstep in SIMD registers (8 under AVX-512F, 4 under AVX2)
//! with no transposition: every lane but lane 4 (the nonce) is shared. Theta, rho and pi are
//! `GF(2)`-linear, so the first round's linear layer is computed once for the shared lanes and the
//! nonce adds eleven rotated copies of itself (`NONCE_TERMS`); the last round computes lane 0
//! only. Other targets permute [`pow_state`]s through [`keccak_p12_batch`].

use super::{DOMAIN_IDEAL_ORACLE, State, keccak_p, keccak_p12_batch};

/// The padded TurboSHAKE256 state of `seed || nonce_le` under `DOMAIN_IDEAL_ORACLE`: 40 bytes in
/// lanes 0..5, the domain byte at byte 40 (lane 5), and `0x80` at byte 135 (lane 16).
#[inline(always)]
pub fn pow_state(seed: &[u64; 4], nonce: u64) -> State {
    let mut s = [0u64; 25];
    s[..4].copy_from_slice(seed);
    s[4] = nonce;
    s[5] = DOMAIN_IDEAL_ORACLE as u64;
    s[16] = 0x8000_0000_0000_0000;
    s
}

/// The mask of the low `bits` bits (`bits <= 64`).
#[inline(always)]
fn low_mask(bits: u32) -> u64 {
    assert!(bits <= 64, "PoW difficulty above 64 bits");
    if bits == 0 { 0 } else { u64::MAX >> (64 - bits) }
}

/// Whether `nonce` clears `bits` for `seed`.
pub fn pow_ok(seed: &[u64; 4], nonce: u64, bits: u32) -> bool {
    let mask = low_mask(bits);
    if mask == 0 {
        return true;
    }
    let mut s = pow_state(seed, nonce);
    keccak_p(&mut s, 12);
    s[0] & mask == 0
}

/// The least nonce in `start..start + count` that clears `bits` for `seed`, if any.
pub fn pow_scan(seed: &[u64; 4], start: u64, count: u64, bits: u32) -> Option<u64> {
    let mask = low_mask(bits);
    if count == 0 {
        return None;
    }
    if mask == 0 {
        return Some(start);
    }
    #[cfg(target_arch = "x86_64")]
    match super::simd::backend() {
        super::KeccakBackend::Avx512x8 => {
            // SAFETY: AVX-512F was detected.
            return unsafe { x86::scan_avx512(seed, start, count, mask) };
        }
        super::KeccakBackend::Avx2x4 => {
            // SAFETY: AVX2 was detected.
            return unsafe { x86::scan_avx2(seed, start, count, mask) };
        }
        _ => {}
    }
    scan_batched(seed, start, count, mask)
}

/// [`pow_scan`] through [`keccak_p12_batch`] on whole states, eight at a time.
fn scan_batched(seed: &[u64; 4], start: u64, count: u64, mask: u64) -> Option<u64> {
    let base = pow_state(seed, 0);
    let mut batch = [base; 8];
    let mut off = 0u64;
    while off < count {
        let take = (count - off).min(8) as usize;
        for (k, st) in batch[..take].iter_mut().enumerate() {
            *st = base;
            st[4] = start.wrapping_add(off + k as u64);
        }
        keccak_p12_batch(&mut batch[..take]);
        if let Some(k) = batch[..take].iter().position(|st| st[0] & mask == 0) {
            return Some(start.wrapping_add(off + k as u64));
        }
        off += take as u64;
    }
    None
}

/// The smallest nonce that clears `bits` for `seed`: the nonce a sequential scan from zero finds,
/// at every thread count.
///
/// Workers claim fixed-size nonce chunks in increasing order and stop once the next unclaimed
/// chunk starts at or above the best hit, or when all `2^64` nonces are claimed; a search that
/// finds none panics. A claimed chunk is scanned to its first hit, so every
/// chunk below the final answer is scanned in full.
#[cfg(feature = "std")]
pub fn grind_pow(seed: &[u64; 4], bits: u32) -> u64 {
    use core::sync::atomic::{AtomicU64, Ordering};
    if low_mask(bits) == 0 {
        return 0;
    }
    let threads = crate::par::threads();
    if threads <= 1 || bits <= 14 {
        return (0u64..)
            .step_by(CHUNK as usize)
            .find_map(|start| pow_scan(seed, start, CHUNK, bits))
            .expect("nonce space exhausted");
    }
    let best = AtomicU64::new(u64::MAX);
    let next_chunk = AtomicU64::new(0);
    crate::par::for_each_worker(threads, |_| {
        while let Some(start) = claim_chunk(&next_chunk) {
            if start >= best.load(Ordering::Acquire) {
                return;
            }
            if let Some(hit) = pow_scan(seed, start, CHUNK, bits) {
                best.fetch_min(hit, Ordering::AcqRel);
                return;
            }
        }
    });
    let best = best.into_inner();
    assert!(best != u64::MAX || pow_ok(seed, best, bits), "nonce space exhausted");
    best
}

/// Nonces a worker of [`grind_pow`] claims at a time.
#[cfg(feature = "std")]
const CHUNK: u64 = 1 << 14;

/// The first nonce of the next unclaimed chunk, `next` counting chunks; `None` past the last of the
/// `2^64 / CHUNK`. The count stays far from its own wrap: a worker that sees `None` claims no more.
#[cfg(feature = "std")]
fn claim_chunk(next: &core::sync::atomic::AtomicU64) -> Option<u64> {
    next.fetch_add(1, core::sync::atomic::Ordering::Relaxed).checked_mul(CHUNK)
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use core::arch::x86_64::*;

    use super::pow_state;
    use crate::keccak::{PI_SRC, RC, RHO, State};

    /// Theta, rho and pi of `a`: `B[i] = rot(A'[PI_SRC[i]], RHO[PI_SRC[i]])` with `A'` after theta.
    pub(super) fn theta_rho_pi(a: &State) -> State {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        let mut t = *a;
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                t[x + 5 * y] ^= d;
            }
        }
        let mut b = [0u64; 25];
        for i in 0..25 {
            b[i] = t[PI_SRC[i]].rotate_left(RHO[PI_SRC[i]]);
        }
        b
    }

    /// The image of a lone lane 4 holding `n` under [`theta_rho_pi`]: `n` itself lands on `B[15]`, and
    /// through `C[4]` it enters `D[0] = n` (lanes 0, 5, 10, 15, 20) and `D[3] = rot(n, 1)` (lanes 3,
    /// 8, 13, 18, 23); each is then rotated by rho and moved by pi. `(B index, rotation of n)`.
    pub(super) const NONCE_TERMS: [(usize, u32); 11] =
        [(0, 0), (3, 22), (5, 29), (7, 3), (12, 26), (14, 18), (15, 27), (16, 36), (19, 57), (21, 56), (23, 41)];

    /// `WIDTH` lockstep 64-bit lanes. Every method is `#[inline(always)]` and only called from a
    /// `#[target_feature]` kernel of the matching width, which supplies the instructions.
    trait Lanes: Copy {
        const WIDTH: usize;
        unsafe fn splat(x: u64) -> Self;
        /// `[first, first + 1, ..., first + WIDTH - 1]`.
        unsafe fn nonces(first: u64) -> Self;
        unsafe fn xor(a: Self, b: Self) -> Self;
        #[inline(always)]
        unsafe fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
            unsafe { Self::xor(Self::xor(Self::xor(a, b), Self::xor(c, d)), e) }
        }
        /// `a ^ (!b & c)`.
        unsafe fn chi(a: Self, b: Self, c: Self) -> Self;
        /// Rotate left by `r` in `1..64`; `r` is a constant at every call site.
        unsafe fn rol(v: Self, r: u32) -> Self;
        /// Bit `k` set when lane `k` of `v & mask` is zero.
        unsafe fn zero_lanes(v: Self, mask: u64) -> u32;
    }

    impl Lanes for __m256i {
        const WIDTH: usize = 4;
        #[inline(always)]
        unsafe fn splat(x: u64) -> Self {
            unsafe { _mm256_set1_epi64x(x as i64) }
        }
        #[inline(always)]
        unsafe fn nonces(first: u64) -> Self {
            unsafe { _mm256_add_epi64(_mm256_set1_epi64x(first as i64), _mm256_set_epi64x(3, 2, 1, 0)) }
        }
        #[inline(always)]
        unsafe fn xor(a: Self, b: Self) -> Self {
            unsafe { _mm256_xor_si256(a, b) }
        }
        #[inline(always)]
        unsafe fn chi(a: Self, b: Self, c: Self) -> Self {
            unsafe { _mm256_xor_si256(a, _mm256_andnot_si256(b, c)) }
        }
        #[inline(always)]
        unsafe fn rol(v: Self, r: u32) -> Self {
            // Constant counts fold to immediate shifts once inlined.
            unsafe {
                _mm256_or_si256(
                    _mm256_sll_epi64(v, _mm_cvtsi32_si128(r as i32)),
                    _mm256_srl_epi64(v, _mm_cvtsi32_si128(64 - r as i32)),
                )
            }
        }
        #[inline(always)]
        unsafe fn zero_lanes(v: Self, mask: u64) -> u32 {
            unsafe {
                let z = _mm256_cmpeq_epi64(_mm256_and_si256(v, Self::splat(mask)), _mm256_setzero_si256());
                _mm256_movemask_pd(_mm256_castsi256_pd(z)) as u32
            }
        }
    }

    impl Lanes for __m512i {
        const WIDTH: usize = 8;
        #[inline(always)]
        unsafe fn splat(x: u64) -> Self {
            unsafe { _mm512_set1_epi64(x as i64) }
        }
        #[inline(always)]
        unsafe fn nonces(first: u64) -> Self {
            unsafe { _mm512_add_epi64(_mm512_set1_epi64(first as i64), _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0)) }
        }
        #[inline(always)]
        unsafe fn xor(a: Self, b: Self) -> Self {
            unsafe { _mm512_xor_si512(a, b) }
        }
        #[inline(always)]
        unsafe fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
            unsafe {
                let t = _mm512_ternarylogic_epi64::<0x96>(a, b, c);
                _mm512_ternarylogic_epi64::<0x96>(t, d, e)
            }
        }
        #[inline(always)]
        unsafe fn chi(a: Self, b: Self, c: Self) -> Self {
            unsafe { _mm512_ternarylogic_epi64::<0xD2>(a, b, c) }
        }
        #[inline(always)]
        unsafe fn rol(v: Self, r: u32) -> Self {
            // A constant vector count folds to `vprolq` with an immediate once inlined.
            unsafe { _mm512_rolv_epi64(v, _mm512_set1_epi64(r as i64)) }
        }
        #[inline(always)]
        unsafe fn zero_lanes(v: Self, mask: u64) -> u32 {
            unsafe { _mm512_testn_epi64_mask(v, Self::splat(mask)) as u32 }
        }
    }

    /// Chi and iota of one round from its `B` lanes.
    #[inline(always)]
    unsafe fn chi_iota<V: Lanes>(b: &[V; 25], rc: u64) -> [V; 25] {
        unsafe {
            let mut a = [b[0]; 25];
            for y in 0..5 {
                for x in 0..5 {
                    a[x + 5 * y] = V::chi(b[x + 5 * y], b[(x + 1) % 5 + 5 * y], b[(x + 2) % 5 + 5 * y]);
                }
            }
            a[0] = V::xor(a[0], V::splat(rc));
            a
        }
    }

    /// Theta, rho and pi, with the rotations written out so each is a constant.
    #[inline(always)]
    unsafe fn theta_rho_pi_v<V: Lanes>(a: &[V; 25]) -> [V; 25] {
        unsafe {
            let c0 = V::xor5(a[0], a[5], a[10], a[15], a[20]);
            let c1 = V::xor5(a[1], a[6], a[11], a[16], a[21]);
            let c2 = V::xor5(a[2], a[7], a[12], a[17], a[22]);
            let c3 = V::xor5(a[3], a[8], a[13], a[18], a[23]);
            let c4 = V::xor5(a[4], a[9], a[14], a[19], a[24]);
            let d0 = V::xor(c4, V::rol(c1, 1));
            let d1 = V::xor(c0, V::rol(c2, 1));
            let d2 = V::xor(c1, V::rol(c3, 1));
            let d3 = V::xor(c2, V::rol(c4, 1));
            let d4 = V::xor(c3, V::rol(c0, 1));
            [
                V::xor(a[0], d0),
                V::rol(V::xor(a[6], d1), 44),
                V::rol(V::xor(a[12], d2), 43),
                V::rol(V::xor(a[18], d3), 21),
                V::rol(V::xor(a[24], d4), 14),
                V::rol(V::xor(a[3], d3), 28),
                V::rol(V::xor(a[9], d4), 20),
                V::rol(V::xor(a[10], d0), 3),
                V::rol(V::xor(a[16], d1), 45),
                V::rol(V::xor(a[22], d2), 61),
                V::rol(V::xor(a[1], d1), 1),
                V::rol(V::xor(a[7], d2), 6),
                V::rol(V::xor(a[13], d3), 25),
                V::rol(V::xor(a[19], d4), 8),
                V::rol(V::xor(a[20], d0), 18),
                V::rol(V::xor(a[4], d4), 27),
                V::rol(V::xor(a[5], d0), 36),
                V::rol(V::xor(a[11], d1), 10),
                V::rol(V::xor(a[17], d2), 15),
                V::rol(V::xor(a[23], d3), 56),
                V::rol(V::xor(a[2], d2), 62),
                V::rol(V::xor(a[8], d3), 55),
                V::rol(V::xor(a[14], d4), 39),
                V::rol(V::xor(a[15], d0), 41),
                V::rol(V::xor(a[21], d1), 2),
            ]
        }
    }

    /// Lane 0 after the last round: `B[0] ^ (!B[1] & B[2]) ^ rc` needs only `C`, `D[0..3]` and
    /// lanes 0, 6 and 12.
    #[inline(always)]
    unsafe fn last_round_lane0<V: Lanes>(a: &[V; 25], rc: u64) -> V {
        unsafe {
            let c0 = V::xor5(a[0], a[5], a[10], a[15], a[20]);
            let c1 = V::xor5(a[1], a[6], a[11], a[16], a[21]);
            let c2 = V::xor5(a[2], a[7], a[12], a[17], a[22]);
            let c3 = V::xor5(a[3], a[8], a[13], a[18], a[23]);
            let c4 = V::xor5(a[4], a[9], a[14], a[19], a[24]);
            let b0 = V::xor(a[0], V::xor(c4, V::rol(c1, 1)));
            let b1 = V::rol(V::xor(a[6], V::xor(c0, V::rol(c2, 1))), 44);
            let b2 = V::rol(V::xor(a[12], V::xor(c1, V::rol(c3, 1))), 43);
            V::xor(V::chi(b0, b1, b2), V::splat(rc))
        }
    }

    #[inline(always)]
    unsafe fn scan<V: Lanes>(seed: &[u64; 4], start: u64, count: u64, mask: u64) -> Option<u64> {
        let shared: State = theta_rho_pi(&pow_state(seed, 0));
        unsafe {
            let mut lanes = [V::splat(0); 25];
            for (v, &x) in lanes.iter_mut().zip(&shared) {
                *v = V::splat(x);
            }
            let shared = lanes;
            let width = V::WIDTH as u64;
            let mut off = 0u64;
            while off < count {
                let n = V::nonces(start.wrapping_add(off));
                let mut b = shared;
                for &(i, r) in &NONCE_TERMS {
                    b[i] = V::xor(b[i], if r == 0 { n } else { V::rol(n, r) });
                }
                let mut a = chi_iota(&b, RC[12]);
                for &rc in &RC[13..23] {
                    a = chi_iota(&theta_rho_pi_v(&a), rc);
                }
                let live = if count - off >= width { (1u32 << V::WIDTH) - 1 } else { (1u32 << (count - off)) - 1 };
                let hits = V::zero_lanes(last_round_lane0(&a, RC[23]), mask) & live;
                if hits != 0 {
                    crate::opcount::count(crate::opcount::Op::Permutation12, off + width);
                    return Some(start.wrapping_add(off + hits.trailing_zeros() as u64));
                }
                off += width;
            }
            crate::opcount::count(crate::opcount::Op::Permutation12, off);
            None
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn scan_avx2(seed: &[u64; 4], start: u64, count: u64, mask: u64) -> Option<u64> {
        unsafe { scan::<__m256i>(seed, start, count, mask) }
    }

    #[target_feature(enable = "avx512f")]
    pub(super) unsafe fn scan_avx512(seed: &[u64; 4], start: u64, count: u64, mask: u64) -> Option<u64> {
        unsafe { scan::<__m512i>(seed, start, count, mask) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::turboshake256;

    fn seed(k: u64) -> [u64; 4] {
        let mut x = k.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32_D192_ED03;
        [(); 4].map(|_| {
            x ^= x >> 29;
            x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
            x
        })
    }

    #[test]
    fn pow_state_is_turboshake256_of_seed_and_nonce() {
        for k in 0..16 {
            let (s, n) = (seed(k), k.wrapping_mul(0x1234_5678_9ABC_DEF1));
            let mut msg = Vec::new();
            for w in s.iter().chain([n].iter()) {
                msg.extend_from_slice(&w.to_le_bytes());
            }
            let mut out = [0u8; 8];
            turboshake256(&msg, DOMAIN_IDEAL_ORACLE, &mut out);
            let mut st = pow_state(&s, n);
            keccak_p(&mut st, 12);
            assert_eq!(st[0], u64::from_le_bytes(out));
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn nonce_terms_are_the_linear_image_of_lane_4() {
        use super::x86::{NONCE_TERMS, theta_rho_pi};
        let s = seed(7);
        let base = theta_rho_pi(&pow_state(&s, 0));
        for n in [1u64, 0x8000_0000_0000_0001, 0xDEAD_BEEF_0123_4567, u64::MAX] {
            let mut want = base;
            for &(i, r) in &NONCE_TERMS {
                want[i] ^= n.rotate_left(r);
            }
            assert_eq!(theta_rho_pi(&pow_state(&s, n)), want);
        }
    }

    /// Every nonce of a range is scanned (all lane offsets and partial batches) and the least
    /// clearing nonce is returned, against the scalar permutation.
    #[test]
    fn scan_returns_the_least_clearing_nonce_of_every_range() {
        for k in 0..6 {
            let s = seed(k);
            for bits in [0u32, 1, 3, 6, 9] {
                let ok: Vec<bool> = (0..600u64).map(|n| pow_ok(&s, n, bits)).collect();
                for start in [0u64, 1, 3, 5, 7, 100] {
                    for count in [0u64, 1, 2, 3, 4, 5, 7, 8, 9, 17, 300] {
                        let want = (start..start + count).find(|&n| ok[n as usize]);
                        assert_eq!(pow_scan(&s, start, count, bits), want, "k {k} bits {bits} start {start} count {count}");
                        assert_eq!(scan_batched(&s, start, count, low_mask(bits)), want);
                    }
                }
            }
        }
    }

    /// Chunks are claimed in order up to the last nonce and not again from zero.
    #[cfg(feature = "std")]
    #[test]
    fn chunks_end_at_the_top_of_the_nonces() {
        let next = core::sync::atomic::AtomicU64::new(0);
        assert_eq!([claim_chunk(&next), claim_chunk(&next)], [Some(0), Some(CHUNK)]);
        let next = core::sync::atomic::AtomicU64::new(u64::MAX / CHUNK);
        assert_eq!(claim_chunk(&next), Some(u64::MAX - (CHUNK - 1)));
        assert_eq!([claim_chunk(&next), claim_chunk(&next)], [None, None]);
    }

    #[cfg(feature = "std")]
    #[test]
    fn grind_returns_the_sequential_minimum() {
        for k in 0..4 {
            let s = seed(k);
            for bits in [0u32, 4, 12, 16, 18] {
                let want = (0u64..).find(|&n| pow_ok(&s, n, bits)).unwrap();
                assert_eq!(grind_pow(&s, bits), want, "k {k} bits {bits}");
            }
        }
    }
}
