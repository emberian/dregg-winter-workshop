//! Carryless `64 x 64 -> 128`-bit multiplication over `GF(2)[X]` and runtime-cached SIMD
//! dispatch (`vpclmulqdq+avx2`, `pclmulqdq+avx2`, `pclmulqdq`, `aarch64 pmull`).

use std::sync::OnceLock;

/// Branch-free portable carryless multiplication over `GF(2)[X]`.
#[inline(always)]
pub const fn clmul_portable(a: u64, b: u64) -> u128 {
    let a128 = a as u128;
    let mut acc = 0u128;
    let mut i = 0u32;
    while i < 64 {
        let bit = (b >> i) & 1;
        let mask = 0u128.wrapping_sub(bit as u128);
        acc ^= (a128 & mask) << i;
        i += 1;
    }
    acc
}

/// Carryless `32 x 32 -> 64`-bit product by integer multiplication: operands are split into four
/// bit classes modulo 4, so each partial product sums at most 8 bits per position and never carries
/// into the next set position, and the carries that land between positions are masked away.
#[inline(always)]
const fn clmul32_imul(x: u64, y: u64) -> u64 {
    const M0: u64 = 0x1111_1111_1111_1111;
    let (x0, x1, x2, x3) = (x & M0, x & (M0 << 1), x & (M0 << 2), x & (M0 << 3));
    let (y0, y1, y2, y3) = (y & M0, y & (M0 << 1), y & (M0 << 2), y & (M0 << 3));
    let z0 = x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2) ^ x3.wrapping_mul(y1);
    let z1 = x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3) ^ x3.wrapping_mul(y2);
    let z2 = x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0) ^ x3.wrapping_mul(y3);
    let z3 = x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1) ^ x3.wrapping_mul(y0);
    (z0 & M0) | (z1 & (M0 << 1)) | (z2 & (M0 << 2)) | (z3 & (M0 << 3))
}

/// Carryless `64 x 64 -> 128`-bit multiplication from three [`clmul32_imul`] products
/// (Karatsuba over 32-bit halves). On `wasm32`, which has no carryless multiply instruction but a
/// native 64-bit integer multiply, this replaces the table method of [`clmul_window`].
#[inline]
pub const fn clmul_imul(a: u64, b: u64) -> u128 {
    const LO: u64 = 0xFFFF_FFFF;
    let (a0, a1, b0, b1) = (a & LO, a >> 32, b & LO, b >> 32);
    let lo = clmul32_imul(a0, b0);
    let hi = clmul32_imul(a1, b1);
    let mid = clmul32_imul(a0 ^ a1, b0 ^ b1) ^ lo ^ hi;
    (lo as u128) ^ ((mid as u128) << 32) ^ ((hi as u128) << 64)
}

/// Portable carryless multiplication with a 4-bit window: a table of `a * u` for the sixteen
/// polynomials `u` of degree below 4, then one table lookup, shift and XOR per nibble of `b`.
/// On `wasm32` it is [`clmul_imul`].
#[inline]
pub fn clmul_window(a: u64, b: u64) -> u128 {
    #[cfg(target_arch = "wasm32")]
    return clmul_imul(a, b);
    #[allow(unreachable_code)]
    clmul_window_table(a, b)
}

/// The table method behind [`clmul_window`].
#[inline]
pub fn clmul_window_table(a: u64, b: u64) -> u128 {
    let a = a as u128;
    let mut tab = [0u128; 16];
    tab[1] = a;
    tab[2] = a << 1;
    tab[3] = tab[2] ^ a;
    tab[4] = a << 2;
    tab[5] = tab[4] ^ a;
    tab[6] = tab[4] ^ tab[2];
    tab[7] = tab[6] ^ a;
    tab[8] = a << 3;
    for u in 9..16 {
        tab[u] = tab[8] ^ tab[u - 8];
    }
    let mut acc = 0u128;
    for i in 0..16 {
        acc ^= tab[((b >> (4 * i)) & 15) as usize] << (4 * i);
    }
    acc
}

/// Which implementation [`clmul_u64`] uses in this process.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// The instruction is enabled at compile time and inlined.
    Inline,
    /// The instruction was found at run time; whole-function/whole-loop kernels in `ext` and
    /// `pcs` run under `#[target_feature]` without per-call dispatch overhead.
    Detected,
    /// No hardware carryless multiply instruction: [`clmul_window`].
    Portable,
}

/// Runtime-cached SIMD ISA tier for whole-function and whole-loop carryless kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SimdLevel {
    #[cfg(target_arch = "x86_64")]
    VpclmulAvx2,
    #[cfg(target_arch = "x86_64")]
    PclmulAvx2,
    #[cfg(target_arch = "x86_64")]
    Pclmul,
    #[cfg(target_arch = "aarch64")]
    ArmPmull,
    Portable,
}

#[inline(always)]
pub(crate) fn simd_level() -> SimdLevel {
    static LEVEL: OnceLock<SimdLevel> = OnceLock::new();
    *LEVEL.get_or_init(|| {
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("vpclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                return SimdLevel::VpclmulAvx2;
            }
            if std::arch::is_x86_feature_detected!("pclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                return SimdLevel::PclmulAvx2;
            }
            if std::arch::is_x86_feature_detected!("pclmulqdq") {
                return SimdLevel::Pclmul;
            }
        }
        #[cfg(target_arch = "aarch64")]
        {
            if std::arch::is_aarch64_feature_detected!("aes") && std::arch::is_aarch64_feature_detected!("pmull") {
                return SimdLevel::ArmPmull;
            }
        }
        SimdLevel::Portable
    })
}

#[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
#[inline(always)]
fn clmul_hw_inline(a: u64, b: u64) -> u128 {
    use core::arch::x86_64::{_mm_clmulepi64_si128, _mm_set_epi64x, _mm_storeu_si128};
    // SAFETY: `target_feature = "pclmulqdq"` is enabled at compile time.
    unsafe {
        let prod = _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a as i64), _mm_set_epi64x(0, b as i64));
        let mut out = 0u128;
        _mm_storeu_si128((&raw mut out).cast(), prod);
        out
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
#[inline(always)]
fn clmul_hw_inline(a: u64, b: u64) -> u128 {
    // SAFETY: `target_feature = "aes"` enables `PMULL` (`vmull_p64`) for this build.
    unsafe { core::arch::aarch64::vmull_p64(a, b) }
}

/// # Safety
/// The CPU must support `PCLMULQDQ`.
#[cfg(all(target_arch = "x86_64", not(target_feature = "pclmulqdq")))]
#[target_feature(enable = "pclmulqdq")]
unsafe fn clmul_x86(a: u64, b: u64) -> u128 {
    use core::arch::x86_64::{_mm_clmulepi64_si128, _mm_set_epi64x, _mm_storeu_si128};
    let prod = _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a as i64), _mm_set_epi64x(0, b as i64));
    let mut out = 0u128;
    // SAFETY: `out` is 16 writable bytes.
    unsafe { _mm_storeu_si128((&raw mut out).cast(), prod) };
    out
}

/// # Safety
/// The CPU must support `PMULL` (`aes` feature).
#[cfg(all(target_arch = "aarch64", not(target_feature = "aes")))]
#[target_feature(enable = "aes")]
unsafe fn clmul_arm(a: u64, b: u64) -> u128 {
    core::arch::aarch64::vmull_p64(a, b)
}

/// The implementation [`clmul_u64`] uses.
pub fn backend() -> Backend {
    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_feature = "aes")
    ))]
    return Backend::Inline;
    #[allow(unreachable_code)]
    #[allow(unreachable_patterns)]
    match simd_level() {
        SimdLevel::Portable => Backend::Portable,
        _ => Backend::Detected,
    }
}

/// Carryless `64 x 64 -> 128` multiplication: `PCLMULQDQ` on `x86_64`, `PMULL` on `aarch64`.
#[inline(always)]
pub fn clmul_u64(a: u64, b: u64) -> u128 {
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 1);
    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_feature = "aes")
    ))]
    return clmul_hw_inline(a, b);
    #[cfg(all(target_arch = "x86_64", not(target_feature = "pclmulqdq")))]
    return match simd_level() {
        SimdLevel::VpclmulAvx2 | SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => {
            // SAFETY: `simd_level` verified `PCLMULQDQ`.
            unsafe { clmul_x86(a, b) }
        }
        SimdLevel::Portable => clmul_window(a, b),
    };
    #[cfg(all(target_arch = "aarch64", not(target_feature = "aes")))]
    return match simd_level() {
        SimdLevel::ArmPmull => {
            // SAFETY: `simd_level` verified `PMULL`.
            unsafe { clmul_arm(a, b) }
        }
        SimdLevel::Portable => clmul_window(a, b),
    };
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    return clmul_window(a, b);
}

/// Whole-loop additive-FFT butterfly kernel (`out_pair[0] = lo = src[base+j] ^ (tw * o)`,
/// `out_pair[1] = lo ^ o`) compiled under a single `#[target_feature]` boundary so every
/// `GF(2^64)` multiply stays in SIMD registers with zero per-butterfly dispatch or call overhead.
pub(crate) fn additive_fft_chunk(
    src: &[crate::gf64::GF2_64],
    out_chunk: &mut [crate::gf64::GF2_64],
    p_start: usize,
    half_bits: usize,
    half: usize,
    half_mask: usize,
    block: usize,
    lut: &[[crate::gf64::GF2_64; 256]; 4],
) {
    dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, (out_chunk.len() / 2) as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, (out_chunk.len() / 2) as u64);
    #[cfg(target_arch = "x86_64")]
    match simd_level() {
        SimdLevel::VpclmulAvx2 => {
            // SAFETY: `vpclmulqdq` + `avx2` verified by `simd_level`.
            unsafe {
                additive_fft_chunk_vpclmul(src, out_chunk, p_start, half_bits, half, half_mask, block, lut);
            }
            return;
        }
        SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => {
            // SAFETY: `pclmulqdq` verified by `simd_level`.
            unsafe {
                additive_fft_chunk_pclmul(src, out_chunk, p_start, half_bits, half, half_mask, block, lut);
            }
            return;
        }
        SimdLevel::Portable => {}
    }
    #[cfg(target_arch = "aarch64")]
    if simd_level() == SimdLevel::ArmPmull {
        // SAFETY: `aes`+`pmull` verified by `simd_level`.
        unsafe {
            additive_fft_chunk_arm(src, out_chunk, p_start, half_bits, half, half_mask, block, lut);
        }
        return;
    }
    for (k, out_pair) in out_chunk.chunks_exact_mut(2).enumerate() {
        let p = p_start + k;
        let b = p >> half_bits;
        let j = p & half_mask;
        let base = b * block;
        let jb = (j as u32).to_le_bytes();
        let tw = lut[0][jb[0] as usize].0
            ^ lut[1][jb[1] as usize].0
            ^ lut[2][jb[2] as usize].0
            ^ lut[3][jb[3] as usize].0;
        let o = src[base + half + j].0;
        let prod = crate::gf64::reduce128(clmul_window(tw, o));
        let lo = src[base + j].0 ^ prod;
        out_pair[0] = crate::gf64::GF2_64(lo);
        out_pair[1] = crate::gf64::GF2_64(lo ^ o);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
unsafe fn additive_fft_chunk_pclmul(
    src: &[crate::gf64::GF2_64],
    out_chunk: &mut [crate::gf64::GF2_64],
    p_start: usize,
    half_bits: usize,
    half: usize,
    half_mask: usize,
    block: usize,
    lut: &[[crate::gf64::GF2_64; 256]; 4],
) {
    use core::arch::x86_64::*;
    let poly = _mm_set_epi64x(0, crate::gf64::MOD_POLY_LOW as i64);
    for (k, out_pair) in out_chunk.chunks_exact_mut(2).enumerate() {
        let p = p_start + k;
        let b = p >> half_bits;
        let j = p & half_mask;
        let base = b * block;
        let jb = (j as u32).to_le_bytes();
        let tw = lut[0][jb[0] as usize].0
            ^ lut[1][jb[1] as usize].0
            ^ lut[2][jb[2] as usize].0
            ^ lut[3][jb[3] as usize].0;
        let o = src[base + half + j].0;
        let prod = _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, tw as i64), _mm_set_epi64x(0, o as i64));
        let t1 = _mm_clmulepi64_si128::<0x01>(prod, poly);
        let t2 = _mm_clmulepi64_si128::<0x01>(t1, poly);
        let red = _mm_cvtsi128_si64(_mm_xor_si128(_mm_xor_si128(prod, t1), t2)) as u64;
        let lo = src[base + j].0 ^ red;
        out_pair[0] = crate::gf64::GF2_64(lo);
        out_pair[1] = crate::gf64::GF2_64(lo ^ o);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "vpclmulqdq,avx2")]
unsafe fn additive_fft_chunk_vpclmul(
    src: &[crate::gf64::GF2_64],
    out_chunk: &mut [crate::gf64::GF2_64],
    p_start: usize,
    half_bits: usize,
    half: usize,
    half_mask: usize,
    block: usize,
    lut: &[[crate::gf64::GF2_64; 256]; 4],
) {
    use core::arch::x86_64::*;
    let poly2 = _mm256_set_epi64x(0, crate::gf64::MOD_POLY_LOW as i64, 0, crate::gf64::MOD_POLY_LOW as i64);
    let pairs = out_chunk.len() / 2;
    let mut k = 0usize;
    while k + 2 <= pairs {
        let p0 = p_start + k;
        let p1 = p0 + 1;
        let (b0, j0) = (p0 >> half_bits, p0 & half_mask);
        let (b1, j1) = (p1 >> half_bits, p1 & half_mask);
        let base0 = b0 * block;
        let base1 = b1 * block;
        let jb0 = (j0 as u32).to_le_bytes();
        let jb1 = (j1 as u32).to_le_bytes();
        let tw0 = lut[0][jb0[0] as usize].0
            ^ lut[1][jb0[1] as usize].0
            ^ lut[2][jb0[2] as usize].0
            ^ lut[3][jb0[3] as usize].0;
        let tw1 = lut[0][jb1[0] as usize].0
            ^ lut[1][jb1[1] as usize].0
            ^ lut[2][jb1[2] as usize].0
            ^ lut[3][jb1[3] as usize].0;
        let o0 = src[base0 + half + j0].0;
        let o1 = src[base1 + half + j1].0;
        let va = _mm256_set_epi64x(0, tw1 as i64, 0, tw0 as i64);
        let vb = _mm256_set_epi64x(0, o1 as i64, 0, o0 as i64);
        let prod = _mm256_clmulepi64_epi128::<0x00>(va, vb);
        let t1 = _mm256_clmulepi64_epi128::<0x01>(prod, poly2);
        let t2 = _mm256_clmulepi64_epi128::<0x01>(t1, poly2);
        let red = _mm256_xor_si256(_mm256_xor_si256(prod, t1), t2);
        let r0 = _mm256_extract_epi64::<0>(red) as u64;
        let r1 = _mm256_extract_epi64::<2>(red) as u64;
        let lo0 = src[base0 + j0].0 ^ r0;
        let lo1 = src[base1 + j1].0 ^ r1;
        out_chunk[2 * k] = crate::gf64::GF2_64(lo0);
        out_chunk[2 * k + 1] = crate::gf64::GF2_64(lo0 ^ o0);
        out_chunk[2 * k + 2] = crate::gf64::GF2_64(lo1);
        out_chunk[2 * k + 3] = crate::gf64::GF2_64(lo1 ^ o1);
        k += 2;
    }
    if k < pairs {
        // SAFETY: `vpclmulqdq` implies `pclmulqdq`.
        unsafe {
            additive_fft_chunk_pclmul(src, &mut out_chunk[2 * k..], p_start + k, half_bits, half, half_mask, block, lut);
        }
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
unsafe fn additive_fft_chunk_arm(
    src: &[crate::gf64::GF2_64],
    out_chunk: &mut [crate::gf64::GF2_64],
    p_start: usize,
    half_bits: usize,
    half: usize,
    half_mask: usize,
    block: usize,
    lut: &[[crate::gf64::GF2_64; 256]; 4],
) {
    for (k, out_pair) in out_chunk.chunks_exact_mut(2).enumerate() {
        let p = p_start + k;
        let b = p >> half_bits;
        let j = p & half_mask;
        let base = b * block;
        let jb = (j as u32).to_le_bytes();
        let tw = lut[0][jb[0] as usize].0
            ^ lut[1][jb[1] as usize].0
            ^ lut[2][jb[2] as usize].0
            ^ lut[3][jb[3] as usize].0;
        let o = src[base + half + j].0;
        let prod = core::arch::aarch64::vmull_p64(tw, o);
        let lo = src[base + j].0 ^ crate::gf64::reduce128(prod);
        out_pair[0] = crate::gf64::GF2_64(lo);
        out_pair[1] = crate::gf64::GF2_64(lo ^ o);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn hardware_matches_portable_clmul() {
        let edges = [0u64, 1, 2, 3, u64::MAX, 1 << 63, 0x8000_0000_0000_0001];
        for &a in &edges {
            for &b in &edges {
                assert_eq!(clmul_u64(a, b), clmul_portable(a, b));
                assert_eq!(clmul_window(a, b), clmul_portable(a, b));
                assert_eq!(clmul_window_table(a, b), clmul_portable(a, b));
                assert_eq!(clmul_imul(a, b), clmul_portable(a, b));
            }
        }
        let mut rng = SplitMix64::new(101);
        for _ in 0..50_000 {
            let (a, b) = (rng.next_u64(), rng.next_u64());
            assert_eq!(clmul_u64(a, b), clmul_portable(a, b));
            assert_eq!(clmul_u64(a, b), clmul_u64(b, a));
            assert_eq!(clmul_window(a, b), clmul_portable(a, b));
            assert_eq!(clmul_window_table(a, b), clmul_portable(a, b));
            assert_eq!(clmul_imul(a, b), clmul_portable(a, b));
        }
    }
}
