//! Carryless `64 x 64 -> 128`-bit multiplication over `GF(2)[X]` and runtime-cached SIMD
//! dispatch (`avx512+vpclmulqdq`, `vpclmulqdq+avx2`, `pclmulqdq+avx2`, `pclmulqdq`, `aarch64 pmull`).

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
///
/// Note: `clmul_window_table` performs data-dependent 16-entry array indexing and is intended ONLY
/// for public-data benchmarks; secret-bearing portable paths use constant-time [`clmul_imul`] /
/// [`clmul_portable`]. On `wasm32` it delegates to [`clmul_imul`].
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
    /// No hardware carryless multiply instruction: constant-time [`clmul_imul`].
    Portable,
}

/// Runtime-cached SIMD ISA tier for whole-function and whole-loop carryless kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SimdLevel {
    #[cfg(target_arch = "x86_64")]
    Avx512Vpclmul,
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
            if std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
                && std::arch::is_x86_feature_detected!("vpclmulqdq")
            {
                return SimdLevel::Avx512Vpclmul;
            }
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
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        {
            if std::arch::is_aarch64_feature_detected!("aes") && std::arch::is_aarch64_feature_detected!("pmull") {
                return SimdLevel::ArmPmull;
            }
        }
        SimdLevel::Portable
    })
}

/// Whether this CPU supports `AVX-512F + AVX-512VL + AVX-512BW + AVX-512VBMI + GFNI`.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn has_avx512_gfni_vbmi() -> bool {
    static HAS: OnceLock<bool> = OnceLock::new();
    *HAS.get_or_init(|| {
        std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512vl")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512vbmi")
            && std::arch::is_x86_feature_detected!("gfni")
    })
}

/// Whether this CPU supports `AVX-512F + AVX-512VL + AVX-512BW + AVX-512VBMI + GFNI` (false on non-`x86_64`).
#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
pub const fn has_avx512_gfni_vbmi() -> bool {
    false
}

/// Whether this CPU supports `AVX2 + GFNI` (`_mm256_gf2p8affine_epi64_epi8`).
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn has_avx2_gfni() -> bool {
    static HAS: OnceLock<bool> = OnceLock::new();
    *HAS.get_or_init(|| {
        std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("gfni")
    })
}

/// Whether this CPU supports `AVX2 + GFNI` (false on non-`x86_64`).
#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
pub const fn has_avx2_gfni() -> bool {
    false
}

/// Whether this CPU supports `AVX-512F`.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn has_avx512f() -> bool {
    static HAS: OnceLock<bool> = OnceLock::new();
    *HAS.get_or_init(|| std::arch::is_x86_feature_detected!("avx512f"))
}

/// Whether this CPU supports `AVX-512F` (false on non-`x86_64`).
#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
pub const fn has_avx512f() -> bool {
    false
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

/// Carryless `64 x 64 -> 128` multiplication: `PCLMULQDQ` on `x86_64`, `PMULL` on `aarch64`,
/// and constant-time table-free [`clmul_imul`] on portable targets.
#[inline(always)]
pub fn clmul_u64(a: u64, b: u64) -> u128 {
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 1);
    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_endian = "little", target_feature = "aes")
    ))]
    return clmul_hw_inline(a, b);
    #[cfg(all(target_arch = "x86_64", not(target_feature = "pclmulqdq")))]
    return match simd_level() {
        SimdLevel::Avx512Vpclmul | SimdLevel::VpclmulAvx2 | SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => {
            // SAFETY: `simd_level` verified `PCLMULQDQ`.
            unsafe { clmul_x86(a, b) }
        }
        SimdLevel::Portable => clmul_imul(a, b),
    };
    #[cfg(all(target_arch = "aarch64", not(all(target_endian = "little", target_feature = "aes"))))]
    return match simd_level() {
        SimdLevel::ArmPmull => {
            // SAFETY: `simd_level` verified little-endian `PMULL`.
            unsafe { clmul_arm(a, b) }
        }
        SimdLevel::Portable => clmul_imul(a, b),
    };
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    return clmul_imul(a, b);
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
        SimdLevel::Avx512Vpclmul => {
            // SAFETY: `avx512f` + `avx512vl` + `vpclmulqdq` verified by `simd_level`.
            unsafe {
                additive_fft_chunk_avx512(src, out_chunk, p_start, half_bits, half, half_mask, block, lut);
            }
            return;
        }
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
    additive_fft_chunk_portable(src, out_chunk, p_start, half_bits, half, half_mask, block, lut);
}

fn additive_fft_chunk_portable(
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
        let prod = crate::gf64::reduce128(clmul_imul(tw, o));
        let lo = src[base + j].0 ^ prod;
        out_pair[0] = crate::gf64::GF2_64(lo);
        out_pair[1] = crate::gf64::GF2_64(lo ^ o);
    }
}

/// Eight-wide `AVX-512 + VPCLMULQDQ` additive-FFT butterfly: computes 8 `GF(2^64)` products
/// with two 512-bit `vpclmulqdq` instructions and reduces all 8 simultaneously via shift/`vpternlogq`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
unsafe fn additive_fft_chunk_avx512(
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

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    unsafe fn fft8_step(
        tw8: __m512i,
        o8: __m512i,
        s8: __m512i,
        idx_lo: __m512i,
        idx_hi: __m512i,
        dst: *mut u64,
    ) {
        let p_even = _mm512_clmulepi64_epi128::<0x00>(tw8, o8);
        let p_odd = _mm512_clmulepi64_epi128::<0x11>(tw8, o8);
        let l = _mm512_unpacklo_epi64(p_even, p_odd);
        let h = _mm512_unpackhi_epi64(p_even, p_odd);
        let t = _mm512_ternarylogic_epi64::<0x96>(
            h,
            _mm512_srli_epi64::<63>(h),
            _mm512_srli_epi64::<61>(h),
        );
        let g = _mm512_xor_si512(t, _mm512_srli_epi64::<60>(h));
        let lg = _mm512_ternarylogic_epi64::<0x96>(l, s8, g);
        let lg13 = _mm512_ternarylogic_epi64::<0x96>(
            lg,
            _mm512_slli_epi64::<1>(g),
            _mm512_slli_epi64::<3>(g),
        );
        let lo8 = _mm512_xor_si512(lg13, _mm512_slli_epi64::<4>(g));
        let hi8 = _mm512_xor_si512(lo8, o8);
        let p0 = _mm512_unpacklo_epi64(lo8, hi8);
        let p1 = _mm512_unpackhi_epi64(lo8, hi8);
        let z0 = _mm512_permutex2var_epi64(p0, idx_lo, p1);
        let z1 = _mm512_permutex2var_epi64(p0, idx_hi, p1);
        // SAFETY: caller verified at least 16 writable `u64` entries at `dst`.
        unsafe {
            _mm512_storeu_si512(dst.cast(), z0);
            _mm512_storeu_si512(dst.add(8).cast(), z1);
        }
    }

    let idx_lo = _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0);
    let idx_hi = _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4);
    let pairs = out_chunk.len() / 2;
    let src_ptr = src.as_ptr().cast::<u64>();
    let out_ptr = out_chunk.as_mut_ptr().cast::<u64>();
    let lut0_ptr = lut[0].as_ptr().cast::<u64>();
    let mut k = 0usize;

    if half >= 8 {
        while k < pairs {
            let p = p_start + k;
            let b = p >> half_bits;
            let j = p & half_mask;
            let base = b * block;
            if k + 8 <= pairs && (j & 7) == 0 && j + 8 <= half {
                let jb = (j as u32).to_le_bytes();
                let tw_hi = lut[1][jb[1] as usize].0
                    ^ lut[2][jb[2] as usize].0
                    ^ lut[3][jb[3] as usize].0;
                // SAFETY: `jb[0] <= 248`, `base + half + j + 8 <= src.len()`, `2 * k + 16 <= out_chunk.len()`.
                let (tw8, o8, s8) = unsafe {
                    let tw_lo = _mm512_loadu_si512(lut0_ptr.add(jb[0] as usize).cast());
                    (
                        _mm512_xor_si512(tw_lo, _mm512_set1_epi64(tw_hi as i64)),
                        _mm512_loadu_si512(src_ptr.add(base + half + j).cast()),
                        _mm512_loadu_si512(src_ptr.add(base + j).cast()),
                    )
                };
                unsafe { fft8_step(tw8, o8, s8, idx_lo, idx_hi, out_ptr.add(2 * k)) };
                k += 8;
            } else {
                unsafe {
                    additive_fft_chunk_pclmul(
                        src,
                        &mut out_chunk[2 * k..2 * k + 2],
                        p,
                        half_bits,
                        half,
                        half_mask,
                        block,
                        lut,
                    );
                }
                k += 1;
            }
        }
        return;
    }

    // Small-stride rounds (`half` in `{1, 2, 4}`): hoist constant twiddles and deinterleave two ZMM loads.
    let tw_hi0 = lut[1][0].0 ^ lut[2][0].0 ^ lut[3][0].0;
    let (tw8, idx_s, idx_o) = match half {
        4 => {
            let t0 = (lut[0][0].0 ^ tw_hi0) as i64;
            let t1 = (lut[0][1].0 ^ tw_hi0) as i64;
            let t2 = (lut[0][2].0 ^ tw_hi0) as i64;
            let t3 = (lut[0][3].0 ^ tw_hi0) as i64;
            (
                _mm512_set_epi64(t3, t2, t1, t0, t3, t2, t1, t0),
                _mm512_set_epi64(11, 10, 9, 8, 3, 2, 1, 0),
                _mm512_set_epi64(15, 14, 13, 12, 7, 6, 5, 4),
            )
        }
        2 => {
            let t0 = (lut[0][0].0 ^ tw_hi0) as i64;
            let t1 = (lut[0][1].0 ^ tw_hi0) as i64;
            (
                _mm512_set_epi64(t1, t0, t1, t0, t1, t0, t1, t0),
                _mm512_set_epi64(13, 12, 9, 8, 5, 4, 1, 0),
                _mm512_set_epi64(15, 14, 11, 10, 7, 6, 3, 2),
            )
        }
        _ => (
            _mm512_set1_epi64((lut[0][0].0 ^ tw_hi0) as i64),
            _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0),
            _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1),
        ),
    };
    while k < pairs {
        let p = p_start + k;
        let j = p & half_mask;
        if k + 8 <= pairs && j == 0 {
            let base = (p >> half_bits) * block;
            // SAFETY: 8 pairs across contiguous blocks read `16` `u64` entries starting at `base`.
            let (v0, v1) = unsafe {
                (
                    _mm512_loadu_si512(src_ptr.add(base).cast()),
                    _mm512_loadu_si512(src_ptr.add(base + 8).cast()),
                )
            };
            let s8 = _mm512_permutex2var_epi64(v0, idx_s, v1);
            let o8 = _mm512_permutex2var_epi64(v0, idx_o, v1);
            unsafe { fft8_step(tw8, o8, s8, idx_lo, idx_hi, out_ptr.add(2 * k)) };
            k += 8;
        } else {
            unsafe {
                additive_fft_chunk_pclmul(
                    src,
                    &mut out_chunk[2 * k..2 * k + 2],
                    p,
                    half_bits,
                    half,
                    half_mask,
                    block,
                    lut,
                );
            }
            k += 1;
        }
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
    use core::arch::aarch64::*;

    #[inline]
    #[target_feature(enable = "neon,aes")]
    unsafe fn reduce_pair_arm(p0: u128, p1: u128) -> [u64; 2] {
        // SAFETY: little-endian 128-bit values reinterpret directly as `(lo, hi)` `uint64x2_t`.
        let v0: uint64x2_t = unsafe { core::mem::transmute(p0) };
        let v1: uint64x2_t = unsafe { core::mem::transmute(p1) };
        let l = vuzp1q_u64(v0, v1);
        let h = vuzp2q_u64(v0, v1);
        let g = veorq_u64(
            veorq_u64(h, vshrq_n_u64::<63>(h)),
            veorq_u64(vshrq_n_u64::<61>(h), vshrq_n_u64::<60>(h)),
        );
        let lg = veorq_u64(l, g);
        let g13 = veorq_u64(vshlq_n_u64::<1>(g), vshlq_n_u64::<3>(g));
        let red = veorq_u64(veorq_u64(lg, g13), vshlq_n_u64::<4>(g));
        let mut out = [0u64; 2];
        // SAFETY: `out` is 16 writable bytes.
        unsafe { vst1q_u64(out.as_mut_ptr(), red) };
        out
    }

    let pairs = out_chunk.len() / 2;
    let mut k = 0usize;
    // Unroll 4-wide to hide 3-cycle `pmull` latency across Apple Silicon execution pipes.
    while k + 4 <= pairs {
        let p0 = p_start + k;
        let p1 = p0 + 1;
        let p2 = p0 + 2;
        let p3 = p0 + 3;
        let (b0, j0) = (p0 >> half_bits, p0 & half_mask);
        let (b1, j1) = (p1 >> half_bits, p1 & half_mask);
        let (b2, j2) = (p2 >> half_bits, p2 & half_mask);
        let (b3, j3) = (p3 >> half_bits, p3 & half_mask);
        let (base0, base1, base2, base3) = (b0 * block, b1 * block, b2 * block, b3 * block);
        let jb0 = (j0 as u32).to_le_bytes();
        let jb1 = (j1 as u32).to_le_bytes();
        let jb2 = (j2 as u32).to_le_bytes();
        let jb3 = (j3 as u32).to_le_bytes();
        let tw0 = lut[0][jb0[0] as usize].0 ^ lut[1][jb0[1] as usize].0 ^ lut[2][jb0[2] as usize].0 ^ lut[3][jb0[3] as usize].0;
        let tw1 = lut[0][jb1[0] as usize].0 ^ lut[1][jb1[1] as usize].0 ^ lut[2][jb1[2] as usize].0 ^ lut[3][jb1[3] as usize].0;
        let tw2 = lut[0][jb2[0] as usize].0 ^ lut[1][jb2[1] as usize].0 ^ lut[2][jb2[2] as usize].0 ^ lut[3][jb2[3] as usize].0;
        let tw3 = lut[0][jb3[0] as usize].0 ^ lut[1][jb3[1] as usize].0 ^ lut[2][jb3[2] as usize].0 ^ lut[3][jb3[3] as usize].0;
        let o0 = src[base0 + half + j0].0;
        let o1 = src[base1 + half + j1].0;
        let o2 = src[base2 + half + j2].0;
        let o3 = src[base3 + half + j3].0;
        let prod0 = vmull_p64(tw0, o0);
        let prod1 = vmull_p64(tw1, o1);
        let prod2 = vmull_p64(tw2, o2);
        let prod3 = vmull_p64(tw3, o3);
        let [r0, r1] = unsafe { reduce_pair_arm(prod0, prod1) };
        let [r2, r3] = unsafe { reduce_pair_arm(prod2, prod3) };
        let lo0 = src[base0 + j0].0 ^ r0;
        let lo1 = src[base1 + j1].0 ^ r1;
        let lo2 = src[base2 + j2].0 ^ r2;
        let lo3 = src[base3 + j3].0 ^ r3;
        out_chunk[2 * k] = crate::gf64::GF2_64(lo0);
        out_chunk[2 * k + 1] = crate::gf64::GF2_64(lo0 ^ o0);
        out_chunk[2 * k + 2] = crate::gf64::GF2_64(lo1);
        out_chunk[2 * k + 3] = crate::gf64::GF2_64(lo1 ^ o1);
        out_chunk[2 * k + 4] = crate::gf64::GF2_64(lo2);
        out_chunk[2 * k + 5] = crate::gf64::GF2_64(lo2 ^ o2);
        out_chunk[2 * k + 6] = crate::gf64::GF2_64(lo3);
        out_chunk[2 * k + 7] = crate::gf64::GF2_64(lo3 ^ o3);
        k += 4;
    }
    while k < pairs {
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
        let prod = vmull_p64(tw, o);
        let lo = src[base + j].0 ^ crate::gf64::reduce128(prod);
        out_chunk[2 * k] = crate::gf64::GF2_64(lo);
        out_chunk[2 * k + 1] = crate::gf64::GF2_64(lo ^ o);
        k += 1;
    }
}

/// `tw(x)` from a layer's byte lookup tables (`x < 2^32`): the twiddle at offset `x` of a half.
#[inline(always)]
fn byte_lut_twiddle(lut: &[[crate::gf64::GF2_64; 256]; 4], x: usize) -> u64 {
    let b = (x as u32).to_le_bytes();
    lut[0][b[0] as usize].0 ^ lut[1][b[1] as usize].0 ^ lut[2][b[2] as usize].0 ^ lut[3][b[3] as usize].0
}

/// The lanes [`additive_fft_group`] computes at once: its outputs come in runs of `lanes << g`
/// words, and every half it reads must hold at least `lanes` words.
pub(crate) fn additive_fft_group_lanes() -> usize {
    match simd_level() {
        #[cfg(target_arch = "x86_64")]
        SimdLevel::Avx512Vpclmul => 8,
        #[cfg(target_arch = "x86_64")]
        SimdLevel::VpclmulAvx2 | SimdLevel::PclmulAvx2 => 4,
        _ => 1,
    }
}

/// `g` consecutive layers (`1 <= g <= 3`) of the additive FFT in one pass: the layers that
/// [`additive_fft_chunk`] runs one at a time, from the layer whose half is `half` (`luts[0]`) to the
/// one whose half is `half << (g - 1)` (`luts[g - 1]`).
///
/// A layer with half `h` maps, inside each block of `2h` words, `(src[j], src[h + j])` to
/// `(out[2j], out[2j + 1]) = (src[j] + tw(j) src[h + j], out[2j] + src[h + j])`. Composed over `g`
/// layers, the `2^g` outputs `out[B b + 2^g j .. B b + 2^g (j + 1)]` (`B = half << g`) depend only on
/// the `2^g` inputs `src[B b + j + k half]`, `k < 2^g`; they are computed in registers for
/// [`additive_fft_group_lanes`] consecutive `j` at a time. `dst` is the part of the output that
/// starts at `dst_off`; both are multiples of `lanes << g`, and `half >= lanes`.
pub(crate) fn additive_fft_group(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
) {
    let g = luts.len();
    assert!((1..=3).contains(&g), "one to three layers");
    let lanes = additive_fft_group_lanes();
    assert!(half >= lanes && half.is_power_of_two(), "every half holds a run of lanes");
    assert!(dst_off.is_multiple_of(lanes << g) && dst.len().is_multiple_of(lanes << g), "whole runs");
    dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, (dst.len() / 2 * g) as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, (dst.len() / 2 * g) as u64);
    macro_rules! dispatch {
        ($f:ident) => {
            match g {
                1 => $f::<1>(src, dst, dst_off, half, luts),
                2 => $f::<2>(src, dst, dst_off, half, luts),
                _ => $f::<3>(src, dst, dst_off, half, luts),
            }
        };
    }
    match simd_level() {
        #[cfg(target_arch = "x86_64")]
        // SAFETY: `avx512f` + `avx512vl` + `vpclmulqdq` verified by `simd_level`.
        SimdLevel::Avx512Vpclmul => unsafe { dispatch!(additive_fft_group_avx512) },
        #[cfg(target_arch = "x86_64")]
        // SAFETY: `vpclmulqdq` + `avx2` verified by `simd_level`.
        SimdLevel::VpclmulAvx2 => unsafe { dispatch!(additive_fft_group_avx2) },
        #[cfg(target_arch = "x86_64")]
        // SAFETY: `pclmulqdq` + `avx2` verified by `simd_level`.
        SimdLevel::PclmulAvx2 => unsafe { dispatch!(additive_fft_group_pclmul_avx2) },
        _ => dispatch!(additive_fft_group_scalar),
    }
}

/// The body of [`additive_fft_group`] for `$lanes` lanes, in the caller's `unsafe` block: `$load(ptr)`,
/// `$store(ptr, v)`, `$xor`, `$mul(twiddles, values)`, `$set(&[u64; $lanes])`, functions with the
/// caller's target features so that they inline.
macro_rules! additive_fft_group_body {
    ($G:ident, $src:ident, $dst:ident, $dst_off:ident, $half:ident, $luts:ident,
     $lanes:literal, $zero:expr, $load:ident, $store:ident, $xor:ident, $mul:ident, $set:ident) => {{
        let n_out: usize = 1 << $G;
        let lanes: usize = $lanes;
        let block = $half << $G;
        // `small[t][q]`: lane `i` holds `tw_t(2^t i + q)`; `tw_t(2^t j0 + 2^t i + q)` is that plus
        // `tw_t(2^t j0) + tw_t(0)`, the twiddles being `F_2`-affine in the offset (linear on a
        // subspace, `tw_t(0) = 0`; shifted by `tw_t(0)` on a coset) and `j0` a multiple of `lanes`.
        let mut small = [[$zero; 4]; 3];
        let mut at_zero = [0u64; 3];
        for t in 0..$G {
            at_zero[t] = byte_lut_twiddle($luts[t], 0);
        }
        for t in 0..$G {
            for q in 0..1usize << t {
                let mut w = [0u64; $lanes];
                for (i, slot) in w.iter_mut().enumerate() {
                    *slot = byte_lut_twiddle($luts[t], (i << t) + q);
                }
                small[t][q] = $set(&w);
            }
        }
        let src_ptr = $src.as_ptr().cast::<u64>();
        let mut o = 0usize;
        while o < $dst.len() {
            let at = $dst_off + o;
            let (b, j0) = (at / block, (at % block) >> $G);
            let base = b * block + j0;
            let mut x = [$zero; 8];
            for (k, slot) in x.iter_mut().enumerate().take(n_out) {
                debug_assert!(base + k * $half + lanes <= $src.len());
                // `j0 + lanes <= half`, so `lanes` words from `base + k half` lie in block `b`.
                *slot = $load(src_ptr.add(base + k * $half));
            }
            for t in 0..$G {
                let tb = byte_lut_twiddle($luts[t], j0 << t) ^ at_zero[t];
                let tbv = $set(&[tb; $lanes]);
                let mut y = [$zero; 8];
                for a in 0..n_out >> (t + 1) {
                    for q in 0..1usize << t {
                        let u = x[((2 * a) << t) | q];
                        let v = x[((2 * a + 1) << t) | q];
                        let lo = $xor(u, $mul($xor(tbv, small[t][q]), v));
                        y[(a << (t + 1)) + 2 * q] = lo;
                        y[(a << (t + 1)) + 2 * q + 1] = $xor(lo, v);
                    }
                }
                x = y;
            }
            let mut rows = [[0u64; $lanes]; 8];
            for (row, v) in rows.iter_mut().zip(&x).take(n_out) {
                $store(row.as_mut_ptr(), *v);
            }
            for i in 0..lanes {
                for (q, row) in rows.iter().enumerate().take(n_out) {
                    $dst[o + i * n_out + q] = crate::gf64::GF2_64(row[i]);
                }
            }
            o += lanes * n_out;
        }
    }};
}

fn additive_fft_group_scalar<const G: usize>(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
) {
    #[inline(always)]
    unsafe fn load(p: *const u64) -> u64 {
        // SAFETY: the caller passes a readable word.
        unsafe { *p }
    }
    #[inline(always)]
    unsafe fn store(p: *mut u64, v: u64) {
        // SAFETY: the caller passes a writable word.
        unsafe { *p = v }
    }
    #[inline(always)]
    fn xor(a: u64, b: u64) -> u64 {
        a ^ b
    }
    #[inline(always)]
    fn mul(a: u64, b: u64) -> u64 {
        (crate::gf64::GF2_64(a) * crate::gf64::GF2_64(b)).0
    }
    #[inline(always)]
    fn set(w: &[u64; 1]) -> u64 {
        w[0]
    }

    // SAFETY: the body reads and writes `lanes` words where it passes a pointer.
    unsafe { additive_fft_group_body!(G, src, dst, dst_off, half, luts, 1, 0u64, load, store, xor, mul, set) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn additive_fft_group_avx2<const G: usize>(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
) {
    use core::arch::x86_64::*;

    /// Four `GF(2^64)` products: two `vpclmulqdq` and the shift reduction of [`crate::gf64::reduce128`].
    #[inline]
    #[target_feature(enable = "avx2,vpclmulqdq")]
    fn mul4(a: __m256i, b: __m256i) -> __m256i {
        let p_even = _mm256_clmulepi64_epi128::<0x00>(a, b);
        let p_odd = _mm256_clmulepi64_epi128::<0x11>(a, b);
        let l = _mm256_unpacklo_epi64(p_even, p_odd);
        let h = _mm256_unpackhi_epi64(p_even, p_odd);
        let g = _mm256_xor_si256(
            _mm256_xor_si256(h, _mm256_srli_epi64::<63>(h)),
            _mm256_xor_si256(_mm256_srli_epi64::<61>(h), _mm256_srli_epi64::<60>(h)),
        );
        let lg = _mm256_xor_si256(l, g);
        let g13 = _mm256_xor_si256(_mm256_slli_epi64::<1>(g), _mm256_slli_epi64::<3>(g));
        _mm256_xor_si256(_mm256_xor_si256(lg, g13), _mm256_slli_epi64::<4>(g))
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn load(p: *const u64) -> __m256i {
        // SAFETY: the caller passes `4` readable words.
        unsafe { _mm256_loadu_si256(p.cast()) }
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn store(p: *mut u64, v: __m256i) {
        // SAFETY: the caller passes `4` writable words.
        unsafe { _mm256_storeu_si256(p.cast(), v) }
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    fn xor(a: __m256i, b: __m256i) -> __m256i {
        _mm256_xor_si256(a, b)
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    fn set(w: &[u64; 4]) -> __m256i {
        // SAFETY: `w` is `4` words.
        unsafe { _mm256_loadu_si256(w.as_ptr().cast()) }
    }

    // SAFETY: the body reads and writes `lanes` words where it passes a pointer.
    unsafe { additive_fft_group_body!(G, src, dst, dst_off, half, luts, 4, _mm256_setzero_si256(), load, store, xor, mul4, set) }
}

/// [`additive_fft_group_avx2`] for CPUs with `pclmulqdq` but not `vpclmulqdq` (four 128-bit
/// products per four lanes, the reduction in `AVX2`).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,pclmulqdq")]
unsafe fn additive_fft_group_pclmul_avx2<const G: usize>(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
) {
    use core::arch::x86_64::*;

    #[inline]
    #[target_feature(enable = "avx2,pclmulqdq")]
    fn mul4(a: __m256i, b: __m256i) -> __m256i {
        let (a0, a1) = (_mm256_castsi256_si128(a), _mm256_extracti128_si256::<1>(a));
        let (b0, b1) = (_mm256_castsi256_si128(b), _mm256_extracti128_si256::<1>(b));
        let p_even = _mm256_set_m128i(_mm_clmulepi64_si128::<0x00>(a1, b1), _mm_clmulepi64_si128::<0x00>(a0, b0));
        let p_odd = _mm256_set_m128i(_mm_clmulepi64_si128::<0x11>(a1, b1), _mm_clmulepi64_si128::<0x11>(a0, b0));
        let l = _mm256_unpacklo_epi64(p_even, p_odd);
        let h = _mm256_unpackhi_epi64(p_even, p_odd);
        let g = _mm256_xor_si256(
            _mm256_xor_si256(h, _mm256_srli_epi64::<63>(h)),
            _mm256_xor_si256(_mm256_srli_epi64::<61>(h), _mm256_srli_epi64::<60>(h)),
        );
        let lg = _mm256_xor_si256(l, g);
        let g13 = _mm256_xor_si256(_mm256_slli_epi64::<1>(g), _mm256_slli_epi64::<3>(g));
        _mm256_xor_si256(_mm256_xor_si256(lg, g13), _mm256_slli_epi64::<4>(g))
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn load(p: *const u64) -> __m256i {
        // SAFETY: the caller passes `4` readable words.
        unsafe { _mm256_loadu_si256(p.cast()) }
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn store(p: *mut u64, v: __m256i) {
        // SAFETY: the caller passes `4` writable words.
        unsafe { _mm256_storeu_si256(p.cast(), v) }
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    fn xor(a: __m256i, b: __m256i) -> __m256i {
        _mm256_xor_si256(a, b)
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    fn set(w: &[u64; 4]) -> __m256i {
        // SAFETY: `w` is `4` words.
        unsafe { _mm256_loadu_si256(w.as_ptr().cast()) }
    }

    // SAFETY: the body reads and writes `lanes` words where it passes a pointer.
    unsafe { additive_fft_group_body!(G, src, dst, dst_off, half, luts, 4, _mm256_setzero_si256(), load, store, xor, mul4, set) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
unsafe fn additive_fft_group_avx512<const G: usize>(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
) {
    use core::arch::x86_64::*;

    /// Eight `GF(2^64)` products, as in `additive_fft_chunk_avx512`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
    fn mul8(a: __m512i, b: __m512i) -> __m512i {
        let p_even = _mm512_clmulepi64_epi128::<0x00>(a, b);
        let p_odd = _mm512_clmulepi64_epi128::<0x11>(a, b);
        let l = _mm512_unpacklo_epi64(p_even, p_odd);
        let h = _mm512_unpackhi_epi64(p_even, p_odd);
        let t = _mm512_ternarylogic_epi64::<0x96>(h, _mm512_srli_epi64::<63>(h), _mm512_srli_epi64::<61>(h));
        let g = _mm512_xor_si512(t, _mm512_srli_epi64::<60>(h));
        let lg = _mm512_xor_si512(l, g);
        let lg13 = _mm512_ternarylogic_epi64::<0x96>(lg, _mm512_slli_epi64::<1>(g), _mm512_slli_epi64::<3>(g));
        _mm512_xor_si512(lg13, _mm512_slli_epi64::<4>(g))
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn load(p: *const u64) -> __m512i {
        // SAFETY: the caller passes `8` readable words.
        unsafe { _mm512_loadu_si512(p.cast()) }
    }
    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn store(p: *mut u64, v: __m512i) {
        // SAFETY: the caller passes `8` writable words.
        unsafe { _mm512_storeu_si512(p.cast(), v) }
    }
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn xor(a: __m512i, b: __m512i) -> __m512i {
        _mm512_xor_si512(a, b)
    }
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn set(w: &[u64; 8]) -> __m512i {
        // SAFETY: `w` is `8` words.
        unsafe { _mm512_loadu_si512(w.as_ptr().cast()) }
    }

    // SAFETY: the body reads and writes `lanes` words where it passes a pointer.
    unsafe { additive_fft_group_body!(G, src, dst, dst_off, half, luts, 8, _mm512_setzero_si512(), load, store, xor, mul8, set) }
}

/// Fused carryless `GF(2^64)` row-XOR-FMA: `dst[i] ^= scalar * src[i]` for every `i < dst.len()`.
///
/// Uses a single runtime-cached SIMD dispatch (`AVX-512+VPCLMULQDQ` 8-wide, `AVX2+VPCLMULQDQ`
/// 4-wide, `PCLMULQDQ` 2-wide, or `aarch64 NEON+PMULL` 4-wide) with zero heap allocations.
pub fn gf64_mul_add_slice(
    dst: &mut [crate::gf64::GF2_64],
    src: &[crate::gf64::GF2_64],
    scalar: crate::gf64::GF2_64,
) {
    assert_eq!(dst.len(), src.len(), "gf64_mul_add_slice requires equal slice lengths");
    let n = dst.len();
    if n == 0 || scalar == crate::gf64::GF2_64::ZERO {
        return;
    }
    if scalar == crate::gf64::GF2_64::ONE {
        for (d, s) in dst[..n].iter_mut().zip(&src[..n]) {
            d.0 ^= s.0;
        }
        return;
    }
    dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, n as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, n as u64);
    #[cfg(target_arch = "x86_64")]
    match simd_level() {
        SimdLevel::Avx512Vpclmul => {
            // SAFETY: `avx512f` + `avx512vl` + `vpclmulqdq` verified by `simd_level`.
            unsafe { gf64_mul_add_avx512(&mut dst[..n], &src[..n], scalar.0) };
            return;
        }
        SimdLevel::VpclmulAvx2 => {
            // SAFETY: `avx2` + `vpclmulqdq` verified by `simd_level`.
            unsafe { gf64_mul_add_avx2(&mut dst[..n], &src[..n], scalar.0) };
            return;
        }
        SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => {
            // SAFETY: `pclmulqdq` verified by `simd_level`.
            unsafe { gf64_mul_add_pclmul(&mut dst[..n], &src[..n], scalar.0) };
            return;
        }
        SimdLevel::Portable => {}
    }
    #[cfg(target_arch = "aarch64")]
    if simd_level() == SimdLevel::ArmPmull {
        // SAFETY: `aes` + `pmull` verified by `simd_level` (NEON is mandatory on aarch64).
        unsafe { gf64_mul_add_arm(&mut dst[..n], &src[..n], scalar.0) };
        return;
    }
    gf64_mul_add_portable(&mut dst[..n], &src[..n], scalar.0);
}

/// In-place carryless `GF(2^64)` row scaling: `dst[i] *= scalar` for every `i < dst.len()`.
pub fn gf64_scale_slice(dst: &mut [crate::gf64::GF2_64], scalar: crate::gf64::GF2_64) {
    if dst.is_empty() || scalar == crate::gf64::GF2_64::ONE {
        return;
    }
    if scalar == crate::gf64::GF2_64::ZERO {
        dst.fill(crate::gf64::GF2_64::ZERO);
        return;
    }
    let n = dst.len();
    dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, n as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, n as u64);
    #[cfg(target_arch = "x86_64")]
    match simd_level() {
        SimdLevel::Avx512Vpclmul => {
            // SAFETY: `avx512f` + `avx512vl` + `vpclmulqdq` verified by `simd_level`.
            unsafe { gf64_scale_avx512(dst, scalar.0) };
            return;
        }
        SimdLevel::VpclmulAvx2 => {
            // SAFETY: `avx2` + `vpclmulqdq` verified by `simd_level`.
            unsafe { gf64_scale_avx2(dst, scalar.0) };
            return;
        }
        SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => {
            // SAFETY: `pclmulqdq` verified by `simd_level`.
            unsafe { gf64_scale_pclmul(dst, scalar.0) };
            return;
        }
        SimdLevel::Portable => {}
    }
    #[cfg(target_arch = "aarch64")]
    if simd_level() == SimdLevel::ArmPmull {
        // SAFETY: `aes` + `pmull` verified by `simd_level`.
        unsafe { gf64_scale_arm(dst, scalar.0) };
        return;
    }
    gf64_scale_portable(dst, scalar.0);
}

fn gf64_mul_add_portable(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], scalar: u64) {
    for (d, s) in dst.iter_mut().zip(src) {
        d.0 ^= crate::gf64::reduce128(clmul_imul(scalar, s.0));
    }
}

fn gf64_scale_portable(dst: &mut [crate::gf64::GF2_64], scalar: u64) {
    for d in dst.iter_mut() {
        d.0 = crate::gf64::reduce128(clmul_imul(scalar, d.0));
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon,aes")]
unsafe fn gf64_mul_add_arm(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], scalar: u64) {
    use core::arch::aarch64::*;
    let n = dst.len();
    let src_ptr = src.as_ptr().cast::<u64>();
    let dst_ptr = dst.as_mut_ptr().cast::<u64>();
    let mut i = 0usize;
    while i + 4 <= n {
        // SAFETY: `i + 4 <= n` for both slices; `GF2_64` has identical layout to `u64`.
        unsafe {
            let p0 = vmull_p64(scalar, *src_ptr.add(i));
            let p1 = vmull_p64(scalar, *src_ptr.add(i + 1));
            let p2 = vmull_p64(scalar, *src_ptr.add(i + 2));
            let p3 = vmull_p64(scalar, *src_ptr.add(i + 3));
            let v0: uint64x2_t = core::mem::transmute(p0);
            let v1: uint64x2_t = core::mem::transmute(p1);
            let v2: uint64x2_t = core::mem::transmute(p2);
            let v3: uint64x2_t = core::mem::transmute(p3);
            let l01 = vuzp1q_u64(v0, v1);
            let h01 = vuzp2q_u64(v0, v1);
            let g01 = veorq_u64(
                veorq_u64(h01, vshrq_n_u64::<63>(h01)),
                veorq_u64(vshrq_n_u64::<61>(h01), vshrq_n_u64::<60>(h01)),
            );
            let r01 = veorq_u64(
                veorq_u64(veorq_u64(l01, g01), veorq_u64(vshlq_n_u64::<1>(g01), vshlq_n_u64::<3>(g01))),
                vshlq_n_u64::<4>(g01),
            );
            let l23 = vuzp1q_u64(v2, v3);
            let h23 = vuzp2q_u64(v2, v3);
            let g23 = veorq_u64(
                veorq_u64(h23, vshrq_n_u64::<63>(h23)),
                veorq_u64(vshrq_n_u64::<61>(h23), vshrq_n_u64::<60>(h23)),
            );
            let r23 = veorq_u64(
                veorq_u64(veorq_u64(l23, g23), veorq_u64(vshlq_n_u64::<1>(g23), vshlq_n_u64::<3>(g23))),
                vshlq_n_u64::<4>(g23),
            );
            let d01 = vld1q_u64(dst_ptr.add(i));
            let d23 = vld1q_u64(dst_ptr.add(i + 2));
            vst1q_u64(dst_ptr.add(i), veorq_u64(d01, r01));
            vst1q_u64(dst_ptr.add(i + 2), veorq_u64(d23, r23));
        }
        i += 4;
    }
    while i < n {
        let prod = vmull_p64(scalar, src[i].0);
        dst[i].0 ^= crate::gf64::reduce128(prod);
        i += 1;
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon,aes")]
unsafe fn gf64_scale_arm(dst: &mut [crate::gf64::GF2_64], scalar: u64) {
    use core::arch::aarch64::*;
    let n = dst.len();
    let dst_ptr = dst.as_mut_ptr().cast::<u64>();
    let mut i = 0usize;
    while i + 4 <= n {
        // SAFETY: `i + 4 <= n`; `GF2_64` has identical layout to `u64`.
        unsafe {
            let p0 = vmull_p64(scalar, *dst_ptr.add(i));
            let p1 = vmull_p64(scalar, *dst_ptr.add(i + 1));
            let p2 = vmull_p64(scalar, *dst_ptr.add(i + 2));
            let p3 = vmull_p64(scalar, *dst_ptr.add(i + 3));
            let v0: uint64x2_t = core::mem::transmute(p0);
            let v1: uint64x2_t = core::mem::transmute(p1);
            let v2: uint64x2_t = core::mem::transmute(p2);
            let v3: uint64x2_t = core::mem::transmute(p3);
            let l01 = vuzp1q_u64(v0, v1);
            let h01 = vuzp2q_u64(v0, v1);
            let g01 = veorq_u64(
                veorq_u64(h01, vshrq_n_u64::<63>(h01)),
                veorq_u64(vshrq_n_u64::<61>(h01), vshrq_n_u64::<60>(h01)),
            );
            let r01 = veorq_u64(
                veorq_u64(veorq_u64(l01, g01), veorq_u64(vshlq_n_u64::<1>(g01), vshlq_n_u64::<3>(g01))),
                vshlq_n_u64::<4>(g01),
            );
            let l23 = vuzp1q_u64(v2, v3);
            let h23 = vuzp2q_u64(v2, v3);
            let g23 = veorq_u64(
                veorq_u64(h23, vshrq_n_u64::<63>(h23)),
                veorq_u64(vshrq_n_u64::<61>(h23), vshrq_n_u64::<60>(h23)),
            );
            let r23 = veorq_u64(
                veorq_u64(veorq_u64(l23, g23), veorq_u64(vshlq_n_u64::<1>(g23), vshlq_n_u64::<3>(g23))),
                vshlq_n_u64::<4>(g23),
            );
            vst1q_u64(dst_ptr.add(i), r01);
            vst1q_u64(dst_ptr.add(i + 2), r23);
        }
        i += 4;
    }
    while i < n {
        let prod = vmull_p64(scalar, dst[i].0);
        dst[i].0 = crate::gf64::reduce128(prod);
        i += 1;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
unsafe fn gf64_mul_add_pclmul(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], scalar: u64) {
    use core::arch::x86_64::*;
    let s = _mm_set_epi64x(0, scalar as i64);
    let poly = _mm_set_epi64x(0, crate::gf64::MOD_POLY_LOW as i64);
    for (d, x) in dst.iter_mut().zip(src) {
        let prod = _mm_clmulepi64_si128::<0x00>(s, _mm_set_epi64x(0, x.0 as i64));
        let t1 = _mm_clmulepi64_si128::<0x01>(prod, poly);
        let t2 = _mm_clmulepi64_si128::<0x01>(t1, poly);
        let red = _mm_cvtsi128_si64(_mm_xor_si128(_mm_xor_si128(prod, t1), t2)) as u64;
        d.0 ^= red;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
unsafe fn gf64_scale_pclmul(dst: &mut [crate::gf64::GF2_64], scalar: u64) {
    use core::arch::x86_64::*;
    let s = _mm_set_epi64x(0, scalar as i64);
    let poly = _mm_set_epi64x(0, crate::gf64::MOD_POLY_LOW as i64);
    for d in dst.iter_mut() {
        let prod = _mm_clmulepi64_si128::<0x00>(s, _mm_set_epi64x(0, d.0 as i64));
        let t1 = _mm_clmulepi64_si128::<0x01>(prod, poly);
        let t2 = _mm_clmulepi64_si128::<0x01>(t1, poly);
        d.0 = _mm_cvtsi128_si64(_mm_xor_si128(_mm_xor_si128(prod, t1), t2)) as u64;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn gf64_mul_add_avx2(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], scalar: u64) {
    use core::arch::x86_64::*;
    let s4 = _mm256_set1_epi64x(scalar as i64);
    let n = dst.len();
    let src_ptr = src.as_ptr().cast::<u64>();
    let dst_ptr = dst.as_mut_ptr().cast::<u64>();
    let mut i = 0usize;
    while i + 4 <= n {
        // SAFETY: `i + 4 <= n`.
        unsafe {
            let x = _mm256_loadu_si256(src_ptr.add(i).cast());
            let p_even = _mm256_clmulepi64_epi128::<0x00>(s4, x);
            let p_odd = _mm256_clmulepi64_epi128::<0x11>(s4, x);
            let l = _mm256_unpacklo_epi64(p_even, p_odd);
            let h = _mm256_unpackhi_epi64(p_even, p_odd);
            let g = _mm256_xor_si256(
                _mm256_xor_si256(h, _mm256_srli_epi64::<63>(h)),
                _mm256_xor_si256(_mm256_srli_epi64::<61>(h), _mm256_srli_epi64::<60>(h)),
            );
            let lg = _mm256_xor_si256(l, g);
            let g13 = _mm256_xor_si256(_mm256_slli_epi64::<1>(g), _mm256_slli_epi64::<3>(g));
            let red = _mm256_xor_si256(_mm256_xor_si256(lg, g13), _mm256_slli_epi64::<4>(g));
            let cur = _mm256_loadu_si256(dst_ptr.add(i).cast());
            _mm256_storeu_si256(dst_ptr.add(i).cast(), _mm256_xor_si256(cur, red));
        }
        i += 4;
    }
    if i < n {
        unsafe { gf64_mul_add_pclmul(&mut dst[i..], &src[i..], scalar) };
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn gf64_scale_avx2(dst: &mut [crate::gf64::GF2_64], scalar: u64) {
    use core::arch::x86_64::*;
    let s4 = _mm256_set1_epi64x(scalar as i64);
    let n = dst.len();
    let dst_ptr = dst.as_mut_ptr().cast::<u64>();
    let mut i = 0usize;
    while i + 4 <= n {
        // SAFETY: `i + 4 <= n`.
        unsafe {
            let x = _mm256_loadu_si256(dst_ptr.add(i).cast());
            let p_even = _mm256_clmulepi64_epi128::<0x00>(s4, x);
            let p_odd = _mm256_clmulepi64_epi128::<0x11>(s4, x);
            let l = _mm256_unpacklo_epi64(p_even, p_odd);
            let h = _mm256_unpackhi_epi64(p_even, p_odd);
            let g = _mm256_xor_si256(
                _mm256_xor_si256(h, _mm256_srli_epi64::<63>(h)),
                _mm256_xor_si256(_mm256_srli_epi64::<61>(h), _mm256_srli_epi64::<60>(h)),
            );
            let lg = _mm256_xor_si256(l, g);
            let g13 = _mm256_xor_si256(_mm256_slli_epi64::<1>(g), _mm256_slli_epi64::<3>(g));
            let red = _mm256_xor_si256(_mm256_xor_si256(lg, g13), _mm256_slli_epi64::<4>(g));
            _mm256_storeu_si256(dst_ptr.add(i).cast(), red);
        }
        i += 4;
    }
    if i < n {
        unsafe { gf64_scale_pclmul(&mut dst[i..], scalar) };
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
unsafe fn gf64_mul_add_avx512(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], scalar: u64) {
    use core::arch::x86_64::*;
    let s8 = _mm512_set1_epi64(scalar as i64);
    let n = dst.len();
    let src_ptr = src.as_ptr().cast::<u64>();
    let dst_ptr = dst.as_mut_ptr().cast::<u64>();
    let mut i = 0usize;
    while i + 8 <= n {
        // SAFETY: `i + 8 <= n`.
        unsafe {
            let x = _mm512_loadu_si512(src_ptr.add(i).cast());
            let p_even = _mm512_clmulepi64_epi128::<0x00>(s8, x);
            let p_odd = _mm512_clmulepi64_epi128::<0x11>(s8, x);
            let l = _mm512_unpacklo_epi64(p_even, p_odd);
            let h = _mm512_unpackhi_epi64(p_even, p_odd);
            let t = _mm512_ternarylogic_epi64::<0x96>(h, _mm512_srli_epi64::<63>(h), _mm512_srli_epi64::<61>(h));
            let g = _mm512_xor_si512(t, _mm512_srli_epi64::<60>(h));
            let cur = _mm512_loadu_si512(dst_ptr.add(i).cast());
            let lg = _mm512_ternarylogic_epi64::<0x96>(l, cur, g);
            let lg13 = _mm512_ternarylogic_epi64::<0x96>(lg, _mm512_slli_epi64::<1>(g), _mm512_slli_epi64::<3>(g));
            _mm512_storeu_si512(dst_ptr.add(i).cast(), _mm512_xor_si512(lg13, _mm512_slli_epi64::<4>(g)));
        }
        i += 8;
    }
    if i < n {
        unsafe { gf64_mul_add_pclmul(&mut dst[i..], &src[i..], scalar) };
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,vpclmulqdq")]
unsafe fn gf64_scale_avx512(dst: &mut [crate::gf64::GF2_64], scalar: u64) {
    use core::arch::x86_64::*;
    let s8 = _mm512_set1_epi64(scalar as i64);
    let n = dst.len();
    let dst_ptr = dst.as_mut_ptr().cast::<u64>();
    let mut i = 0usize;
    while i + 8 <= n {
        // SAFETY: `i + 8 <= n`.
        unsafe {
            let x = _mm512_loadu_si512(dst_ptr.add(i).cast());
            let p_even = _mm512_clmulepi64_epi128::<0x00>(s8, x);
            let p_odd = _mm512_clmulepi64_epi128::<0x11>(s8, x);
            let l = _mm512_unpacklo_epi64(p_even, p_odd);
            let h = _mm512_unpackhi_epi64(p_even, p_odd);
            let t = _mm512_ternarylogic_epi64::<0x96>(h, _mm512_srli_epi64::<63>(h), _mm512_srli_epi64::<61>(h));
            let g = _mm512_xor_si512(t, _mm512_srli_epi64::<60>(h));
            let lg = _mm512_xor_si512(l, g);
            let lg13 = _mm512_ternarylogic_epi64::<0x96>(lg, _mm512_slli_epi64::<1>(g), _mm512_slli_epi64::<3>(g));
            _mm512_storeu_si512(dst_ptr.add(i).cast(), _mm512_xor_si512(lg13, _mm512_slli_epi64::<4>(g)));
        }
        i += 8;
    }
    if i < n {
        unsafe { gf64_scale_pclmul(&mut dst[i..], scalar) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gf64::GF2_64;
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

    #[test]
    fn additive_fft_chunk_backends_match_portable() {
        let mut rng = SplitMix64::new(0xFA11_BEEF);
        let mut lut = [[GF2_64::ZERO; 256]; 4];
        for row in &mut lut {
            for slot in row.iter_mut() {
                *slot = GF2_64(rng.next_u64());
            }
        }
        for half_bits in 0..=6usize {
            let half = 1usize << half_bits;
            let half_mask = half - 1;
            let block = half << 1;
            let total_pairs = 64usize.max(half * 2);
            let src: Vec<GF2_64> = (0..total_pairs * 2).map(|_| GF2_64(rng.next_u64())).collect();
            for (p_start, pairs) in [(0, total_pairs), (3, total_pairs - 5), (7, 19)] {
                let mut want = vec![GF2_64::ZERO; pairs * 2];
                additive_fft_chunk_portable(&src, &mut want, p_start, half_bits, half, half_mask, block, &lut);
                let mut dispatched = vec![GF2_64::ZERO; pairs * 2];
                additive_fft_chunk(&src, &mut dispatched, p_start, half_bits, half, half_mask, block, &lut);
                assert_eq!(dispatched, want, "dispatch half={half} p_start={p_start} pairs={pairs}");
                #[cfg(target_arch = "x86_64")]
                {
                    if std::arch::is_x86_feature_detected!("pclmulqdq") {
                        let mut got = vec![GF2_64::ZERO; pairs * 2];
                        unsafe {
                            additive_fft_chunk_pclmul(&src, &mut got, p_start, half_bits, half, half_mask, block, &lut);
                        }
                        assert_eq!(got, want, "pclmul half={half} p_start={p_start} pairs={pairs}");
                    }
                    if std::arch::is_x86_feature_detected!("vpclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                        let mut got = vec![GF2_64::ZERO; pairs * 2];
                        unsafe {
                            additive_fft_chunk_vpclmul(&src, &mut got, p_start, half_bits, half, half_mask, block, &lut);
                        }
                        assert_eq!(got, want, "vpclmul half={half} p_start={p_start} pairs={pairs}");
                    }
                    if std::arch::is_x86_feature_detected!("avx512f")
                        && std::arch::is_x86_feature_detected!("avx512vl")
                        && std::arch::is_x86_feature_detected!("vpclmulqdq")
                    {
                        let mut got = vec![GF2_64::ZERO; pairs * 2];
                        unsafe {
                            additive_fft_chunk_avx512(&src, &mut got, p_start, half_bits, half, half_mask, block, &lut);
                        }
                        assert_eq!(got, want, "avx512 half={half} p_start={p_start} pairs={pairs}");
                    }
                }
            }
        }
    }

    #[test]
    fn gf64_mul_add_and_scale_match_portable() {
        let mut rng = SplitMix64::new(0x6F64_F4A1);
        for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 440] {
            let src: Vec<GF2_64> = (0..len).map(|_| GF2_64(rng.next_u64())).collect();
            let init: Vec<GF2_64> = (0..len).map(|_| GF2_64(rng.next_u64())).collect();
            for scalar in [GF2_64::ZERO, GF2_64::ONE, GF2_64(rng.next_u64()), GF2_64(u64::MAX)] {
                let mut want = init.clone();
                gf64_mul_add_portable(&mut want, &src, scalar.0);
                let mut got = init.clone();
                gf64_mul_add_slice(&mut got, &src, scalar);
                assert_eq!(got, want, "mul_add len={len} scalar={scalar:?}");

                let mut want_s = init.clone();
                gf64_scale_portable(&mut want_s, scalar.0);
                let mut got_s = init.clone();
                gf64_scale_slice(&mut got_s, scalar);
                assert_eq!(got_s, want_s, "scale len={len} scalar={scalar:?}");
            }
        }
    }

    #[test]
    #[should_panic(expected = "gf64_mul_add_slice requires equal slice lengths")]
    fn gf64_mul_add_slice_rejects_mismatched_lengths() {
        let mut dst = [GF2_64(1), GF2_64(2)];
        let src = [GF2_64(3)];
        gf64_mul_add_slice(&mut dst, &src, GF2_64(5));
    }

    #[test]
    fn additive_fft_group_matches_sequential_layers() {
        let mut rng = SplitMix64::new(0xA1F7_6200);
        let mut luts = [[[GF2_64::ZERO; 256]; 4]; 3];
        for lut in &mut luts {
            for row in lut.iter_mut() {
                for slot in row.iter_mut() {
                    *slot = GF2_64(rng.next_u64());
                }
            }
        }
        let lanes = additive_fft_group_lanes();
        for g in 1..=3usize {
            let lut_refs: Vec<&[[GF2_64; 256]; 4]> = luts[..g].iter().collect();
            for half_bits in 3..=6usize {
                let half = 1usize << half_bits;
                if half < lanes {
                    continue;
                }
                let n = (half << g) * 2;
                let src: Vec<GF2_64> = (0..n).map(|_| GF2_64(rng.next_u64())).collect();
                let mut seq = src.clone();
                for (layer, lut) in lut_refs.iter().enumerate() {
                    let h_bits = half_bits + layer;
                    let h = 1usize << h_bits;
                    let mut next = vec![GF2_64::ZERO; n];
                    additive_fft_chunk_portable(&seq, &mut next, 0, h_bits, h, h - 1, h << 1, lut);
                    seq = next;
                }
                let run = lanes << g;
                for &(off_runs, len_runs) in &[(0usize, n / run), (1, (n / run).saturating_sub(2))] {
                    if len_runs == 0 || (off_runs + len_runs) * run > n {
                        continue;
                    }
                    let dst_off = off_runs * run;
                    let mut got = vec![GF2_64::ZERO; len_runs * run];
                    additive_fft_group(&src, &mut got, dst_off, half, &lut_refs);
                    assert_eq!(&got[..], &seq[dst_off..dst_off + got.len()], "g={g} half={half} off={dst_off}");
                }
            }
        }
    }
}
