//! Carryless `64 x 64 -> 128`-bit multiplication over `GF(2)[X]` and runtime-cached SIMD
//! dispatch (`avx512+vpclmulqdq`, `vpclmulqdq+avx2`, `pclmulqdq+avx2`, `pclmulqdq`, `aarch64 pmull`,
//! `wasm32 simd128` `i8x16_swizzle` 4-bit nibble LUT).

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
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    WasmSimd128,
    Portable,
}

impl SimdLevel {
    /// The tiers this CPU runs, widest first; the last is `Portable`.
    fn supported() -> Vec<SimdLevel> {
        #[allow(unused_mut)]
        let mut tiers = Vec::new();
        #[cfg(target_arch = "x86_64")]
        {
            let has_pclmul = std::arch::is_x86_feature_detected!("pclmulqdq");
            let has_vpclmul = has_pclmul && std::arch::is_x86_feature_detected!("vpclmulqdq");
            let has_avx2 = std::arch::is_x86_feature_detected!("avx2");
            if has_vpclmul && has_avx2 && std::arch::is_x86_feature_detected!("avx512f") && std::arch::is_x86_feature_detected!("avx512vl") && std::arch::is_x86_feature_detected!("avx512bw") {
                tiers.push(SimdLevel::Avx512Vpclmul);
            }
            if has_vpclmul && has_avx2 {
                tiers.push(SimdLevel::VpclmulAvx2);
            }
            if has_pclmul && has_avx2 {
                tiers.push(SimdLevel::PclmulAvx2);
            }
            if has_pclmul {
                tiers.push(SimdLevel::Pclmul);
            }
        }
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        if std::arch::is_aarch64_feature_detected!("aes") && std::arch::is_aarch64_feature_detected!("pmull") {
            tiers.push(SimdLevel::ArmPmull);
        }
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        tiers.push(SimdLevel::WasmSimd128);
        tiers.push(SimdLevel::Portable);
        tiers
    }

    fn name(self) -> &'static str {
        match self {
            #[cfg(target_arch = "x86_64")]
            SimdLevel::Avx512Vpclmul => "avx512",
            #[cfg(target_arch = "x86_64")]
            SimdLevel::VpclmulAvx2 => "vpclmul",
            #[cfg(target_arch = "x86_64")]
            SimdLevel::PclmulAvx2 => "pclmul-avx2",
            #[cfg(target_arch = "x86_64")]
            SimdLevel::Pclmul => "pclmul",
            #[cfg(target_arch = "aarch64")]
            SimdLevel::ArmPmull => "pmull",
            #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
            SimdLevel::WasmSimd128 => "wasm-simd128",
            SimdLevel::Portable => "portable",
        }
    }
}

/// The tier of this process: the widest the CPU runs, or the one `DSIG_CLMUL` names
/// ([`clmul_tiers`]). Every tier computes the same field, so the variable changes speed only: it
/// is there to time one tier against another on one machine and to run a whole proof on the
/// portable tier. A name this CPU does not run is refused.
#[inline(always)]
pub(crate) fn simd_level() -> SimdLevel {
    static LEVEL: OnceLock<SimdLevel> = OnceLock::new();
    *LEVEL.get_or_init(|| {
        let tiers = SimdLevel::supported();
        match std::env::var("DSIG_CLMUL") {
            Ok(want) => match tiers.iter().find(|t| t.name() == want) {
                Some(tier) => *tier,
                None => panic!("DSIG_CLMUL={want}: this CPU runs {:?}", clmul_tiers()),
            },
            Err(_) => tiers[0],
        }
    })
}

/// The carryless-multiply tiers this CPU runs, widest first, by the names `DSIG_CLMUL` takes.
pub fn clmul_tiers() -> Vec<&'static str> {
    SimdLevel::supported().into_iter().map(SimdLevel::name).collect()
}

/// The tier this process uses.
pub fn clmul_tier() -> &'static str {
    simd_level().name()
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

/// Constant-time `wasm32` `+simd128` 4-bit nibble lookup table for carryless multiplication over
/// `GF(2)[X]` using register-only `i8x16_swizzle` (zero secret-dependent memory loads).
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
pub(crate) mod wasm_clmul {
    use core::arch::wasm32::*;
    use crate::gf64::GF2_64;

    const NIB_MASK: u64 = 0x0F0F_0F0F_0F0F_0F0F;
    const T8_C0: v128 = u8x16(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1);
    const T8_C1: v128 = u8x16(0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3);
    const T8_C2: v128 = u8x16(0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7);
    const SQ_NIB_LUT: v128 = u8x16(
        0x00, 0x01, 0x04, 0x05, 0x10, 0x11, 0x14, 0x15,
        0x40, 0x41, 0x44, 0x45, 0x50, 0x51, 0x54, 0x55,
    );

    /// Split a `u64` into `[even_nibbles, odd_nibbles]` (8 low nibbles in lane 0, 8 high nibbles in lane 1).
    #[inline(always)]
    pub(crate) fn nibbles_v128(b: u64) -> v128 {
        u64x2(b & NIB_MASK, (b >> 4) & NIB_MASK)
    }

    /// Combine split `([even_lo, odd_lo], [even_hi, odd_hi])` into `[lo, hi]` `v128` in registers.
    #[inline(always)]
    pub(crate) fn combine_split_v128(acc_lo: v128, acc_hi: v128) -> v128 {
        let even = i64x2_shuffle::<0, 2>(acc_lo, acc_hi);
        let odd = i64x2_shuffle::<1, 3>(acc_lo, acc_hi);
        let odd_shl4 = i64x2_shl(odd, 4);
        let carry = i64x2_shuffle::<2, 0>(u64x2_shr(odd, 60), u64x2_splat(0));
        v128_xor(v128_xor(even, odd_shl4), carry)
    }

    /// Combine split `([even_lo, odd_lo], [even_hi, odd_hi])` into a `u128`.
    #[inline(always)]
    pub(crate) fn combine_split_u128(acc_lo: v128, acc_hi: v128) -> u128 {
        let v = combine_split_v128(acc_lo, acc_hi);
        (u64x2_extract_lane::<0>(v) as u128) | ((u64x2_extract_lane::<1>(v) as u128) << 64)
    }

    /// Reduce two 128-bit polynomials `[lo_a, hi_a]` and `[lo_b, hi_b]` modulo `X^64 + X^4 + X^3 + X + 1`.
    #[inline(always)]
    pub(crate) fn reduce_pair_v128(a: v128, b: v128) -> v128 {
        let l = i64x2_shuffle::<0, 2>(a, b);
        let h = i64x2_shuffle::<1, 3>(a, b);
        let g = v128_xor(
            v128_xor(h, u64x2_shr(h, 63)),
            v128_xor(u64x2_shr(h, 61), u64x2_shr(h, 60)),
        );
        let lg = v128_xor(l, g);
        let g13 = v128_xor(i64x2_shl(g, 1), i64x2_shl(g, 3));
        v128_xor(v128_xor(lg, g13), i64x2_shl(g, 4))
    }

    /// Bit-interleaved `64 -> 128` carryless squaring `a * a` in 3 `v128` instructions.
    #[inline(always)]
    pub(crate) fn clmul_square_v128(a: u64) -> v128 {
        let lo_n = i8x16_swizzle(SQ_NIB_LUT, u64x2(a & NIB_MASK, 0));
        let hi_n = i8x16_swizzle(SQ_NIB_LUT, u64x2((a >> 4) & NIB_MASK, 0));
        i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(lo_n, hi_n)
    }

    /// Byte-transposed 4-bit nibble lookup table `lut[k][u] = byte_k((a as u128) * u)` (`k = 0..9`,
    /// `u = 0..16`). Built purely in `v128` registers (zero memory loads) and reusable across
    /// arbitrarily many right-hand operands at 9 `i8x16_swizzle` instructions per `64 x 64 -> 128` product.
    #[derive(Clone, Copy)]
    pub(crate) struct PreparedGf64Wasm {
        lut: [v128; 9],
    }

    impl PreparedGf64Wasm {
        const ZERO: Self = Self { lut: [u64x2(0, 0); 9] };

        // Keep the planes separate until the entire dot product has been accumulated.
        // Fixed indices also keep this unrolled in the wallet's opt-level=z build.
        #[inline(always)]
        fn accumulate(&self, r: &mut [v128; 9], b: v128) {
            r[0] = v128_xor(r[0], i8x16_swizzle(self.lut[0], b));
            r[1] = v128_xor(r[1], i8x16_swizzle(self.lut[1], b));
            r[2] = v128_xor(r[2], i8x16_swizzle(self.lut[2], b));
            r[3] = v128_xor(r[3], i8x16_swizzle(self.lut[3], b));
            r[4] = v128_xor(r[4], i8x16_swizzle(self.lut[4], b));
            r[5] = v128_xor(r[5], i8x16_swizzle(self.lut[5], b));
            r[6] = v128_xor(r[6], i8x16_swizzle(self.lut[6], b));
            r[7] = v128_xor(r[7], i8x16_swizzle(self.lut[7], b));
            r[8] = v128_xor(r[8], i8x16_swizzle(self.lut[8], b));
        }

        #[inline]
        pub(crate) fn new(a: u64) -> Self {
            // 16-entry nibble multiples in low 64 bits (bytes 0..8); byte 8 depends only on `a >> 61`.
            let t0 = u64x2_splat(0);
            let t1 = u64x2(a, 0);
            let t2 = u64x2(a << 1, 0);
            let t3 = v128_xor(t2, t1);
            let t4 = u64x2(a << 2, 0);
            let t5 = v128_xor(t4, t1);
            let t6 = v128_xor(t4, t2);
            let t7 = v128_xor(t6, t1);
            let t8 = u64x2(a << 3, 0);
            let t9 = v128_xor(t8, t1);
            let t10 = v128_xor(t8, t2);
            let t11 = v128_xor(t8, t3);
            let t12 = v128_xor(t8, t4);
            let t13 = v128_xor(t8, t5);
            let t14 = v128_xor(t8, t6);
            let t15 = v128_xor(t8, t7);

            // 16x8 byte transpose in 4 stages (32 shuffles -> 8 column vectors `lut[0..8]`).
            let s1_0 = i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(t0, t1);
            let s1_1 = i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(t2, t3);
            let s1_2 = i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(t4, t5);
            let s1_3 = i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(t6, t7);
            let s1_4 = i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(t8, t9);
            let s1_5 = i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(t10, t11);
            let s1_6 = i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(t12, t13);
            let s1_7 = i8x16_shuffle::<0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23>(t14, t15);

            let s2_l0 = i16x8_shuffle::<0, 8, 1, 9, 2, 10, 3, 11>(s1_0, s1_1);
            let s2_h0 = i16x8_shuffle::<4, 12, 5, 13, 6, 14, 7, 15>(s1_0, s1_1);
            let s2_l1 = i16x8_shuffle::<0, 8, 1, 9, 2, 10, 3, 11>(s1_2, s1_3);
            let s2_h1 = i16x8_shuffle::<4, 12, 5, 13, 6, 14, 7, 15>(s1_2, s1_3);
            let s2_l2 = i16x8_shuffle::<0, 8, 1, 9, 2, 10, 3, 11>(s1_4, s1_5);
            let s2_h2 = i16x8_shuffle::<4, 12, 5, 13, 6, 14, 7, 15>(s1_4, s1_5);
            let s2_l3 = i16x8_shuffle::<0, 8, 1, 9, 2, 10, 3, 11>(s1_6, s1_7);
            let s2_h3 = i16x8_shuffle::<4, 12, 5, 13, 6, 14, 7, 15>(s1_6, s1_7);

            let s3_01_0 = i32x4_shuffle::<0, 4, 1, 5>(s2_l0, s2_l1);
            let s3_23_0 = i32x4_shuffle::<2, 6, 3, 7>(s2_l0, s2_l1);
            let s3_45_0 = i32x4_shuffle::<0, 4, 1, 5>(s2_h0, s2_h1);
            let s3_67_0 = i32x4_shuffle::<2, 6, 3, 7>(s2_h0, s2_h1);

            let s3_01_1 = i32x4_shuffle::<0, 4, 1, 5>(s2_l2, s2_l3);
            let s3_23_1 = i32x4_shuffle::<2, 6, 3, 7>(s2_l2, s2_l3);
            let s3_45_1 = i32x4_shuffle::<0, 4, 1, 5>(s2_h2, s2_h3);
            let s3_67_1 = i32x4_shuffle::<2, 6, 3, 7>(s2_h2, s2_h3);

            let lut0 = i64x2_shuffle::<0, 2>(s3_01_0, s3_01_1);
            let lut1 = i64x2_shuffle::<1, 3>(s3_01_0, s3_01_1);
            let lut2 = i64x2_shuffle::<0, 2>(s3_23_0, s3_23_1);
            let lut3 = i64x2_shuffle::<1, 3>(s3_23_0, s3_23_1);
            let lut4 = i64x2_shuffle::<0, 2>(s3_45_0, s3_45_1);
            let lut5 = i64x2_shuffle::<1, 3>(s3_45_0, s3_45_1);
            let lut6 = i64x2_shuffle::<0, 2>(s3_67_0, s3_67_1);
            let lut7 = i64x2_shuffle::<1, 3>(s3_67_0, s3_67_1);

            let m0 = i8x16_splat(0i8.wrapping_sub(((a >> 61) & 1) as i8));
            let m1 = i8x16_splat(0i8.wrapping_sub(((a >> 62) & 1) as i8));
            let m2 = i8x16_splat(0i8.wrapping_sub(((a >> 63) & 1) as i8));
            let lut8 = v128_xor(
                v128_and(T8_C0, m0),
                v128_xor(v128_and(T8_C1, m1), v128_and(T8_C2, m2)),
            );

            Self {
                lut: [lut0, lut1, lut2, lut3, lut4, lut5, lut6, lut7, lut8],
            }
        }

        /// Return the 16-entry nibble table for byte plane `k in 0..9`.
        #[inline(always)]
        pub(crate) fn lut_plane(&self, k: usize) -> v128 {
            self.lut[k]
        }

        /// Fold 9 accumulated unshifted byte-plane vectors `r[0..9]` into `[lo, hi]` `v128` once!
        #[inline(always)]
        pub(crate) fn fold_raw9_to_v128(r: [v128; 9]) -> v128 {
            let lo01 = v128_xor(r[0], i64x2_shl(r[1], 8));
            let lo23 = v128_xor(i64x2_shl(r[2], 16), i64x2_shl(r[3], 24));
            let lo45 = v128_xor(i64x2_shl(r[4], 32), i64x2_shl(r[5], 40));
            let lo67 = v128_xor(i64x2_shl(r[6], 48), i64x2_shl(r[7], 56));
            let acc_lo = v128_xor(v128_xor(lo01, lo23), v128_xor(lo45, lo67));

            let hi12 = v128_xor(u64x2_shr(r[1], 56), u64x2_shr(r[2], 48));
            let hi34 = v128_xor(u64x2_shr(r[3], 40), u64x2_shr(r[4], 32));
            let hi56 = v128_xor(u64x2_shr(r[5], 24), u64x2_shr(r[6], 16));
            let hi78 = v128_xor(u64x2_shr(r[7], 8), r[8]);
            let acc_hi = v128_xor(v128_xor(hi12, hi34), v128_xor(hi56, hi78));
            combine_split_v128(acc_lo, acc_hi)
        }

        /// Compute `a * b` in split `([even_lo, odd_lo], [even_hi, odd_hi])` form via 9 `i8x16_swizzle`s.
        #[inline(always)]
        pub(crate) fn mul_nibbles_split(&self, b_nib: v128) -> (v128, v128) {
            let r0 = i8x16_swizzle(self.lut[0], b_nib);
            let r1 = i8x16_swizzle(self.lut[1], b_nib);
            let r2 = i8x16_swizzle(self.lut[2], b_nib);
            let r3 = i8x16_swizzle(self.lut[3], b_nib);
            let r4 = i8x16_swizzle(self.lut[4], b_nib);
            let r5 = i8x16_swizzle(self.lut[5], b_nib);
            let r6 = i8x16_swizzle(self.lut[6], b_nib);
            let r7 = i8x16_swizzle(self.lut[7], b_nib);
            let r8 = i8x16_swizzle(self.lut[8], b_nib);

            let lo01 = v128_xor(r0, i64x2_shl(r1, 8));
            let lo23 = v128_xor(i64x2_shl(r2, 16), i64x2_shl(r3, 24));
            let lo45 = v128_xor(i64x2_shl(r4, 32), i64x2_shl(r5, 40));
            let lo67 = v128_xor(i64x2_shl(r6, 48), i64x2_shl(r7, 56));
            let acc_lo = v128_xor(v128_xor(lo01, lo23), v128_xor(lo45, lo67));

            let hi12 = v128_xor(u64x2_shr(r1, 56), u64x2_shr(r2, 48));
            let hi34 = v128_xor(u64x2_shr(r3, 40), u64x2_shr(r4, 32));
            let hi56 = v128_xor(u64x2_shr(r5, 24), u64x2_shr(r6, 16));
            let hi78 = v128_xor(u64x2_shr(r7, 8), r8);
            let acc_hi = v128_xor(v128_xor(hi12, hi34), v128_xor(hi56, hi78));
            (acc_lo, acc_hi)
        }

        #[inline(always)]
        pub(crate) fn mul_v128(&self, b: u64) -> v128 {
            let (lo, hi) = self.mul_nibbles_split(nibbles_v128(b));
            combine_split_v128(lo, hi)
        }

        #[inline(always)]
        pub(crate) fn mul_u64(&self, b: u64) -> u128 {
            let (lo, hi) = self.mul_nibbles_split(nibbles_v128(b));
            combine_split_u128(lo, hi)
        }
    }

    const M0_32: v128 = u32x4(0x1111_1111, 0x1111_1111, 0x1111_1111, 0x1111_1111);
    const M1_32: v128 = u32x4(0x2222_2222, 0x2222_2222, 0x2222_2222, 0x2222_2222);
    const M2_32: v128 = u32x4(0x4444_4444, 0x4444_4444, 0x4444_4444, 0x4444_4444);
    const M3_32: v128 = u32x4(0x8888_8888, 0x8888_8888, 0x8888_8888, 0x8888_8888);
    const M0_64: v128 = u64x2(0x1111_1111_1111_1111, 0x1111_1111_1111_1111);
    const M1_64: v128 = u64x2(0x2222_2222_2222_2222, 0x2222_2222_2222_2222);
    const M2_64: v128 = u64x2(0x4444_4444_4444_4444, 0x4444_4444_4444_4444);
    const M3_64: v128 = u64x2(0x8888_8888_8888_8888, 0x8888_8888_8888_8888);

    /// Two simultaneous `32 x 32 -> 64` carryless products in the low two `u32` lanes using
    /// single-instruction `u64x2_extmul_low_u32x4` (`umull` on ARM64 / `pmuludq` on x86-64).
    #[inline(always)]
    fn clmul32_x2_low(x: v128, y: v128) -> v128 {
        let (x0, x1, x2, x3) = (v128_and(x, M0_32), v128_and(x, M1_32), v128_and(x, M2_32), v128_and(x, M3_32));
        let (y0, y1, y2, y3) = (v128_and(y, M0_32), v128_and(y, M1_32), v128_and(y, M2_32), v128_and(y, M3_32));
        let z0 = v128_xor(
            v128_xor(u64x2_extmul_low_u32x4(x0, y0), u64x2_extmul_low_u32x4(x1, y3)),
            v128_xor(u64x2_extmul_low_u32x4(x2, y2), u64x2_extmul_low_u32x4(x3, y1)),
        );
        let z1 = v128_xor(
            v128_xor(u64x2_extmul_low_u32x4(x0, y1), u64x2_extmul_low_u32x4(x1, y0)),
            v128_xor(u64x2_extmul_low_u32x4(x2, y3), u64x2_extmul_low_u32x4(x3, y2)),
        );
        let z2 = v128_xor(
            v128_xor(u64x2_extmul_low_u32x4(x0, y2), u64x2_extmul_low_u32x4(x1, y1)),
            v128_xor(u64x2_extmul_low_u32x4(x2, y0), u64x2_extmul_low_u32x4(x3, y3)),
        );
        let z3 = v128_xor(
            v128_xor(u64x2_extmul_low_u32x4(x0, y3), u64x2_extmul_low_u32x4(x1, y2)),
            v128_xor(u64x2_extmul_low_u32x4(x2, y1), u64x2_extmul_low_u32x4(x3, y0)),
        );
        v128_or(
            v128_or(v128_and(z0, M0_64), v128_and(z1, M1_64)),
            v128_or(v128_and(z2, M2_64), v128_and(z3, M3_64)),
        )
    }

    /// Two simultaneous `32 x 32 -> 64` carryless products in the high two `u32` lanes using
    /// `u64x2_extmul_high_u32x4`.
    #[inline(always)]
    fn clmul32_x2_high(x: v128, y: v128) -> v128 {
        let (x0, x1, x2, x3) = (v128_and(x, M0_32), v128_and(x, M1_32), v128_and(x, M2_32), v128_and(x, M3_32));
        let (y0, y1, y2, y3) = (v128_and(y, M0_32), v128_and(y, M1_32), v128_and(y, M2_32), v128_and(y, M3_32));
        let z0 = v128_xor(
            v128_xor(u64x2_extmul_high_u32x4(x0, y0), u64x2_extmul_high_u32x4(x1, y3)),
            v128_xor(u64x2_extmul_high_u32x4(x2, y2), u64x2_extmul_high_u32x4(x3, y1)),
        );
        let z1 = v128_xor(
            v128_xor(u64x2_extmul_high_u32x4(x0, y1), u64x2_extmul_high_u32x4(x1, y0)),
            v128_xor(u64x2_extmul_high_u32x4(x2, y3), u64x2_extmul_high_u32x4(x3, y2)),
        );
        let z2 = v128_xor(
            v128_xor(u64x2_extmul_high_u32x4(x0, y2), u64x2_extmul_high_u32x4(x1, y1)),
            v128_xor(u64x2_extmul_high_u32x4(x2, y0), u64x2_extmul_high_u32x4(x3, y3)),
        );
        let z3 = v128_xor(
            v128_xor(u64x2_extmul_high_u32x4(x0, y3), u64x2_extmul_high_u32x4(x1, y2)),
            v128_xor(u64x2_extmul_high_u32x4(x2, y1), u64x2_extmul_high_u32x4(x3, y0)),
        );
        v128_or(
            v128_or(v128_and(z0, M0_64), v128_and(z1, M1_64)),
            v128_or(v128_and(z2, M2_64), v128_and(z3, M3_64)),
        )
    }

    /// Two simultaneous `64 x 64 -> 128` carryless products `(a * b, c * d)` as `v128` `[lo, hi]`
    /// via 2-wide Karatsuba over `u64x2_extmul_{low,high}_u32x4` (24 SIMD `umull`/`pmuludq` ops
    /// per `clmul64`, zero shuffles, zero register spills).
    #[inline(always)]
    pub(crate) fn clmul64_pair_v128(a: u64, b: u64, c: u64, d: u64) -> (v128, v128) {
        let (a0, a1) = (a as u32, (a >> 32) as u32);
        let (b0, b1) = (b as u32, (b >> 32) as u32);
        let (c0, c1) = (c as u32, (c >> 32) as u32);
        let (d0, d1) = (d as u32, (d >> 32) as u32);
        let vx = u32x4(a0, a1, a0 ^ a1, c0 ^ c1);
        let vy = u32x4(b0, b1, b0 ^ b1, d0 ^ d1);
        let lh_ab = clmul32_x2_low(vx, vy);
        let mid_ab_cd = clmul32_x2_high(vx, vy);
        let lh_cd = clmul32_x2_low(u32x4(c0, c1, 0, 0), u32x4(d0, d1, 0, 0));

        let lo_ab = u64x2_extract_lane::<0>(lh_ab);
        let hi_ab = u64x2_extract_lane::<1>(lh_ab);
        let mid_ab = u64x2_extract_lane::<0>(mid_ab_cd) ^ lo_ab ^ hi_ab;
        let res_ab = u64x2(lo_ab ^ (mid_ab << 32), hi_ab ^ (mid_ab >> 32));

        let lo_cd = u64x2_extract_lane::<0>(lh_cd);
        let hi_cd = u64x2_extract_lane::<1>(lh_cd);
        let mid_cd = u64x2_extract_lane::<1>(mid_ab_cd) ^ lo_cd ^ hi_cd;
        let res_cd = u64x2(lo_cd ^ (mid_cd << 32), hi_cd ^ (mid_cd >> 32));
        (res_ab, res_cd)
    }

    /// Single `64 x 64 -> 128` carryless product as `v128` `[lo, hi]` via `u64x2_extmul_low_u32x4`
    /// + scalar middle Karatsuba term.
    #[inline(always)]
    pub(crate) fn clmul64_v128(a: u64, b: u64) -> v128 {
        let (a0, a1) = (a as u32, (a >> 32) as u32);
        let (b0, b1) = (b as u32, (b >> 32) as u32);
        let lh = clmul32_x2_low(u32x4(a0, a1, 0, 0), u32x4(b0, b1, 0, 0));
        let lo = u64x2_extract_lane::<0>(lh);
        let hi = u64x2_extract_lane::<1>(lh);
        let mid = super::clmul32_imul((a0 ^ a1) as u64, (b0 ^ b1) as u64) ^ lo ^ hi;
        u64x2(lo ^ (mid << 32), hi ^ (mid >> 32))
    }

    /// Reduce the unreduced dot products two at a time, including an odd final column or limb.
    #[inline(always)]
    fn add_dots(dst: &mut [GF2_64], dot: impl Fn(usize) -> v128) {
        let mut j = 0;
        while j + 1 < dst.len() {
            let pair = reduce_pair_v128(dot(j), dot(j + 1));
            dst[j].0 ^= u64x2_extract_lane::<0>(pair);
            dst[j + 1].0 ^= u64x2_extract_lane::<1>(pair);
            j += 2;
        }
        if j < dst.len() {
            dst[j].0 ^= u64x2_extract_lane::<0>(reduce_pair_v128(dot(j), u64x2_splat(0)));
        }
    }

    /// Add a linear combination of rows. The caller supplies either a strided word's nibbles
    /// or a column-major panel already split into nibbles for reuse across trailing rows.
    pub(crate) fn mul_add_rows(dst: &mut [GF2_64], scalars: &[GF2_64], nibbles: impl Fn(usize, usize) -> v128) {
        const BLOCK: usize = 32;
        let mut prepared = [PreparedGf64Wasm::ZERO; BLOCK];
        let mut indices = [0; BLOCK];
        for (block, chunk) in scalars.chunks(BLOCK).enumerate() {
            let mut used = 0;
            for (k, &c) in chunk.iter().enumerate() {
                if c != GF2_64::ZERO {
                    prepared[used] = PreparedGf64Wasm::new(c.0);
                    indices[used] = block * BLOCK + k;
                    used += 1;
                }
            }
            if used == 0 {
                continue;
            }
            let products = (dst.len() * used) as u64;
            dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, products);
            dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, products);
            add_dots(dst, |j| {
                let mut acc = [u64x2_splat(0); 9];
                for t in 0..used {
                    prepared[t].accumulate(&mut acc, nibbles(indices[t], j));
                }
                PreparedGf64Wasm::fold_raw9_to_v128(acc)
            });
        }
    }

    /// Dot each public round functional with the same prepared column weights, one
    /// base-field limb at a time. Transposed round vectors contain many zero limbs.
    pub(crate) fn dot_rounds<E: crate::ext::ChallengeField>(
        rounds: &[Vec<E>],
        offset: usize,
        weights: &[PreparedGf64Wasm],
        dst: &mut [GF2_64],
    ) {
        assert_eq!(dst.len(), rounds.len() * E::WORDS);
        let products = rounds.len() * weights.len() * E::WORDS;
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, products as u64);
        dst.fill(GF2_64::ZERO);
        for (row, words) in rounds.iter().zip(dst.chunks_exact_mut(E::WORDS)) {
            let row = &row[offset..offset + weights.len()];
            add_dots(words, |limb| {
                let mut acc = [u64x2_splat(0); 9];
                for (x, p) in row.iter().zip(weights) {
                    let w = x.words()[limb].0;
                    if w != 0 {
                        p.accumulate(&mut acc, nibbles_v128(w));
                    }
                }
                PreparedGf64Wasm::fold_raw9_to_v128(acc)
            });
        }
    }
}

/// Constant-time `wasm32` `+simd128` carryless `64 x 64 -> 128` multiply (verified bit-identical
/// to [`clmul_imul`] / [`clmul_portable`]).
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline]
pub fn clmul64_wasm_simd128(a: u64, b: u64) -> u128 {
    use core::arch::wasm32::*;
    let v = wasm_clmul::clmul64_v128(a, b);
    (u64x2_extract_lane::<0>(v) as u128) | ((u64x2_extract_lane::<1>(v) as u128) << 64)
}

/// Constant-time `wasm32` `+simd128` carryless `64 x 64 -> 128` multiply via `i8x16_swizzle`
/// 4-bit nibble lookup table (used in amortized `PreparedBinExt` / fixed-scalar SIMD kernels).
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline]
pub fn clmul64_nibble_swizzle_wasm_simd128(a: u64, b: u64) -> u128 {
    wasm_clmul::PreparedGf64Wasm::new(a).mul_u64(b)
}

/// The implementation [`clmul_u64`] uses.
pub fn backend() -> Backend {
    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_feature = "aes"),
        all(target_arch = "wasm32", target_feature = "simd128")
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
/// `i8x16_swizzle` nibble-LUT SIMD on `wasm32 +simd128`, and constant-time table-free
/// [`clmul_imul`] on portable targets.
#[inline(always)]
pub fn clmul_u64(a: u64, b: u64) -> u128 {
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 1);
    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_endian = "little", target_feature = "aes")
    ))]
    return clmul_hw_inline(a, b);
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    return clmul64_wasm_simd128(a, b);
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
    #[cfg(not(any(
        target_arch = "x86_64",
        target_arch = "aarch64",
        all(target_arch = "wasm32", target_feature = "simd128")
    )))]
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
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        additive_fft_chunk_wasm(src, out_chunk, p_start, half_bits, half, half_mask, block, lut);
        return;
    }
    #[allow(unreachable_code)]
    additive_fft_chunk_portable(src, out_chunk, p_start, half_bits, half, half_mask, block, lut);
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
fn additive_fft_chunk_wasm(
    src: &[crate::gf64::GF2_64],
    out_chunk: &mut [crate::gf64::GF2_64],
    p_start: usize,
    half_bits: usize,
    half: usize,
    half_mask: usize,
    block: usize,
    lut: &[[crate::gf64::GF2_64; 256]; 4],
) {
    use core::arch::wasm32::*;
    use wasm_clmul::{PreparedGf64Wasm, reduce_pair_v128};

    let pairs = out_chunk.len() / 2;
    // Small-stride rounds (`half` in `{1, 2, 4}`): hoist the 1..4 distinct twiddle tables once.
    if half <= 4 {
        let tw_hi = lut[1][0].0 ^ lut[2][0].0 ^ lut[3][0].0;
        let prep: [PreparedGf64Wasm; 4] = [
            PreparedGf64Wasm::new(lut[0][0].0 ^ tw_hi),
            PreparedGf64Wasm::new(lut[0][1.min(half - 1)].0 ^ tw_hi),
            PreparedGf64Wasm::new(lut[0][2.min(half - 1)].0 ^ tw_hi),
            PreparedGf64Wasm::new(lut[0][3.min(half - 1)].0 ^ tw_hi),
        ];
        let mut k = 0usize;
        while k + 2 <= pairs {
            let p0 = p_start + k;
            let p1 = p0 + 1;
            let (b0, j0) = (p0 >> half_bits, p0 & half_mask);
            let (b1, j1) = (p1 >> half_bits, p1 & half_mask);
            let (base0, base1) = (b0 * block, b1 * block);
            let o0 = src[base0 + half + j0].0;
            let o1 = src[base1 + half + j1].0;
            let prod0 = prep[j0].mul_v128(o0);
            let prod1 = prep[j1].mul_v128(o1);
            let red = reduce_pair_v128(prod0, prod1);
            let lo0 = src[base0 + j0].0 ^ u64x2_extract_lane::<0>(red);
            let lo1 = src[base1 + j1].0 ^ u64x2_extract_lane::<1>(red);
            out_chunk[2 * k] = crate::gf64::GF2_64(lo0);
            out_chunk[2 * k + 1] = crate::gf64::GF2_64(lo0 ^ o0);
            out_chunk[2 * k + 2] = crate::gf64::GF2_64(lo1);
            out_chunk[2 * k + 3] = crate::gf64::GF2_64(lo1 ^ o1);
            k += 2;
        }
        if k < pairs {
            let p = p_start + k;
            let (b, j) = (p >> half_bits, p & half_mask);
            let base = b * block;
            let o = src[base + half + j].0;
            let prod = crate::gf64::reduce128(prep[j].mul_u64(o));
            let lo = src[base + j].0 ^ prod;
            out_chunk[2 * k] = crate::gf64::GF2_64(lo);
            out_chunk[2 * k + 1] = crate::gf64::GF2_64(lo ^ o);
        }
        return;
    }

    let mut k = 0usize;
    while k + 2 <= pairs {
        let p0 = p_start + k;
        let p1 = p0 + 1;
        let (b0, j0) = (p0 >> half_bits, p0 & half_mask);
        let (b1, j1) = (p1 >> half_bits, p1 & half_mask);
        let (base0, base1) = (b0 * block, b1 * block);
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
        let (prod0, prod1) = wasm_clmul::clmul64_pair_v128(tw0, o0, tw1, o1);
        let red = reduce_pair_v128(prod0, prod1);
        let lo0 = src[base0 + j0].0 ^ u64x2_extract_lane::<0>(red);
        let lo1 = src[base1 + j1].0 ^ u64x2_extract_lane::<1>(red);
        out_chunk[2 * k] = crate::gf64::GF2_64(lo0);
        out_chunk[2 * k + 1] = crate::gf64::GF2_64(lo0 ^ o0);
        out_chunk[2 * k + 2] = crate::gf64::GF2_64(lo1);
        out_chunk[2 * k + 3] = crate::gf64::GF2_64(lo1 ^ o1);
        k += 2;
    }
    if k < pairs {
        let p = p_start + k;
        let (b, j) = (p >> half_bits, p & half_mask);
        let base = b * block;
        let jb = (j as u32).to_le_bytes();
        let tw = lut[0][jb[0] as usize].0
            ^ lut[1][jb[1] as usize].0
            ^ lut[2][jb[2] as usize].0
            ^ lut[3][jb[3] as usize].0;
        let o = src[base + half + j].0;
        let prod = crate::gf64::reduce128(clmul64_wasm_simd128(tw, o));
        let lo = src[base + j].0 ^ prod;
        out_chunk[2 * k] = crate::gf64::GF2_64(lo);
        out_chunk[2 * k + 1] = crate::gf64::GF2_64(lo ^ o);
    }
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

/// For the top four bits `n` of a word, what `1 + X + X^3 + X^4` takes of them past `X^64`: `n ^ (n >> 1) ^ (n >> 3)`.
#[cfg(target_arch = "x86_64")]
static OVER: [u8; 16] = {
    let mut t = [0; 16];
    let mut n = 0;
    while n < 16 {
        t[n] = (n ^ (n >> 1) ^ (n >> 3)) as u8;
        n += 1;
    }
    t
};

/// `l + h X^64` in each lane, reduced as [`crate::gf64::reduce128`] does. `X^64 = 1 + X + X^3 + X^4 = (1 + X)(1 + X^3)`, so with the
/// overflow of the top four bits from a table two shifts do for six: shifts are what a core has fewest units for, beside the products.
#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
pub(crate) fn reduce_zmm(l: core::arch::x86_64::__m512i, h: core::arch::x86_64::__m512i) -> core::arch::x86_64::__m512i {
    use core::arch::x86_64::*;
    // SAFETY: `OVER` is sixteen bytes.
    let over = _mm512_broadcast_i32x4(unsafe { _mm_loadu_si128(OVER.as_ptr().cast()) });
    let g = _mm512_xor_si512(h, _mm512_shuffle_epi8(over, _mm512_srli_epi64::<60>(h)));
    let x = _mm512_xor_si512(g, _mm512_add_epi64(g, g));
    _mm512_ternarylogic_epi64::<0x96>(l, x, _mm512_slli_epi64::<3>(x))
}

/// [`reduce_zmm`] on vectors of 256 bits.
#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "avx2")]
pub(crate) fn reduce_ymm(l: core::arch::x86_64::__m256i, h: core::arch::x86_64::__m256i) -> core::arch::x86_64::__m256i {
    use core::arch::x86_64::*;
    // SAFETY: `OVER` is sixteen bytes.
    let over = _mm256_broadcastsi128_si256(unsafe { _mm_loadu_si128(OVER.as_ptr().cast()) });
    let g = _mm256_xor_si256(h, _mm256_shuffle_epi8(over, _mm256_srli_epi64::<60>(h)));
    let x = _mm256_xor_si256(g, _mm256_add_epi64(g, g));
    _mm256_xor_si256(_mm256_xor_si256(l, x), _mm256_slli_epi64::<3>(x))
}

/// Eight-wide `AVX-512 + VPCLMULQDQ` additive-FFT butterfly: computes 8 `GF(2^64)` products
/// with two 512-bit `vpclmulqdq` instructions and reduces all 8 simultaneously via shift/`vpternlogq`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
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
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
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
        let lo8 = _mm512_xor_si512(s8, reduce_zmm(l, h));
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

/// Reduce a pair of carryless products modulo X^64 + X^4 + X^3 + X + 1.
#[cfg(target_arch = "aarch64")]
#[inline]
#[target_feature(enable = "neon,aes")]
fn reduce_pair_neon(p0: u128, p1: u128) -> core::arch::aarch64::uint64x2_t {
    use core::arch::aarch64::*;
    let v0 = vreinterpretq_u64_p128(p0);
    let v1 = vreinterpretq_u64_p128(p1);
    let l = vuzp1q_u64(v0, v1);
    let h = vuzp2q_u64(v0, v1);
    let g = veorq_u64(
        veorq_u64(h, vshrq_n_u64::<63>(h)),
        veorq_u64(vshrq_n_u64::<61>(h), vshrq_n_u64::<60>(h)),
    );
    let lg = veorq_u64(l, g);
    let g13 = veorq_u64(vshlq_n_u64::<1>(g), vshlq_n_u64::<3>(g));
    veorq_u64(veorq_u64(lg, g13), vshlq_n_u64::<4>(g))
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
        let red = reduce_pair_neon(p0, p1);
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
        #[cfg(target_arch = "aarch64")]
        SimdLevel::ArmPmull => 2,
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
///
/// Layer `t` takes its twiddles at offset `2^t (jbase + j)` instead of `2^t j`: `src` is then a
/// gathered part of a larger transform whose halves are `2^t half'` and whose offsets in them start
/// at `jbase` ([`crate::pcs`]'s tiles). `jbase` is a multiple of `lanes`, so the twiddles' affine
/// split into the run's base and the lane stays exact.
pub(crate) fn additive_fft_group(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
    jbase: usize,
) {
    let g = luts.len();
    assert!((1..=3).contains(&g), "one to three layers");
    let lanes = additive_fft_group_lanes();
    assert!(half >= lanes && half.is_power_of_two(), "every half holds a run of lanes");
    assert!(dst_off.is_multiple_of(lanes << g) && dst.len().is_multiple_of(lanes << g), "whole runs");
    // The SIMD loads below may span the entire input block even when this
    // worker owns only a short output slice inside it.
    assert!(half <= src.len() >> g && src.len().is_multiple_of(half << g), "whole input blocks");
    assert!(dst_off <= src.len() && dst.len() <= src.len() - dst_off, "output within input");
    assert!(jbase.is_multiple_of(lanes), "the twiddle base is a multiple of the lanes");
    dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, (dst.len() / 2 * g) as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, (dst.len() / 2 * g) as u64);
    macro_rules! dispatch {
        ($f:ident) => {
            match g {
                1 => $f::<1>(src, dst, dst_off, half, luts, jbase),
                2 => $f::<2>(src, dst, dst_off, half, luts, jbase),
                _ => $f::<3>(src, dst, dst_off, half, luts, jbase),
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
        #[cfg(target_arch = "aarch64")]
        // SAFETY: simd_level checks little-endian AES and PMULL.
        SimdLevel::ArmPmull => unsafe { dispatch!(additive_fft_group_arm) },
        _ => dispatch!(additive_fft_group_scalar),
    }
}

/// The body of [`additive_fft_group`] for `$lanes` lanes, in the caller's `unsafe` block: `$load(ptr)`,
/// `$store(ptr, v)`, `$xor`, `$mul(twiddles, values)`, `$set(&[u64; $lanes])`, functions with the
/// caller's target features so that they inline.
macro_rules! additive_fft_group_body {
    ($G:ident, $src:ident, $dst:ident, $dst_off:ident, $half:ident, $luts:ident, $jbase:ident,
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
                let tb = byte_lut_twiddle($luts[t], ($jbase + j0) << t) ^ at_zero[t];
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
    jbase: usize,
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
    unsafe { additive_fft_group_body!(G, src, dst, dst_off, half, luts, jbase, 1, 0u64, load, store, xor, mul, set) }
}

/// Process adjacent butterflies together across up to three layers. Keep both
/// products in NEON registers through reduction and the next layer's XOR.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon,aes")]
unsafe fn additive_fft_group_arm<const G: usize>(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
    jbase: usize,
) {
    use core::arch::aarch64::*;
    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn mul2(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        let p0 = vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b));
        let p1 = vmull_p64(vgetq_lane_u64::<1>(a), vgetq_lane_u64::<1>(b));
        reduce_pair_neon(p0, p1)
    }
    let set = |w: &[u64; 2]| {
        // SAFETY: each input contains two readable words.
        unsafe { vld1q_u64(w.as_ptr()) }
    };
    // SAFETY: the group dispatch checks that every input and output run
    // comprises whole pairs. Stage loads and scratch stores are unaligned.
    unsafe {
        additive_fft_group_body!(
            G, src, dst, dst_off, half, luts, jbase, 2, vdupq_n_u64(0), vld1q_u64, vst1q_u64, veorq_u64, mul2, set
        )
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn additive_fft_group_avx2<const G: usize>(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
    jbase: usize,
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
        reduce_ymm(l, h)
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
    unsafe { additive_fft_group_body!(G, src, dst, dst_off, half, luts, jbase, 4, _mm256_setzero_si256(), load, store, xor, mul4, set) }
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
    jbase: usize,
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
        reduce_ymm(l, h)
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
    unsafe { additive_fft_group_body!(G, src, dst, dst_off, half, luts, jbase, 4, _mm256_setzero_si256(), load, store, xor, mul4, set) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
unsafe fn additive_fft_group_avx512<const G: usize>(
    src: &[crate::gf64::GF2_64],
    dst: &mut [crate::gf64::GF2_64],
    dst_off: usize,
    half: usize,
    luts: &[&[[crate::gf64::GF2_64; 256]; 4]],
    jbase: usize,
) {
    use core::arch::x86_64::*;

    /// Eight `GF(2^64)` products, as in `additive_fft_chunk_avx512`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn mul8(a: __m512i, b: __m512i) -> __m512i {
        let p_even = _mm512_clmulepi64_epi128::<0x00>(a, b);
        let p_odd = _mm512_clmulepi64_epi128::<0x11>(a, b);
        let l = _mm512_unpacklo_epi64(p_even, p_odd);
        let h = _mm512_unpackhi_epi64(p_even, p_odd);
        reduce_zmm(l, h)
    }

    /// One butterfly on eight lanes: `(u + w v, u + w v + v)`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn butterfly(u: __m512i, v: __m512i, w: __m512i) -> (__m512i, __m512i) {
        let lo = _mm512_xor_si512(u, mul8(w, v));
        (lo, _mm512_xor_si512(lo, v))
    }

    // The layers are written out for each `G`, so the values stay in registers, and the
    // outputs leave through word shuffles: output word `2^G i + q` of a run is lane `i` of
    // result `q`. `_mm512_unpack{lo,hi}_epi64(a, b)` gives `[a_(2l), b_(2l)]` and
    // `[a_(2l+1), b_(2l+1)]` in each 128-bit lane `l`; `_mm512_shuffle_i64x2(a, b, imm)` gives
    // the 128-bit lanes `[a[imm & 3], a[imm >> 2 & 3], b[imm >> 4 & 3], b[imm >> 6]]`, so `0x88`
    // takes lanes `0, 2` of each, `0xdd` lanes `1, 3`, `0x44` lanes `0, 1`, `0xee` lanes `2, 3`.
    let n_out: usize = 1 << G;
    let block = half << G;
    // `small[t][q]`: lane `i` holds `tw_t(2^t i + q)`, as in `additive_fft_group_body`.
    let mut small = [[_mm512_setzero_si512(); 4]; 3];
    let mut at_zero = [0u64; 3];
    for t in 0..G {
        at_zero[t] = byte_lut_twiddle(luts[t], 0);
        for q in 0..1usize << t {
            let mut w = [0u64; 8];
            for (i, slot) in w.iter_mut().enumerate() {
                *slot = byte_lut_twiddle(luts[t], (i << t) + q);
            }
            // SAFETY: `w` is eight words.
            small[t][q] = unsafe { _mm512_loadu_si512(w.as_ptr().cast()) };
        }
    }
    let src_ptr = src.as_ptr().cast::<u64>();
    let dst_ptr = dst.as_mut_ptr().cast::<u64>();
    let (mut b, mut j0) = (dst_off / block, (dst_off % block) >> G);
    let mut o = 0usize;
    while o < dst.len() {
        let base = b * block + j0;
        // `j0 + 8 <= half`, so eight words from `base + k half` lie in block `b` of `src`; the
        // run of `8 << G` output words at `o` lies in `dst`, whose length is whole runs.
        debug_assert!(base + (n_out - 1) * half + 8 <= src.len() && o + (8 << G) <= dst.len());
        // SAFETY: by the bounds above (`additive_fft_group` asserts whole blocks and runs).
        let x = |k: usize| unsafe { _mm512_loadu_si512(src_ptr.add(base + k * half).cast()) };
        let w = |t: usize, q: usize| {
            let at = byte_lut_twiddle(luts[t], (jbase + j0) << t) ^ at_zero[t];
            _mm512_xor_si512(_mm512_set1_epi64(at as i64), small[t][q])
        };
        // SAFETY: as above.
        let put = |i: usize, v: __m512i| unsafe { _mm512_storeu_si512(dst_ptr.add(o + 8 * i).cast(), v) };
        match G {
            1 => {
                let (y0, y1) = butterfly(x(0), x(1), w(0, 0));
                let (t0, t1) = (_mm512_unpacklo_epi64(y0, y1), _mm512_unpackhi_epi64(y0, y1));
                let lo = _mm512_shuffle_i64x2::<0x44>(t0, t1);
                let hi = _mm512_shuffle_i64x2::<0xee>(t0, t1);
                put(0, _mm512_shuffle_i64x2::<0xd8>(lo, lo));
                put(1, _mm512_shuffle_i64x2::<0xd8>(hi, hi));
            }
            2 => {
                let w0 = w(0, 0);
                let (a0, a1) = butterfly(x(0), x(1), w0);
                let (a2, a3) = butterfly(x(2), x(3), w0);
                let (y0, y1) = butterfly(a0, a2, w(1, 0));
                let (y2, y3) = butterfly(a1, a3, w(1, 1));
                let (t0, t1) = (_mm512_unpacklo_epi64(y0, y1), _mm512_unpackhi_epi64(y0, y1));
                let (t2, t3) = (_mm512_unpacklo_epi64(y2, y3), _mm512_unpackhi_epi64(y2, y3));
                let (e01, e23) = (_mm512_shuffle_i64x2::<0x44>(t0, t2), _mm512_shuffle_i64x2::<0xee>(t0, t2));
                let (o01, o23) = (_mm512_shuffle_i64x2::<0x44>(t1, t3), _mm512_shuffle_i64x2::<0xee>(t1, t3));
                put(0, _mm512_shuffle_i64x2::<0x88>(e01, o01));
                put(1, _mm512_shuffle_i64x2::<0xdd>(e01, o01));
                put(2, _mm512_shuffle_i64x2::<0x88>(e23, o23));
                put(3, _mm512_shuffle_i64x2::<0xdd>(e23, o23));
            }
            _ => {
                let w0 = w(0, 0);
                let (a0, a1) = butterfly(x(0), x(1), w0);
                let (a2, a3) = butterfly(x(2), x(3), w0);
                let (a4, a5) = butterfly(x(4), x(5), w0);
                let (a6, a7) = butterfly(x(6), x(7), w0);
                let (w10, w11) = (w(1, 0), w(1, 1));
                let (b0, b1) = butterfly(a0, a2, w10);
                let (b2, b3) = butterfly(a1, a3, w11);
                let (b4, b5) = butterfly(a4, a6, w10);
                let (b6, b7) = butterfly(a5, a7, w11);
                let (y0, y1) = butterfly(b0, b4, w(2, 0));
                let (y2, y3) = butterfly(b1, b5, w(2, 1));
                let (y4, y5) = butterfly(b2, b6, w(2, 2));
                let (y6, y7) = butterfly(b3, b7, w(2, 3));
                let (t0, t1) = (_mm512_unpacklo_epi64(y0, y1), _mm512_unpackhi_epi64(y0, y1));
                let (t2, t3) = (_mm512_unpacklo_epi64(y2, y3), _mm512_unpackhi_epi64(y2, y3));
                let (t4, t5) = (_mm512_unpacklo_epi64(y4, y5), _mm512_unpackhi_epi64(y4, y5));
                let (t6, t7) = (_mm512_unpacklo_epi64(y6, y7), _mm512_unpackhi_epi64(y6, y7));
                // Lanes `0, 2` and `1, 3` of the even words (`u`) and of the odd words (`v`).
                let (u0, u1) = (_mm512_shuffle_i64x2::<0x88>(t0, t2), _mm512_shuffle_i64x2::<0xdd>(t0, t2));
                let (u2, u3) = (_mm512_shuffle_i64x2::<0x88>(t4, t6), _mm512_shuffle_i64x2::<0xdd>(t4, t6));
                let (v0, v1) = (_mm512_shuffle_i64x2::<0x88>(t1, t3), _mm512_shuffle_i64x2::<0xdd>(t1, t3));
                let (v2, v3) = (_mm512_shuffle_i64x2::<0x88>(t5, t7), _mm512_shuffle_i64x2::<0xdd>(t5, t7));
                put(0, _mm512_shuffle_i64x2::<0x88>(u0, u2));
                put(1, _mm512_shuffle_i64x2::<0x88>(v0, v2));
                put(2, _mm512_shuffle_i64x2::<0x88>(u1, u3));
                put(3, _mm512_shuffle_i64x2::<0x88>(v1, v3));
                put(4, _mm512_shuffle_i64x2::<0xdd>(u0, u2));
                put(5, _mm512_shuffle_i64x2::<0xdd>(v0, v2));
                put(6, _mm512_shuffle_i64x2::<0xdd>(u1, u3));
                put(7, _mm512_shuffle_i64x2::<0xdd>(v1, v3));
            }
        }
        o += 8 << G;
        j0 += 8;
        if j0 == half {
            j0 = 0;
            b += 1;
        }
    }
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
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        gf64_mul_add_wasm(&mut dst[..n], &src[..n], scalar.0);
        return;
    }
    #[allow(unreachable_code)]
    gf64_mul_add_portable(&mut dst[..n], &src[..n], scalar.0);
}

/// `dst[i] ^= sum_k scalars[k] * src[k * stride + i]`: the products of all rows are added before the one reduction of
/// an element, where [`gf64_mul_add_slice`] for each row would reduce them all.
pub fn gf64_mul_add_rows(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], stride: usize, scalars: &[crate::gf64::GF2_64]) {
    let (n, k) = (dst.len(), scalars.len());
    if n == 0 || k == 0 {
        return;
    }
    assert!(stride >= n && src.len() >= (k - 1) * stride + n, "gf64_mul_add_rows: {k} rows of {n} at stride {stride}");
    #[cfg(target_arch = "x86_64")]
    {
        let products = (n * k) as u64;
        let count = || {
            dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, products);
            dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, products);
        };
        match simd_level() {
            SimdLevel::Avx512Vpclmul => {
                count();
                // SAFETY: the features are verified by `simd_level`, the lengths above.
                return unsafe { gf64_mul_add_rows_avx512(dst, src, stride, scalars) };
            }
            SimdLevel::VpclmulAvx2 => {
                count();
                // SAFETY: as above.
                return unsafe { gf64_mul_add_rows_avx2(dst, src, stride, scalars) };
            }
            SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => {
                count();
                // SAFETY: as above.
                return unsafe { gf64_mul_add_rows_pclmul(dst, src, stride, scalars, 0) };
            }
            SimdLevel::Portable => {}
        }
    }
    #[cfg(target_arch = "aarch64")]
    if simd_level() == SimdLevel::ArmPmull {
        dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, (n * k) as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, (n * k) as u64);
        // SAFETY: `aes` + `pmull` verified by `simd_level`, the lengths above.
        return unsafe { gf64_mul_add_rows_arm(dst, src, stride, scalars) };
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        wasm_clmul::mul_add_rows(dst, scalars, |k, j| wasm_clmul::nibbles_v128(src[k * stride + j].0));
        return;
    }
    #[allow(unreachable_code)]
    for (row, &c) in src.chunks(stride).zip(scalars) {
        gf64_mul_add_slice(dst, &row[..n], c);
    }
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
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        gf64_scale_wasm(dst, scalar.0);
        return;
    }
    #[allow(unreachable_code)]
    gf64_scale_portable(dst, scalar.0);
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
fn gf64_mul_add_wasm(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], scalar: u64) {
    use core::arch::wasm32::*;
    use wasm_clmul::{PreparedGf64Wasm, reduce_pair_v128};

    let prep = PreparedGf64Wasm::new(scalar);
    let n = dst.len();
    let mut i = 0usize;
    while i + 2 <= n {
        let p0 = prep.mul_v128(src[i].0);
        let p1 = prep.mul_v128(src[i + 1].0);
        let red = reduce_pair_v128(p0, p1);
        dst[i].0 ^= u64x2_extract_lane::<0>(red);
        dst[i + 1].0 ^= u64x2_extract_lane::<1>(red);
        i += 2;
    }
    if i < n {
        dst[i].0 ^= crate::gf64::reduce128(prep.mul_u64(src[i].0));
    }
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
fn gf64_scale_wasm(dst: &mut [crate::gf64::GF2_64], scalar: u64) {
    use core::arch::wasm32::*;
    use wasm_clmul::{PreparedGf64Wasm, reduce_pair_v128};

    let prep = PreparedGf64Wasm::new(scalar);
    let n = dst.len();
    let mut i = 0usize;
    while i + 2 <= n {
        let p0 = prep.mul_v128(dst[i].0);
        let p1 = prep.mul_v128(dst[i + 1].0);
        let red = reduce_pair_v128(p0, p1);
        dst[i].0 = u64x2_extract_lane::<0>(red);
        dst[i + 1].0 = u64x2_extract_lane::<1>(red);
        i += 2;
    }
    if i < n {
        dst[i].0 = crate::gf64::reduce128(prep.mul_u64(dst[i].0));
    }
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
            let v0 = vreinterpretq_u64_p128(p0);
            let v1 = vreinterpretq_u64_p128(p1);
            let v2 = vreinterpretq_u64_p128(p2);
            let v3 = vreinterpretq_u64_p128(p3);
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
            let v0 = vreinterpretq_u64_p128(p0);
            let v1 = vreinterpretq_u64_p128(p1);
            let v2 = vreinterpretq_u64_p128(p2);
            let v3 = vreinterpretq_u64_p128(p3);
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
            let red = reduce_ymm(l, h);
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
            let red = reduce_ymm(l, h);
            _mm256_storeu_si256(dst_ptr.add(i).cast(), red);
        }
        i += 4;
    }
    if i < n {
        unsafe { gf64_scale_pclmul(&mut dst[i..], scalar) };
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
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
            let cur = _mm512_loadu_si512(dst_ptr.add(i).cast());
            _mm512_storeu_si512(dst_ptr.add(i).cast(), _mm512_xor_si512(cur, reduce_zmm(l, h)));
        }
        i += 8;
    }
    if i < n {
        unsafe { gf64_mul_add_pclmul(&mut dst[i..], &src[i..], scalar) };
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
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
            _mm512_storeu_si512(dst_ptr.add(i).cast(), reduce_zmm(l, h));
        }
        i += 8;
    }
    if i < n {
        unsafe { gf64_scale_pclmul(&mut dst[i..], scalar) };
    }
}

/// Columns `from..` of [`gf64_mul_add_rows`], four at a time.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
unsafe fn gf64_mul_add_rows_pclmul(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], stride: usize, scalars: &[crate::gf64::GF2_64], from: usize) {
    use core::arch::x86_64::*;
    let (n, sp, dp) = (dst.len(), src.as_ptr().cast::<u64>(), dst.as_mut_ptr().cast::<u64>());
    let poly = _mm_set_epi64x(0, crate::gf64::MOD_POLY_LOW as i64);
    let reduce = |p: __m128i| {
        let t1 = _mm_clmulepi64_si128::<0x01>(p, poly);
        let t2 = _mm_clmulepi64_si128::<0x01>(t1, poly);
        _mm_xor_si128(_mm_xor_si128(p, t1), t2)
    };
    let mut i = from;
    while i + 4 <= n {
        let mut acc = [_mm_setzero_si128(); 4];
        for (k, c) in scalars.iter().enumerate() {
            let s = _mm_set_epi64x(0, c.0 as i64);
            // SAFETY: `k * stride + i + 4 <= (scalars.len() - 1) * stride + n <= src.len()`.
            let (x, y) = unsafe { (_mm_loadu_si128(sp.add(k * stride + i).cast()), _mm_loadu_si128(sp.add(k * stride + i + 2).cast())) };
            acc[0] = _mm_xor_si128(acc[0], _mm_clmulepi64_si128::<0x00>(s, x));
            acc[1] = _mm_xor_si128(acc[1], _mm_clmulepi64_si128::<0x10>(s, x));
            acc[2] = _mm_xor_si128(acc[2], _mm_clmulepi64_si128::<0x00>(s, y));
            acc[3] = _mm_xor_si128(acc[3], _mm_clmulepi64_si128::<0x10>(s, y));
        }
        for h in 0..2 {
            let r = _mm_unpacklo_epi64(reduce(acc[2 * h]), reduce(acc[2 * h + 1]));
            // SAFETY: `i + 2 h + 2 <= n`.
            unsafe {
                let at = dp.add(i + 2 * h).cast::<__m128i>();
                _mm_storeu_si128(at, _mm_xor_si128(_mm_loadu_si128(at), r));
            }
        }
        i += 4;
    }
    for (j, d) in dst.iter_mut().enumerate().skip(i) {
        let mut acc = _mm_setzero_si128();
        for (k, c) in scalars.iter().enumerate() {
            acc = _mm_xor_si128(acc, _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, c.0 as i64), _mm_set_epi64x(0, src[k * stride + j].0 as i64)));
        }
        d.0 ^= _mm_cvtsi128_si64(reduce(acc)) as u64;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,vpclmulqdq")]
unsafe fn gf64_mul_add_rows_avx2(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], stride: usize, scalars: &[crate::gf64::GF2_64]) {
    use core::arch::x86_64::*;
    let (n, sp, dp) = (dst.len(), src.as_ptr().cast::<u64>(), dst.as_mut_ptr().cast::<u64>());
    let mut i = 0;
    while i + 8 <= n {
        let mut acc = [_mm256_setzero_si256(); 4];
        for (k, c) in scalars.iter().enumerate() {
            let s = _mm256_set1_epi64x(c.0 as i64);
            // SAFETY: `k * stride + i + 8 <= src.len()`.
            let (x, y) = unsafe { (_mm256_loadu_si256(sp.add(k * stride + i).cast()), _mm256_loadu_si256(sp.add(k * stride + i + 4).cast())) };
            acc[0] = _mm256_xor_si256(acc[0], _mm256_clmulepi64_epi128::<0x00>(s, x));
            acc[1] = _mm256_xor_si256(acc[1], _mm256_clmulepi64_epi128::<0x11>(s, x));
            acc[2] = _mm256_xor_si256(acc[2], _mm256_clmulepi64_epi128::<0x00>(s, y));
            acc[3] = _mm256_xor_si256(acc[3], _mm256_clmulepi64_epi128::<0x11>(s, y));
        }
        for h in 0..2 {
            let (even, odd) = (acc[2 * h], acc[2 * h + 1]);
            // SAFETY: `i + 4 h + 4 <= n`.
            unsafe {
                let r = reduce_ymm(_mm256_unpacklo_epi64(even, odd), _mm256_unpackhi_epi64(even, odd));
                let at = dp.add(i + 4 * h).cast::<__m256i>();
                _mm256_storeu_si256(at, _mm256_xor_si256(_mm256_loadu_si256(at), r));
            }
        }
        i += 8;
    }
    // SAFETY: the caller's.
    unsafe { gf64_mul_add_rows_pclmul(dst, src, stride, scalars, i) };
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
unsafe fn gf64_mul_add_rows_avx512(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], stride: usize, scalars: &[crate::gf64::GF2_64]) {
    use core::arch::x86_64::*;
    let (n, sp, dp) = (dst.len(), src.as_ptr().cast::<u64>(), dst.as_mut_ptr().cast::<u64>());
    let mut i = 0;
    while i + 16 <= n {
        let mut acc = [_mm512_setzero_si512(); 4];
        for (k, c) in scalars.iter().enumerate() {
            let s = _mm512_set1_epi64(c.0 as i64);
            // SAFETY: `k * stride + i + 16 <= src.len()`.
            let (x, y) = unsafe { (_mm512_loadu_si512(sp.add(k * stride + i).cast()), _mm512_loadu_si512(sp.add(k * stride + i + 8).cast())) };
            acc[0] = _mm512_xor_si512(acc[0], _mm512_clmulepi64_epi128::<0x00>(s, x));
            acc[1] = _mm512_xor_si512(acc[1], _mm512_clmulepi64_epi128::<0x11>(s, x));
            acc[2] = _mm512_xor_si512(acc[2], _mm512_clmulepi64_epi128::<0x00>(s, y));
            acc[3] = _mm512_xor_si512(acc[3], _mm512_clmulepi64_epi128::<0x11>(s, y));
        }
        for h in 0..2 {
            let (even, odd) = (acc[2 * h], acc[2 * h + 1]);
            // SAFETY: `i + 8 h + 8 <= n`.
            unsafe {
                let r = reduce_zmm(_mm512_unpacklo_epi64(even, odd), _mm512_unpackhi_epi64(even, odd));
                let at = dp.add(i + 8 * h).cast::<__m512i>();
                _mm512_storeu_si512(at, _mm512_xor_si512(_mm512_loadu_si512(at), r));
            }
        }
        i += 16;
    }
    // SAFETY: the caller's.
    unsafe { gf64_mul_add_rows_pclmul(dst, src, stride, scalars, i) };
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon,aes")]
unsafe fn gf64_mul_add_rows_arm(dst: &mut [crate::gf64::GF2_64], src: &[crate::gf64::GF2_64], stride: usize, scalars: &[crate::gf64::GF2_64]) {
    use core::arch::aarch64::*;
    let (n, sp) = (dst.len(), src.as_ptr().cast::<u64>());
    let mut i = 0;
    while i + 4 <= n {
        let mut acc = [vdupq_n_u64(0); 4];
        for (k, c) in scalars.iter().enumerate() {
            for (j, a) in acc.iter_mut().enumerate() {
                // SAFETY: `k * stride + i + 4 <= src.len()`.
                let x = unsafe { *sp.add(k * stride + i + j) };
                *a = veorq_u64(*a, vreinterpretq_u64_p128(vmull_p64(c.0, x)));
            }
        }
        for (d, a) in dst[i..i + 4].iter_mut().zip(acc) {
            d.0 ^= crate::gf64::reduce128(vreinterpretq_p128_u64(a));
        }
        i += 4;
    }
    for (j, d) in dst.iter_mut().enumerate().skip(i) {
        let acc = scalars.iter().enumerate().fold(0u128, |a, (k, c)| a ^ vmull_p64(c.0, src[k * stride + j].0));
        d.0 ^= crate::gf64::reduce128(acc);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The vectors' reductions are [`crate::gf64::reduce128`], for every pattern of the bits that overflow twice.
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn vector_reductions_are_the_words() {
        use core::arch::x86_64::*;
        let mix = |i: u64| (i + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i << 7);
        for top in 0..16u64 {
            for i in 0..8u64 {
                let l: [u64; 8] = core::array::from_fn(|k| mix(8 * i + k as u64));
                let h: [u64; 8] = core::array::from_fn(|k| match i {
                    0 => top << 60,
                    1 => (top << 60) | (!0 >> 4),
                    _ => (top << 60) | (mix(1000 * i + k as u64) >> 4),
                });
                let want: [u64; 8] = core::array::from_fn(|k| crate::gf64::reduce128((h[k] as u128) << 64 | l[k] as u128));
                let mut got = [0u64; 8];
                if std::arch::is_x86_feature_detected!("avx2") {
                    for half in [0, 4] {
                        // SAFETY: AVX2 was detected; four words at `half` of each array.
                        unsafe {
                            let at = |a: &[u64; 8]| _mm256_loadu_si256(a.as_ptr().add(half).cast());
                            _mm256_storeu_si256(got.as_mut_ptr().add(half).cast(), reduce_ymm(at(&l), at(&h)));
                        }
                    }
                    assert_eq!(got, want);
                }
                if SimdLevel::supported().contains(&SimdLevel::Avx512Vpclmul) {
                    // SAFETY: the tier's features were detected; eight words of each array.
                    unsafe { _mm512_storeu_si512(got.as_mut_ptr().cast(), reduce_zmm(_mm512_loadu_si512(l.as_ptr().cast()), _mm512_loadu_si512(h.as_ptr().cast()))) };
                    assert_eq!(got, want);
                }
            }
        }
    }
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
    fn gf64_mul_add_rows_is_a_mul_add_for_each_row() {
        let mut rng = SplitMix64::new(0x6F64_F4A2);
        for n in [1usize, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 23, 31, 33, 388] {
            for k in [0usize, 1, 2, 5, 31, 32] {
                let stride = n + 3;
                let src: Vec<GF2_64> = (0..k * stride).map(|_| GF2_64(rng.next_u64())).collect();
                let mut scalars: Vec<GF2_64> = (0..k).map(|_| GF2_64(rng.next_u64())).collect();
                scalars.iter_mut().step_by(3).for_each(|c| *c = GF2_64::ZERO);
                let init: Vec<GF2_64> = (0..n).map(|_| GF2_64(rng.next_u64())).collect();
                let mut want = init.clone();
                for (row, c) in src.chunks(stride).zip(&scalars) {
                    gf64_mul_add_portable(&mut want, &row[..n], c.0);
                }
                let mut got = init.clone();
                gf64_mul_add_rows(&mut got, &src, stride, &scalars);
                assert_eq!(got, want, "{k} rows of {n}");
                // Every tier this CPU has, and not only the one it uses.
                #[cfg(target_arch = "x86_64")]
                for tier in clmul_tiers() {
                    let mut got = init.clone();
                    // SAFETY: `clmul_tiers` lists what the CPU has; the lengths are those of the call above.
                    match tier {
                        "avx512" => unsafe { gf64_mul_add_rows_avx512(&mut got, &src, stride, &scalars) },
                        "vpclmul" => unsafe { gf64_mul_add_rows_avx2(&mut got, &src, stride, &scalars) },
                        "pclmul" | "pclmul-avx2" => unsafe { gf64_mul_add_rows_pclmul(&mut got, &src, stride, &scalars, 0) },
                        _ => continue,
                    }
                    assert_eq!(got, want, "{tier}: {k} rows of {n}");
                }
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
                // The grouped method factors twiddles as an affine function
                // of the index. Each byte contributes an independent linear map.
                let basis: [GF2_64; 8] = core::array::from_fn(|_| GF2_64(rng.next_u64()));
                row[0] = GF2_64(rng.next_u64());
                for i in 1usize..256 {
                    row[i] = row[i & (i - 1)] ^ basis[i.trailing_zeros() as usize];
                }
            }
        }
        let lanes = additive_fft_group_lanes();
        for g in 1..=3usize {
            let lut_refs: Vec<&[[GF2_64; 256]; 4]> = luts[..g].iter().collect();
            for half_bits in 0..=9usize {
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
                    additive_fft_group(&src, &mut got, dst_off, half, &lut_refs, 0);
                    assert_eq!(&got[..], &seq[dst_off..dst_off + got.len()], "g={g} half={half} off={dst_off}");
                }
            }
        }
    }
}
