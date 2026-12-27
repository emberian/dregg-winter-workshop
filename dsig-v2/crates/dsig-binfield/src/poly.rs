//! Binary-characteristic multilinear helpers over [`GF2_64`], a challenge field `E` ([`ChallengeField`]),
//!
//! Generic multilinear operations ([`eq_table`], [`eq_eval`], [`fold`], [`mle_eval`],
//! [`interpolate_at`]) are re-exported directly from [`dsig_field::poly`]; this module retains
//! only the packed-bit byte-LUT evaluator, base-to-extension `GF2_64 -> E` folding, and the
//! multiplication-free binary Möbius/zeta transform.

pub use dsig_field::poly::{
    eq_at_index, eq_eval, eq_table, fold, horner, interpolate_at, interpolate_coeffs, mle_eval,
};

use dsig_field::par;

use crate::ext::{BinExt, ChallengeField, dot, fold_gf64_slice, mul_add_slice};
use crate::gf64::GF2_64;

/// Transpose a 64 x 64 bit matrix in-place: bit `c` of word `r` moves to bit `r` of word `c`.
#[inline]
pub fn transpose64(a: &mut [u64; 64]) {
    #[cfg(target_arch = "x86_64")]
    if crate::clmul::has_avx512_gfni_vbmi() {
        // SAFETY: the features `transpose64_gfni` enables are present.
        return unsafe { transpose64_gfni(a) };
    }
    transpose64_portable(a);
}

/// [`transpose64`] by shifts and masks.
#[inline]
pub fn transpose64_portable(a: &mut [u64; 64]) {
    let mut j = 32usize;
    let mut m: u64 = 0x0000_0000_FFFF_FFFF;
    while j != 0 {
        let mut k = 0usize;
        while k < 64 {
            let t = ((a[k] >> j) ^ a[k + j]) & m;
            a[k] ^= t << j;
            a[k + j] ^= t;
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        m ^= m << j;
    }
}

/// Byte `8 C + 7 - j` of each group of eight words is byte `C` of word `j`: qword `C` then holds
/// the 8 x 8 bit block of columns `8 C ..` in byte-reversed rows, as `vgf2p8affineqb` reads a matrix.
#[cfg(target_arch = "x86_64")]
const BLOCK_ROWS: Align64 = {
    let mut a = [0u8; 64];
    let mut c = 0usize;
    while c < 8 {
        let mut j = 0usize;
        while j < 8 {
            a[8 * c + 7 - j] = (8 * j + c) as u8;
            j += 1;
        }
        c += 1;
    }
    Align64(a)
};

/// [`transpose64`] with AVX-512 and GFNI: the 64 words as eight registers of eight; in each, the
/// 8 x 8 bit blocks gathered into qwords (a byte permutation), each block transposed by one
/// `vgf2p8affineqb` against the unit bytes (qword `C` of register `R`, byte `k`, bit `b` is then bit
/// `8 C + k` of word `8 R + b`), the 8 x 8 qwords transposed across the registers, and each
/// register's 8 x 8 bytes transposed into words.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
unsafe fn transpose64_gfni(a: &mut [u64; 64]) {
    use core::arch::x86_64::*;
    // SAFETY: the index tables are 64-byte aligned; `a` is 512 readable and writable bytes.
    unsafe {
        let rows = _mm512_load_si512(BLOCK_ROWS.0.as_ptr().cast());
        let bytes = _mm512_load_si512(TRANSPOSE_8X8_BYTES.0.as_ptr().cast());
        let unit = _mm512_set1_epi64(0x8040_2010_0804_0201u64 as i64);
        let r: [__m512i; 8] = core::array::from_fn(|g| {
            let v = _mm512_loadu_si512(a.as_ptr().add(8 * g).cast());
            _mm512_gf2p8affine_epi64_epi8::<0>(unit, _mm512_permutexvar_epi8(rows, v))
        });
        let i = |x: [i64; 8]| _mm512_setr_epi64(x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]);
        let (a_lo, a_hi) = (i([0, 8, 2, 10, 4, 12, 6, 14]), i([1, 9, 3, 11, 5, 13, 7, 15]));
        let (b_lo, b_hi) = (i([0, 1, 8, 9, 4, 5, 12, 13]), i([2, 3, 10, 11, 6, 7, 14, 15]));
        let (c_lo, c_hi) = (i([0, 1, 2, 3, 8, 9, 10, 11]), i([4, 5, 6, 7, 12, 13, 14, 15]));
        let mut s = [_mm512_setzero_si512(); 8];
        for m in 0..4 {
            s[2 * m] = _mm512_permutex2var_epi64(r[2 * m], a_lo, r[2 * m + 1]);
            s[2 * m + 1] = _mm512_permutex2var_epi64(r[2 * m], a_hi, r[2 * m + 1]);
        }
        let mut t = [_mm512_setzero_si512(); 8];
        for n in 0..2 {
            for p in 0..2 {
                let k = 4 * n + p;
                t[k] = _mm512_permutex2var_epi64(s[k], b_lo, s[k + 2]);
                t[k + 2] = _mm512_permutex2var_epi64(s[k], b_hi, s[k + 2]);
            }
        }
        for k in 0..4 {
            let lo = _mm512_permutex2var_epi64(t[k], c_lo, t[k + 4]);
            let hi = _mm512_permutex2var_epi64(t[k], c_hi, t[k + 4]);
            _mm512_storeu_si512(a.as_mut_ptr().add(8 * k).cast(), _mm512_permutexvar_epi8(bytes, lo));
            _mm512_storeu_si512(a.as_mut_ptr().add(8 * (k + 4)).cast(), _mm512_permutexvar_epi8(bytes, hi));
        }
    }
}

/// Packed `GF(2)`-linear evaluator `word: u64 -> sum_{b=0..64} bit_b(word) * weights[b]` in `E`.
///
/// On `x86_64` with `AVX-512F + VL + BW + VBMI + GFNI` (or `AVX2 + GFNI`), stores a compact
/// 2.5 KiB 64-byte-aligned bit-matrix (`mats[in_byte][limb]`) and evaluates 8 words in lockstep
/// via `vgf2p8affineqb`, skipping bytes with zero weights or zero inputs. Otherwise falls back to
/// a sparse-aware 8-byte lookup table.
pub struct WordBitMap<E = BinExt> {
    inner: WordBitMapInner<E>,
}

enum WordBitMapInner<E> {
    #[cfg(target_arch = "x86_64")]
    Gfni(Box<GfniWordMat>),
    #[cfg(target_arch = "x86_64")]
    Avx2Gfni(Box<GfniWordMat>),
    Table {
        tab: Box<[[E; 256]; 8]>,
        nonzero_bytes: u8,
    },
}

#[cfg(target_arch = "x86_64")]
#[repr(align(64))]
struct GfniWordMat {
    mats: [[[u64; 8]; 5]; 8],
    nonzero_bytes: u8,
}

#[cfg(target_arch = "x86_64")]
#[repr(align(64))]
struct Align64([u8; 64]);

#[cfg(target_arch = "x86_64")]
const TRANSPOSE_8X8_BYTES: Align64 = {
    let mut a = [0u8; 64];
    let mut r = 0usize;
    while r < 8 {
        let mut c = 0usize;
        while c < 8 {
            a[8 * c + r] = (8 * r + c) as u8;
            c += 1;
        }
        r += 1;
    }
    Align64(a)
};

/// Build the 8x8 `GF(2)` bit-matrix qword for `vgf2p8affineqb` from 8 input-bit column bytes:
/// `cols[in_bit]` holds output bits `0..8` for `in_bit`, and `vgf2p8affineqb` places output bit
/// `out_bit` in matrix byte `7 - out_bit`.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn pack_gfni_8x8(cols: [u8; 8]) -> u64 {
    let mut x = u64::from_le_bytes(cols);
    let t = (x ^ (x >> 7)) & 0x00AA_00AA_00AA_00AA;
    x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000_CCCC_0000_CCCC;
    x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x0000_0000_F0F0_F0F0;
    x ^= t ^ (t << 28);
    x.swap_bytes()
}

#[cfg(target_arch = "x86_64")]
fn build_gfni_word_mat<E: ChallengeField>(weights: &[E; 64], nonzero_bytes: u8) -> Box<GfniWordMat> {
    let mut mat = Box::new(GfniWordMat { mats: [[[0u64; 8]; 5]; 8], nonzero_bytes });
    fill_gfni_word_mat(weights, &mut mat);
    mat
}

/// The matrices of `mat.nonzero_bytes`; the others are left as they are (never read).
#[cfg(target_arch = "x86_64")]
fn fill_gfni_word_mat<E: ChallengeField>(weights: &[E; 64], mat: &mut GfniWordMat) {
    let wide = crate::clmul::has_avx512_gfni_vbmi();
    let mut mask = mat.nonzero_bytes;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        for limb in 0..E::WORDS {
            let ws: [u64; 8] = core::array::from_fn(|b| weights[8 * p + b].words()[limb].0);
            mat.mats[p][limb] = if wide {
                // SAFETY: the features are present.
                unsafe { gfni_matrices(&ws) }
            } else {
                core::array::from_fn(|o| pack_gfni_8x8(ws.map(|w| (w >> (8 * o)) as u8)))
            };
        }
    }
}

/// [`pack_gfni_8x8`] of byte `o` of each of `ws`, for the eight `o`: the bytes gathered into
/// qwords in reversed order ([`BLOCK_ROWS`]) are a matrix whose products with the unit bytes in
/// reversed order are the columns wanted.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
unsafe fn gfni_matrices(ws: &[u64; 8]) -> [u64; 8] {
    use core::arch::x86_64::*;
    let mut out = [0u64; 8];
    // SAFETY: the table is 64-byte aligned; `ws` and `out` are 64 bytes each.
    unsafe {
        let rows = _mm512_permutexvar_epi8(_mm512_load_si512(BLOCK_ROWS.0.as_ptr().cast()), _mm512_loadu_si512(ws.as_ptr().cast()));
        let unit = _mm512_set1_epi64(0x0102_0408_1020_4080);
        _mm512_storeu_si512(out.as_mut_ptr().cast(), _mm512_gf2p8affine_epi64_epi8::<0>(unit, rows));
    }
    out
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,avx512vbmi,gfni")]
unsafe fn eval_gfni_one<E: ChallengeField>(mat: &GfniWordMat, word: u64) -> E {
    use core::arch::x86_64::*;
    if word == 0 || mat.nonzero_bytes == 0 {
        return E::ZERO;
    }
    let mut acc = [_mm512_setzero_si512(); 5];
    let mut mask = mat.nonzero_bytes;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let b = (word >> (8 * p)) as u8;
        if b == 0 {
            continue;
        }
        let vp = _mm512_set1_epi8(b as i8);
        for limb in 0..E::WORDS {
            // SAFETY: `GfniWordMat` is 64-byte aligned and each `[u64; 8]` is 64 bytes.
            let m = unsafe { _mm512_load_si512(mat.mats[p][limb].as_ptr().cast()) };
            acc[limb] = _mm512_xor_si512(acc[limb], _mm512_gf2p8affine_epi64_epi8::<0>(vp, m));
        }
    }
    let mut out = [GF2_64::ZERO; 5];
    for limb in 0..E::WORDS {
        out[limb] = GF2_64(_mm_cvtsi128_si64(_mm512_cvtepi64_epi8(acc[limb])) as u64);
    }
    E::from_words(&out[..E::WORDS])
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,avx512vbmi,gfni")]
unsafe fn eval_gfni_8<E: ChallengeField>(mat: &GfniWordMat, words: &[u64; 8]) -> [E; 8] {
    use core::arch::x86_64::*;
    if mat.nonzero_bytes == 0 {
        return [E::ZERO; 8];
    }
    // SAFETY: `TRANSPOSE_8X8_BYTES` is 64-byte aligned and `words` is 64 readable bytes.
    let (tidx, wv) = unsafe {
        (
            _mm512_load_si512(TRANSPOSE_8X8_BYTES.0.as_ptr().cast()),
            _mm512_loadu_si512(words.as_ptr().cast()),
        )
    };
    let tr_in = _mm512_permutexvar_epi8(tidx, wv);
    let mut byte_words = [0u64; 8];
    // SAFETY: `byte_words` is 64 writable bytes.
    unsafe { _mm512_storeu_si512(byte_words.as_mut_ptr().cast(), tr_in) };

    let mut acc = [_mm512_setzero_si512(); 5];
    let mut mask = mat.nonzero_bytes;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let bp = byte_words[p];
        if bp == 0 {
            continue;
        }
        let vp = _mm512_set1_epi64(bp as i64);
        for limb in 0..E::WORDS {
            // SAFETY: `GfniWordMat` is 64-byte aligned.
            let m = unsafe { _mm512_load_si512(mat.mats[p][limb].as_ptr().cast()) };
            acc[limb] = _mm512_xor_si512(acc[limb], _mm512_gf2p8affine_epi64_epi8::<0>(vp, m));
        }
    }
    let mut limb_buf = [[0u64; 8]; 5];
    for limb in 0..E::WORDS {
        let tr_out = _mm512_permutexvar_epi8(tidx, acc[limb]);
        // SAFETY: `limb_buf[limb]` is 64 writable bytes.
        unsafe { _mm512_storeu_si512(limb_buf[limb].as_mut_ptr().cast(), tr_out) };
    }
    core::array::from_fn(|k| {
        E::from_words(&[GF2_64(limb_buf[0][k]), GF2_64(limb_buf[1][k]), GF2_64(limb_buf[2][k]), GF2_64(limb_buf[3][k]), GF2_64(limb_buf[4][k])][..E::WORDS])
    })
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,avx512vbmi,gfni")]
unsafe fn eval_gfni_8_pair<E: ChallengeField>(m0: &GfniWordMat, m1: &GfniWordMat, words: &[u64; 8]) -> ([E; 8], [E; 8]) {
    use core::arch::x86_64::*;
    let union_mask = m0.nonzero_bytes | m1.nonzero_bytes;
    if union_mask == 0 {
        return ([E::ZERO; 8], [E::ZERO; 8]);
    }
    // SAFETY: `TRANSPOSE_8X8_BYTES` is 64-byte aligned and `words` is 64 readable bytes.
    let (tidx, wv) = unsafe {
        (
            _mm512_load_si512(TRANSPOSE_8X8_BYTES.0.as_ptr().cast()),
            _mm512_loadu_si512(words.as_ptr().cast()),
        )
    };
    let tr_in = _mm512_permutexvar_epi8(tidx, wv);
    let mut byte_words = [0u64; 8];
    // SAFETY: `byte_words` is 64 writable bytes.
    unsafe { _mm512_storeu_si512(byte_words.as_mut_ptr().cast(), tr_in) };

    let mut acc0 = [_mm512_setzero_si512(); 5];
    let mut acc1 = [_mm512_setzero_si512(); 5];
    let mut mask = union_mask;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let bp = byte_words[p];
        if bp == 0 {
            continue;
        }
        let vp = _mm512_set1_epi64(bp as i64);
        if (m0.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let m = unsafe { _mm512_load_si512(m0.mats[p][limb].as_ptr().cast()) };
                acc0[limb] = _mm512_xor_si512(acc0[limb], _mm512_gf2p8affine_epi64_epi8::<0>(vp, m));
            }
        }
        if (m1.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let m = unsafe { _mm512_load_si512(m1.mats[p][limb].as_ptr().cast()) };
                acc1[limb] = _mm512_xor_si512(acc1[limb], _mm512_gf2p8affine_epi64_epi8::<0>(vp, m));
            }
        }
    }
    let mut b0 = [[0u64; 8]; 5];
    let mut b1 = [[0u64; 8]; 5];
    for limb in 0..E::WORDS {
        unsafe {
            _mm512_storeu_si512(b0[limb].as_mut_ptr().cast(), _mm512_permutexvar_epi8(tidx, acc0[limb]));
            _mm512_storeu_si512(b1[limb].as_mut_ptr().cast(), _mm512_permutexvar_epi8(tidx, acc1[limb]));
        }
    }
    let pack = |buf: &[[u64; 8]; 5]| -> [E; 8] {
        core::array::from_fn(|k| {
            E::from_words(&[GF2_64(buf[0][k]), GF2_64(buf[1][k]), GF2_64(buf[2][k]), GF2_64(buf[3][k]), GF2_64(buf[4][k])][..E::WORDS])
        })
    };
    (pack(&b0), pack(&b1))
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,avx512vbmi,gfni")]
unsafe fn eval_gfni_8_triple<E: ChallengeField>(
    m0: &GfniWordMat,
    m1: &GfniWordMat,
    m2: &GfniWordMat,
    words: &[u64; 8],
) -> ([E; 8], [E; 8], [E; 8]) {
    use core::arch::x86_64::*;
    let union_mask = m0.nonzero_bytes | m1.nonzero_bytes | m2.nonzero_bytes;
    if union_mask == 0 {
        return ([E::ZERO; 8], [E::ZERO; 8], [E::ZERO; 8]);
    }
    // SAFETY: `TRANSPOSE_8X8_BYTES` is 64-byte aligned and `words` is 64 readable bytes.
    let (tidx, wv) = unsafe {
        (
            _mm512_load_si512(TRANSPOSE_8X8_BYTES.0.as_ptr().cast()),
            _mm512_loadu_si512(words.as_ptr().cast()),
        )
    };
    let tr_in = _mm512_permutexvar_epi8(tidx, wv);
    let mut byte_words = [0u64; 8];
    // SAFETY: `byte_words` is 64 writable bytes.
    unsafe { _mm512_storeu_si512(byte_words.as_mut_ptr().cast(), tr_in) };

    let mut acc0 = [_mm512_setzero_si512(); 5];
    let mut acc1 = [_mm512_setzero_si512(); 5];
    let mut acc2 = [_mm512_setzero_si512(); 5];
    let mut mask = union_mask;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let bp = byte_words[p];
        if bp == 0 {
            continue;
        }
        let vp = _mm512_set1_epi64(bp as i64);
        if (m0.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let m = unsafe { _mm512_load_si512(m0.mats[p][limb].as_ptr().cast()) };
                acc0[limb] = _mm512_xor_si512(acc0[limb], _mm512_gf2p8affine_epi64_epi8::<0>(vp, m));
            }
        }
        if (m1.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let m = unsafe { _mm512_load_si512(m1.mats[p][limb].as_ptr().cast()) };
                acc1[limb] = _mm512_xor_si512(acc1[limb], _mm512_gf2p8affine_epi64_epi8::<0>(vp, m));
            }
        }
        if (m2.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let m = unsafe { _mm512_load_si512(m2.mats[p][limb].as_ptr().cast()) };
                acc2[limb] = _mm512_xor_si512(acc2[limb], _mm512_gf2p8affine_epi64_epi8::<0>(vp, m));
            }
        }
    }
    let mut b0 = [[0u64; 8]; 5];
    let mut b1 = [[0u64; 8]; 5];
    let mut b2 = [[0u64; 8]; 5];
    for limb in 0..E::WORDS {
        unsafe {
            _mm512_storeu_si512(b0[limb].as_mut_ptr().cast(), _mm512_permutexvar_epi8(tidx, acc0[limb]));
            _mm512_storeu_si512(b1[limb].as_mut_ptr().cast(), _mm512_permutexvar_epi8(tidx, acc1[limb]));
            _mm512_storeu_si512(b2[limb].as_mut_ptr().cast(), _mm512_permutexvar_epi8(tidx, acc2[limb]));
        }
    }
    let pack = |buf: &[[u64; 8]; 5]| -> [E; 8] {
        core::array::from_fn(|k| {
            E::from_words(&[GF2_64(buf[0][k]), GF2_64(buf[1][k]), GF2_64(buf[2][k]), GF2_64(buf[3][k]), GF2_64(buf[4][k])][..E::WORDS])
        })
    };
    (pack(&b0), pack(&b1), pack(&b2))
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[inline]
unsafe fn transpose_8x8_bytes_avx2(lo_y: core::arch::x86_64::__m256i, hi_y: core::arch::x86_64::__m256i) -> [u64; 8] {
    use core::arch::x86_64::*;
    let a = _mm256_permute2x128_si256::<0x20>(lo_y, hi_y);
    let b = _mm256_permute2x128_si256::<0x31>(lo_y, hi_y);
    let t0 = _mm256_unpacklo_epi8(a, b);
    let t1 = _mm256_unpackhi_epi8(a, b);
    let u0 = _mm256_unpacklo_epi8(t0, t1);
    let u1 = _mm256_unpackhi_epi8(t0, t1);
    let u0_lo = _mm256_castsi256_si128(u0);
    let u0_hi = _mm256_extracti128_si256::<1>(u0);
    let u1_lo = _mm256_castsi256_si128(u1);
    let u1_hi = _mm256_extracti128_si256::<1>(u1);
    let mut out = [0u64; 8];
    // SAFETY: `out` is 64 writable bytes (four 16-byte stores).
    unsafe {
        _mm_storeu_si128(out.as_mut_ptr().cast(), _mm_unpacklo_epi32(u0_lo, u0_hi));
        _mm_storeu_si128(out.as_mut_ptr().add(2).cast(), _mm_unpackhi_epi32(u0_lo, u0_hi));
        _mm_storeu_si128(out.as_mut_ptr().add(4).cast(), _mm_unpacklo_epi32(u1_lo, u1_hi));
        _mm_storeu_si128(out.as_mut_ptr().add(6).cast(), _mm_unpackhi_epi32(u1_lo, u1_hi));
    }
    out
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,gfni")]
unsafe fn eval_avx2_gfni_one<E: ChallengeField>(mat: &GfniWordMat, word: u64) -> E {
    use core::arch::x86_64::*;
    if word == 0 || mat.nonzero_bytes == 0 {
        return E::ZERO;
    }
    let mut acc_lo = [_mm256_setzero_si256(); 5];
    let mut acc_hi = [_mm256_setzero_si256(); 5];
    let mut mask = mat.nonzero_bytes;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let b = (word >> (8 * p)) as u8;
        if b == 0 {
            continue;
        }
        let vp = _mm256_set1_epi8(b as i8);
        for limb in 0..E::WORDS {
            // SAFETY: `GfniWordMat` is 64-byte aligned and each `[u64; 8]` is two 32-byte halves.
            let (m_lo, m_hi) = unsafe {
                (
                    _mm256_load_si256(mat.mats[p][limb].as_ptr().cast()),
                    _mm256_load_si256(mat.mats[p][limb].as_ptr().add(4).cast()),
                )
            };
            acc_lo[limb] = _mm256_xor_si256(acc_lo[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, m_lo));
            acc_hi[limb] = _mm256_xor_si256(acc_hi[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, m_hi));
        }
    }
    let shuf2 = _mm256_setr_epi8(
        0, 8, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
        0, 8, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    );
    let mut out = [GF2_64::ZERO; 5];
    for limb in 0..E::WORDS {
        let p_lo = _mm256_shuffle_epi8(acc_lo[limb], shuf2);
        let p_hi = _mm256_shuffle_epi8(acc_hi[limb], shuf2);
        let b01 = (_mm256_extract_epi16::<0>(p_lo) as u64) & 0xFFFF;
        let b23 = (_mm256_extract_epi16::<8>(p_lo) as u64) & 0xFFFF;
        let b45 = (_mm256_extract_epi16::<0>(p_hi) as u64) & 0xFFFF;
        let b67 = (_mm256_extract_epi16::<8>(p_hi) as u64) & 0xFFFF;
        out[limb] = GF2_64(b01 | (b23 << 16) | (b45 << 32) | (b67 << 48));
    }
    E::from_words(&out[..E::WORDS])
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,gfni")]
unsafe fn eval_avx2_gfni_8<E: ChallengeField>(mat: &GfniWordMat, words: &[u64; 8]) -> [E; 8] {
    use core::arch::x86_64::*;
    if mat.nonzero_bytes == 0 {
        return [E::ZERO; 8];
    }
    // SAFETY: `words` is 64 readable bytes.
    let (w_lo, w_hi) = unsafe {
        (
            _mm256_loadu_si256(words.as_ptr().cast()),
            _mm256_loadu_si256(words.as_ptr().add(4).cast()),
        )
    };
    let byte_words = unsafe { transpose_8x8_bytes_avx2(w_lo, w_hi) };

    let mut acc_lo = [_mm256_setzero_si256(); 5];
    let mut acc_hi = [_mm256_setzero_si256(); 5];
    let mut mask = mat.nonzero_bytes;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let bp = byte_words[p];
        if bp == 0 {
            continue;
        }
        let vp = _mm256_set1_epi64x(bp as i64);
        for limb in 0..E::WORDS {
            // SAFETY: `GfniWordMat` is 64-byte aligned.
            let (m_lo, m_hi) = unsafe {
                (
                    _mm256_load_si256(mat.mats[p][limb].as_ptr().cast()),
                    _mm256_load_si256(mat.mats[p][limb].as_ptr().add(4).cast()),
                )
            };
            acc_lo[limb] = _mm256_xor_si256(acc_lo[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, m_lo));
            acc_hi[limb] = _mm256_xor_si256(acc_hi[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, m_hi));
        }
    }
    let limb_buf: [[u64; 8]; 5] = core::array::from_fn(|limb| unsafe {
        transpose_8x8_bytes_avx2(acc_lo[limb], acc_hi[limb])
    });
    core::array::from_fn(|k| {
        E::from_words(&[GF2_64(limb_buf[0][k]), GF2_64(limb_buf[1][k]), GF2_64(limb_buf[2][k]), GF2_64(limb_buf[3][k]), GF2_64(limb_buf[4][k])][..E::WORDS])
    })
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,gfni")]
unsafe fn eval_avx2_gfni_8_pair<E: ChallengeField>(m0: &GfniWordMat, m1: &GfniWordMat, words: &[u64; 8]) -> ([E; 8], [E; 8]) {
    use core::arch::x86_64::*;
    let union_mask = m0.nonzero_bytes | m1.nonzero_bytes;
    if union_mask == 0 {
        return ([E::ZERO; 8], [E::ZERO; 8]);
    }
    // SAFETY: `words` is 64 readable bytes.
    let (w_lo, w_hi) = unsafe {
        (
            _mm256_loadu_si256(words.as_ptr().cast()),
            _mm256_loadu_si256(words.as_ptr().add(4).cast()),
        )
    };
    let byte_words = unsafe { transpose_8x8_bytes_avx2(w_lo, w_hi) };

    let mut acc0_lo = [_mm256_setzero_si256(); 5];
    let mut acc0_hi = [_mm256_setzero_si256(); 5];
    let mut acc1_lo = [_mm256_setzero_si256(); 5];
    let mut acc1_hi = [_mm256_setzero_si256(); 5];
    let mut mask = union_mask;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let bp = byte_words[p];
        if bp == 0 {
            continue;
        }
        let vp = _mm256_set1_epi64x(bp as i64);
        if (m0.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let (ml, mh) = unsafe {
                    (
                        _mm256_load_si256(m0.mats[p][limb].as_ptr().cast()),
                        _mm256_load_si256(m0.mats[p][limb].as_ptr().add(4).cast()),
                    )
                };
                acc0_lo[limb] = _mm256_xor_si256(acc0_lo[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, ml));
                acc0_hi[limb] = _mm256_xor_si256(acc0_hi[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, mh));
            }
        }
        if (m1.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let (ml, mh) = unsafe {
                    (
                        _mm256_load_si256(m1.mats[p][limb].as_ptr().cast()),
                        _mm256_load_si256(m1.mats[p][limb].as_ptr().add(4).cast()),
                    )
                };
                acc1_lo[limb] = _mm256_xor_si256(acc1_lo[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, ml));
                acc1_hi[limb] = _mm256_xor_si256(acc1_hi[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, mh));
            }
        }
    }
    let b0: [[u64; 8]; 5] = core::array::from_fn(|limb| unsafe { transpose_8x8_bytes_avx2(acc0_lo[limb], acc0_hi[limb]) });
    let b1: [[u64; 8]; 5] = core::array::from_fn(|limb| unsafe { transpose_8x8_bytes_avx2(acc1_lo[limb], acc1_hi[limb]) });
    let pack = |buf: &[[u64; 8]; 5]| -> [E; 8] {
        core::array::from_fn(|k| {
            E::from_words(&[GF2_64(buf[0][k]), GF2_64(buf[1][k]), GF2_64(buf[2][k]), GF2_64(buf[3][k]), GF2_64(buf[4][k])][..E::WORDS])
        })
    };
    (pack(&b0), pack(&b1))
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2,gfni")]
unsafe fn eval_avx2_gfni_8_triple<E: ChallengeField>(
    m0: &GfniWordMat,
    m1: &GfniWordMat,
    m2: &GfniWordMat,
    words: &[u64; 8],
) -> ([E; 8], [E; 8], [E; 8]) {
    use core::arch::x86_64::*;
    let union_mask = m0.nonzero_bytes | m1.nonzero_bytes | m2.nonzero_bytes;
    if union_mask == 0 {
        return ([E::ZERO; 8], [E::ZERO; 8], [E::ZERO; 8]);
    }
    // SAFETY: `words` is 64 readable bytes.
    let (w_lo, w_hi) = unsafe {
        (
            _mm256_loadu_si256(words.as_ptr().cast()),
            _mm256_loadu_si256(words.as_ptr().add(4).cast()),
        )
    };
    let byte_words = unsafe { transpose_8x8_bytes_avx2(w_lo, w_hi) };

    let mut acc0_lo = [_mm256_setzero_si256(); 5];
    let mut acc0_hi = [_mm256_setzero_si256(); 5];
    let mut acc1_lo = [_mm256_setzero_si256(); 5];
    let mut acc1_hi = [_mm256_setzero_si256(); 5];
    let mut acc2_lo = [_mm256_setzero_si256(); 5];
    let mut acc2_hi = [_mm256_setzero_si256(); 5];
    let mut mask = union_mask;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let bp = byte_words[p];
        if bp == 0 {
            continue;
        }
        let vp = _mm256_set1_epi64x(bp as i64);
        if (m0.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let (ml, mh) = unsafe {
                    (
                        _mm256_load_si256(m0.mats[p][limb].as_ptr().cast()),
                        _mm256_load_si256(m0.mats[p][limb].as_ptr().add(4).cast()),
                    )
                };
                acc0_lo[limb] = _mm256_xor_si256(acc0_lo[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, ml));
                acc0_hi[limb] = _mm256_xor_si256(acc0_hi[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, mh));
            }
        }
        if (m1.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let (ml, mh) = unsafe {
                    (
                        _mm256_load_si256(m1.mats[p][limb].as_ptr().cast()),
                        _mm256_load_si256(m1.mats[p][limb].as_ptr().add(4).cast()),
                    )
                };
                acc1_lo[limb] = _mm256_xor_si256(acc1_lo[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, ml));
                acc1_hi[limb] = _mm256_xor_si256(acc1_hi[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, mh));
            }
        }
        if (m2.nonzero_bytes >> p) & 1 != 0 {
            for limb in 0..E::WORDS {
                let (ml, mh) = unsafe {
                    (
                        _mm256_load_si256(m2.mats[p][limb].as_ptr().cast()),
                        _mm256_load_si256(m2.mats[p][limb].as_ptr().add(4).cast()),
                    )
                };
                acc2_lo[limb] = _mm256_xor_si256(acc2_lo[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, ml));
                acc2_hi[limb] = _mm256_xor_si256(acc2_hi[limb], _mm256_gf2p8affine_epi64_epi8::<0>(vp, mh));
            }
        }
    }
    let b0: [[u64; 8]; 5] = core::array::from_fn(|limb| unsafe { transpose_8x8_bytes_avx2(acc0_lo[limb], acc0_hi[limb]) });
    let b1: [[u64; 8]; 5] = core::array::from_fn(|limb| unsafe { transpose_8x8_bytes_avx2(acc1_lo[limb], acc1_hi[limb]) });
    let b2: [[u64; 8]; 5] = core::array::from_fn(|limb| unsafe { transpose_8x8_bytes_avx2(acc2_lo[limb], acc2_hi[limb]) });
    let pack = |buf: &[[u64; 8]; 5]| -> [E; 8] {
        core::array::from_fn(|k| {
            E::from_words(&[GF2_64(buf[0][k]), GF2_64(buf[1][k]), GF2_64(buf[2][k]), GF2_64(buf[3][k]), GF2_64(buf[4][k])][..E::WORDS])
        })
    };
    (pack(&b0), pack(&b1), pack(&b2))
}

fn build_table_word_map<E: ChallengeField>(weights: &[E; 64], nonzero_bytes: u8) -> (Box<[[E; 256]; 8]>, u8) {
    let mut tab: Box<[[E; 256]; 8]> =
        vec![[E::ZERO; 256]; 8].into_boxed_slice().try_into().expect("8 rows");
    let mut mask = nonzero_bytes;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let row = &mut tab[p];
        for v in 1usize..256 {
            row[v] = row[v & (v - 1)] ^ weights[8 * p + v.trailing_zeros() as usize];
        }
    }
    (tab, nonzero_bytes)
}

#[inline(always)]
fn eval_table_one<E: ChallengeField>(tab: &[[E; 256]; 8], nonzero_bytes: u8, word: u64) -> E {
    if word == 0 || nonzero_bytes == 0 {
        return E::ZERO;
    }
    let b = word.to_le_bytes();
    let mut acc = E::ZERO;
    let mut mask = nonzero_bytes;
    while mask != 0 {
        let p = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        acc ^= tab[p][b[p] as usize];
    }
    acc
}

impl<E: ChallengeField> WordBitMap<E> {
    /// Construct a `WordBitMap` for the 64 bit weights `weights`.
    pub fn new(weights: &[E; 64]) -> Self {
        let mut nonzero_bytes = 0u8;
        for p in 0..8 {
            if weights[8 * p..8 * p + 8].iter().any(|&w| w != E::ZERO) {
                nonzero_bytes |= 1u8 << p;
            }
        }
        #[cfg(target_arch = "x86_64")]
        if crate::clmul::has_avx512_gfni_vbmi() {
            return Self { inner: WordBitMapInner::Gfni(build_gfni_word_mat(weights, nonzero_bytes)) };
        }
        #[cfg(target_arch = "x86_64")]
        if crate::clmul::has_avx2_gfni() {
            return Self { inner: WordBitMapInner::Avx2Gfni(build_gfni_word_mat(weights, nonzero_bytes)) };
        }
        let (tab, nonzero_bytes) = build_table_word_map(weights, nonzero_bytes);
        Self { inner: WordBitMapInner::Table { tab, nonzero_bytes } }
    }

    /// `self = Self::new(weights)`, in the memory of the map before where the variant has one form.
    pub fn set(&mut self, weights: &[E; 64]) {
        #[cfg(target_arch = "x86_64")]
        if let WordBitMapInner::Gfni(mat) | WordBitMapInner::Avx2Gfni(mat) = &mut self.inner {
            mat.nonzero_bytes = (0..8).filter(|p| weights[8 * p..8 * p + 8].iter().any(|&w| w != E::ZERO)).fold(0, |m, p| m | 1 << p);
            return fill_gfni_word_mat(weights, mat);
        }
        *self = Self::new(weights);
    }

    /// Construct the AVX2+GFNI variant explicitly (for parity tests on AVX-512 hosts).
    #[cfg(all(test, target_arch = "x86_64"))]
    fn new_avx2_gfni(weights: &[E; 64]) -> Option<Self> {
        if !crate::clmul::has_avx2_gfni() {
            return None;
        }
        let mut nonzero_bytes = 0u8;
        for p in 0..8 {
            if weights[8 * p..8 * p + 8].iter().any(|&w| w != E::ZERO) {
                nonzero_bytes |= 1u8 << p;
            }
        }
        Some(Self { inner: WordBitMapInner::Avx2Gfni(build_gfni_word_mat(weights, nonzero_bytes)) })
    }

    /// Construct the portable byte-table variant explicitly (for parity tests).
    #[cfg(test)]
    fn new_portable(weights: &[E; 64]) -> Self {
        let mut nonzero_bytes = 0u8;
        for p in 0..8 {
            if weights[8 * p..8 * p + 8].iter().any(|&w| w != E::ZERO) {
                nonzero_bytes |= 1u8 << p;
            }
        }
        let (tab, nonzero_bytes) = build_table_word_map(weights, nonzero_bytes);
        Self { inner: WordBitMapInner::Table { tab, nonzero_bytes } }
    }

    /// Evaluate on a single packed `u64` word.
    #[inline(always)]
    pub fn eval(&self, word: u64) -> E {
        match &self.inner {
            #[cfg(target_arch = "x86_64")]
            WordBitMapInner::Gfni(mat) => {
                // SAFETY: `Gfni` variant is only constructed when `has_avx512_gfni_vbmi()` holds.
                unsafe { eval_gfni_one(mat, word) }
            }
            #[cfg(target_arch = "x86_64")]
            WordBitMapInner::Avx2Gfni(mat) => {
                // SAFETY: `Avx2Gfni` variant is only constructed when `has_avx2_gfni()` holds.
                unsafe { eval_avx2_gfni_one(mat, word) }
            }
            WordBitMapInner::Table { tab, nonzero_bytes } => eval_table_one(tab, *nonzero_bytes, word),
        }
    }

    /// Evaluate on 8 packed `u64` words simultaneously.
    #[inline(always)]
    pub fn eval8(&self, words: &[u64; 8]) -> [E; 8] {
        match &self.inner {
            #[cfg(target_arch = "x86_64")]
            WordBitMapInner::Gfni(mat) => {
                // SAFETY: `Gfni` variant is only constructed when `has_avx512_gfni_vbmi()` holds.
                unsafe { eval_gfni_8(mat, words) }
            }
            #[cfg(target_arch = "x86_64")]
            WordBitMapInner::Avx2Gfni(mat) => {
                // SAFETY: `Avx2Gfni` variant is only constructed when `has_avx2_gfni()` holds.
                unsafe { eval_avx2_gfni_8(mat, words) }
            }
            WordBitMapInner::Table { tab, nonzero_bytes } => {
                core::array::from_fn(|k| eval_table_one(tab, *nonzero_bytes, words[k]))
            }
        }
    }

    /// Evaluate two `WordBitMap`s simultaneously on the same 8 packed words (single input transpose).
    #[inline(always)]
    pub fn eval8_pair(m0: &Self, m1: &Self, words: &[u64; 8]) -> ([E; 8], [E; 8]) {
        match (&m0.inner, &m1.inner) {
            #[cfg(target_arch = "x86_64")]
            (WordBitMapInner::Gfni(a), WordBitMapInner::Gfni(b)) => {
                // SAFETY: both variants require `has_avx512_gfni_vbmi()`.
                unsafe { eval_gfni_8_pair(a, b, words) }
            }
            #[cfg(target_arch = "x86_64")]
            (WordBitMapInner::Avx2Gfni(a), WordBitMapInner::Avx2Gfni(b)) => {
                // SAFETY: both variants require `has_avx2_gfni()`.
                unsafe { eval_avx2_gfni_8_pair(a, b, words) }
            }
            _ => (m0.eval8(words), m1.eval8(words)),
        }
    }

    /// Evaluate three `WordBitMap`s simultaneously on the same 8 packed words (single input transpose).
    #[inline(always)]
    pub fn eval8_triple(
        m0: &Self,
        m1: &Self,
        m2: &Self,
        words: &[u64; 8],
    ) -> ([E; 8], [E; 8], [E; 8]) {
        match (&m0.inner, &m1.inner, &m2.inner) {
            #[cfg(target_arch = "x86_64")]
            (WordBitMapInner::Gfni(a), WordBitMapInner::Gfni(b), WordBitMapInner::Gfni(c)) => {
                // SAFETY: all three variants require `has_avx512_gfni_vbmi()`.
                unsafe { eval_gfni_8_triple(a, b, c, words) }
            }
            #[cfg(target_arch = "x86_64")]
            (WordBitMapInner::Avx2Gfni(a), WordBitMapInner::Avx2Gfni(b), WordBitMapInner::Avx2Gfni(c)) => {
                // SAFETY: all three variants require `has_avx2_gfni()`.
                unsafe { eval_avx2_gfni_8_triple(a, b, c, words) }
            }
            _ => (m0.eval8(words), m1.eval8(words), m2.eval8(words)),
        }
    }
}

/// Sums of bit columns under weights: running sums `sums[t] += map(planes[t])` for each group of 64
/// rows added, plane `t` one bit of each of the group's rows (64 planes: their words transposed,
/// [`transpose64`]) and `map` the rows' weights.
///
/// With AVX-512 and GFNI the sums stay in the byte order the matrix products leave them in and are
/// put in order once, in [`Self::finish`], instead of once per group and eight sums.
pub struct BitSums<E = BinExt> {
    sums: Vec<E>,
    /// The sums were handed out: the next addition starts from zero.
    taken: bool,
    #[cfg(target_arch = "x86_64")]
    raw: Vec<RawSums>,
}

/// Eight sums, `[limb]`: byte `8 j + k` is byte `j` of word `limb` of sum `k`.
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy)]
#[repr(align(64))]
struct RawSums([[u64; 8]; 5]);

impl<E: ChallengeField> BitSums<E> {
    /// `n` sums, a multiple of eight.
    pub fn new(n: usize) -> Self {
        assert!(n.is_multiple_of(8), "sums by eights");
        Self {
            sums: vec![E::ZERO; n],
            taken: false,
            #[cfg(target_arch = "x86_64")]
            raw: vec![RawSums([[0; 8]; 5]); n / 8],
        }
    }

    /// `sums[t] += map(planes[t])`.
    #[inline]
    pub fn add(&mut self, map: &WordBitMap<E>, planes: &[u64]) {
        self.add_at(0, map, planes);
    }

    /// `sums[at + t] += map(planes[t])`, `at` and the number of planes multiples of eight.
    #[inline]
    pub fn add_at(&mut self, at: usize, map: &WordBitMap<E>, planes: &[u64]) {
        let to = at..at + planes.len();
        assert!(at.is_multiple_of(8) && planes.len().is_multiple_of(8) && to.end <= self.sums.len(), "planes by eights inside the sums");
        #[cfg(target_arch = "x86_64")]
        if let WordBitMapInner::Gfni(mat) = &map.inner {
            // SAFETY: the `Gfni` variant is only constructed when `has_avx512_gfni_vbmi()` holds.
            return unsafe { add_bit_sums_gfni(mat, planes, E::WORDS, &mut self.raw[to.start / 8..to.end / 8]) };
        }
        if core::mem::take(&mut self.taken) {
            self.sums.fill(E::ZERO);
        }
        for (dst, words) in self.sums[to].as_chunks_mut::<8>().0.iter_mut().zip(planes.as_chunks::<8>().0) {
            if words.iter().any(|&w| w != 0) {
                for (d, v) in dst.iter_mut().zip(map.eval8(words)) {
                    *d ^= v;
                }
            }
        }
    }

    /// Add the sums of `other`, which has as many.
    pub fn absorb(&mut self, other: &Self) {
        assert_eq!(self.sums.len(), other.sums.len(), "as many sums");
        if core::mem::take(&mut self.taken) {
            self.sums.fill(E::ZERO);
        }
        if !other.taken {
            self.sums.iter_mut().zip(&other.sums).for_each(|(x, &y)| *x ^= y);
        }
        #[cfg(target_arch = "x86_64")]
        for (x, y) in self.raw.iter_mut().zip(&other.raw) {
            x.0.as_flattened_mut().iter_mut().zip(y.0.as_flattened()).for_each(|(x, &y)| *x ^= y);
        }
    }

    /// The sums, which start again from zero with the next [`Self::add`].
    pub fn take(&mut self) -> &[E] {
        #[cfg(target_arch = "x86_64")]
        if crate::clmul::has_avx512_gfni_vbmi() {
            for (dst, raw) in self.sums.as_chunks_mut::<8>().0.iter_mut().zip(&mut self.raw) {
                for (limb, bytes) in raw.0.iter().enumerate().take(E::WORDS) {
                    // SAFETY: the features are present.
                    let words = unsafe { transpose_bytes(bytes) };
                    for (d, w) in dst.iter_mut().zip(words) {
                        d.words_mut()[limb].0 = w;
                    }
                }
                *raw = RawSums([[0; 8]; 5]);
            }
        }
        self.taken = true;
        &self.sums
    }
}

/// Byte `j` of word `k` of the result is byte `k` of word `j`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vbmi")]
unsafe fn transpose_bytes(x: &[u64; 8]) -> [u64; 8] {
    use core::arch::x86_64::*;
    let mut out = [0u64; 8];
    // SAFETY: the table is 64-byte aligned; `x` and `out` are 64 bytes each.
    unsafe {
        let tidx = _mm512_load_si512(TRANSPOSE_8X8_BYTES.0.as_ptr().cast());
        _mm512_storeu_si512(out.as_mut_ptr().cast(), _mm512_permutexvar_epi8(tidx, _mm512_loadu_si512(x.as_ptr().cast())));
    }
    out
}

/// [`BitSums::add`] on the raw sums, `limbs` words an element.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,avx512vbmi,gfni")]
unsafe fn add_bit_sums_gfni(mat: &GfniWordMat, planes: &[u64], limbs: usize, raw: &mut [RawSums]) {
    use core::arch::x86_64::*;
    // SAFETY: the tables and `raw` are 64-byte aligned, every load and store is one whole row.
    unsafe {
        let tidx = _mm512_load_si512(TRANSPOSE_8X8_BYTES.0.as_ptr().cast());
        for (words, sums) in planes.as_chunks::<8>().0.iter().zip(raw) {
            let wv = _mm512_loadu_si512(words.as_ptr().cast());
            if _mm512_test_epi64_mask(wv, wv) == 0 {
                continue;
            }
            // Qword `p`: byte `p` of each of the eight planes.
            let bytes = _mm512_permutexvar_epi8(tidx, wv);
            let mut acc: [__m512i; 5] = core::array::from_fn(|l| _mm512_load_si512(sums.0[l].as_ptr().cast()));
            for p in 0..8usize {
                if (mat.nonzero_bytes >> p) & 1 == 0 {
                    continue;
                }
                let vp = _mm512_permutexvar_epi64(_mm512_set1_epi64(p as i64), bytes);
                for (a, m) in acc.iter_mut().zip(&mat.mats[p]).take(limbs) {
                    *a = _mm512_xor_si512(*a, _mm512_gf2p8affine_epi64_epi8::<0>(vp, _mm512_load_si512(m.as_ptr().cast())));
                }
            }
            for (a, s) in acc.iter().zip(&mut sums.0) {
                _mm512_store_si512(s.as_mut_ptr().cast(), *a);
            }
        }
    }
}

/// `sums[t] += map(planes[t])` for `map` of `weights`, which is used for these planes alone: a table of the sums of each four
/// weights. The tables of [`WordBitMap`], of each eight, are 2,048 elements for 512 reads of them here, and these 256 for 1,024.
fn add_bit_sums_once<E: ChallengeField>(sums: &mut [E; 64], weights: &[E; 64], planes: &[u64; 64]) {
    for (at, four) in weights.as_chunks::<4>().0.iter().enumerate() {
        let mut table = [E::ZERO; 16];
        for i in 1..16usize {
            table[i] = table[i & (i - 1)] ^ four[i.trailing_zeros() as usize];
        }
        for (s, plane) in sums.iter_mut().zip(planes) {
            *s ^= table[(plane >> (4 * at)) as usize & 15];
        }
    }
}

/// `sums[t] = sum_k value(k) bit_t(word(k))` over `k < n`: the entries in groups of 64, a group's
/// values as one [`WordBitMap`] where that is a matrix (GFNI) and else by [`add_bit_sums_once`], its words transposed once. `values(at, out)` writes the values of
/// the entries from `at` on.
pub fn bit_column_sums<E: ChallengeField>(n: usize, values: impl Fn(usize, &mut [E]), word: impl Fn(usize) -> u64) -> [E; 64] {
    #[cfg(target_arch = "x86_64")]
    let matrices = crate::clmul::has_avx512_gfni_vbmi() || crate::clmul::has_avx2_gfni();
    #[cfg(not(target_arch = "x86_64"))]
    let matrices = false;
    let mut once = [E::ZERO; 64];
    let mut sums = BitSums::new(64);
    let mut map: Option<WordBitMap<E>> = None;
    let mut at = 0;
    while at < n {
        let len = (n - at).min(64);
        let mut planes = [0u64; 64];
        planes.iter_mut().take(len).enumerate().for_each(|(k, p)| *p = word(at + k));
        if planes.iter().any(|&w| w != 0) {
            let mut weights = [E::ZERO; 64];
            values(at, &mut weights[..len]);
            transpose64(&mut planes);
            if matrices {
                match &mut map {
                    Some(map) => map.set(&weights),
                    None => map = Some(WordBitMap::new(&weights)),
                }
                sums.add(map.as_ref().expect("a map"), &planes);
            } else {
                add_bit_sums_once(&mut once, &weights, &planes);
            }
        }
        at += len;
    }
    if matrices { sums.take().try_into().expect("64 sums") } else { once }
}

/// Project a short block of packed words onto its 64 bit lanes. A public
/// zero weight skips the whole word. No extension-valued bit table is built.
/// See `Dsig.Spine.Char2SplitEqSvo.packed_lane`.
pub fn packed_lanes<E: ChallengeField>(words: &[u64], weights: &[E]) -> [E; 64] {
    assert_eq!(words.len(), weights.len());
    let mut lanes = [E::ZERO; 64];
    for (&w, &e) in words.iter().zip(weights) {
        if e != E::ZERO {
            for (i, x) in lanes.iter_mut().enumerate() {
                *x ^= if (w >> i) & 1 != 0 { e } else { E::ZERO };
            }
        }
    }
    lanes
}

/// Fold variable 0 of a `GF2_64` table into `E` at `r`.
pub fn fold_gf64<E: ChallengeField>(v: &[GF2_64], r: E) -> Vec<E> {
    let half = v.len() / 2;
    let mut out = vec![E::ZERO; half];
    par::for_each_chunk_mut(&mut out, 1 << 13, |off, chunk| {
        fold_gf64_slice(&v[2 * off..2 * (off + chunk.len())], r, chunk);
    });
    out
}

/// Multilinear extension of a `GF2_64` table at `point`.
pub fn mle_eval_gf64<E: ChallengeField>(v: &[GF2_64], point: &[E]) -> E {
    assert_eq!(v.len(), 1 << point.len());
    if point.is_empty() {
        return E::from_gf64(v[0]);
    }
    let mut cur = fold_gf64(v, point[0]);
    for &r in &point[1..] {
        cur = fold(&cur, r);
    }
    cur[0]
}

/// Multilinear extension of a packed `F_2` bit-table (`words` holds `2^point.len()` bits packed
/// little-endian 64 bits per `u64`; for `point.len() < 6`, bits `0 .. (1 << point.len())` of
/// `words[0]` are used).
pub fn mle_eval_bits<E: ChallengeField>(words: &[u64], point: &[E]) -> E {
    let n = point.len();
    if n <= 6 {
        let eq = eq_table(point);
        let w = words[0];
        return (0..1usize << n)
            .filter(|&i| (w >> i) & 1 == 1)
            .fold(E::ZERO, |acc, i| acc ^ eq[i]);
    }
    assert_eq!(words.len(), 1 << (n - 6));
    let eq_lo = eq_table(&point[..6]);
    let eq_lo_arr: &[E; 64] = eq_lo.as_slice().try_into().expect("64 entries");
    let map = WordBitMap::new(eq_lo_arr);
    let eq_hi = eq_table(&point[6..]);
    const CHUNK: usize = 64;
    let blocks = words.len().div_ceil(CHUNK);
    par::fold_range(
        blocks,
        32,
        || E::ZERO,
        |acc, blk| {
            let lo = blk * CHUNK;
            let hi = (lo + CHUNK).min(words.len());
            let mut w_buf = [0u64; 8];
            let mut s_buf = [E::ZERO; CHUNK];
            let mut e_buf = [E::ZERO; CHUNK];
            let mut count = 0usize;
            let mut w_len = 0usize;
            for idx in lo..hi {
                let w = words[idx];
                if w == 0 {
                    continue;
                }
                w_buf[w_len] = w;
                e_buf[count + w_len] = eq_hi[idx];
                w_len += 1;
                if w_len == 8 {
                    let vals = map.eval8(&w_buf);
                    s_buf[count..count + 8].copy_from_slice(&vals);
                    count += 8;
                    w_len = 0;
                }
            }
            if w_len > 0 {
                for k in w_len..8 {
                    w_buf[k] = 0;
                }
                let vals = map.eval8(&w_buf);
                s_buf[count..count + w_len].copy_from_slice(&vals[..w_len]);
                count += w_len;
            }
            if count == 0 { acc } else { acc ^ dot(&s_buf[..count], &e_buf[..count]) }
        },
        |a, b| a ^ b,
    )
}

fn for_each_block_mut<T: Send>(data: &mut [T], block: usize, min_len: usize, f: impl Fn(&mut [T]) + Sync) {
    par::for_each_aligned_chunk_mut(data, block, min_len.div_ceil(block).max(1), |_, part| f(part));
}

/// The Möbius layers of `values` (a power-of-two length) whose half is `from_half` or more:
/// `values[j + half] ^= values[j]` in each block of `2 half`, `half = from_half, 2 from_half, ..`.
/// With `from_half = 1` the whole transform of a block in cache; with `from_half = 2^b` the layers
/// of the index bits from `b` up, which act on rows of `2^b` words as on single words.
pub fn mobius_layers(values: &mut [GF2_64], from_half: usize) {
    let mut half = from_half;
    while half < values.len() {
        for pair in values.chunks_exact_mut(half << 1) {
            let (lo, hi) = pair.split_at_mut(half);
            for (a, b) in lo.iter().zip(hi.iter_mut()) {
                *b ^= *a;
            }
        }
        half <<= 1;
    }
}

/// In-place binary Möbius (= zeta) transform over `{0, 1}^k`: pure `u64` XORs. The layers inside
/// blocks of `2^13` words run block by block, one pass over memory; the rest act on the columns of the
/// `(n / 2^13) x 2^13` matrix of blocks, up to eight layers a pass: `64` columns of the `2^8` rows
/// those layers mix are copied out (`128 KiB`; in place, rows a power of two apart evict each other),
/// transformed and put back.
pub fn mobius_gf64(values: &mut [GF2_64]) {
    const C: usize = 1 << 13;
    const W: usize = 64;
    const LAYERS: usize = 8;
    let n = values.len();
    assert!(n.is_power_of_two());
    let c = n.min(C);
    par::for_each_aligned_chunk_mut(values, c, 1, |_, part| part.chunks_exact_mut(c).for_each(|blk| mobius_layers(blk, 1)));
    dsig_field::traffic::pass::<GF2_64>(n, 1, 1);
    let row_vars = (n / c).trailing_zeros() as usize;
    let out = dsig_field::tile::Out::new(values);
    let mut done = 0usize;
    while done < row_vars {
        let g = (row_vars - done).min(LAYERS);
        let groups = (n / c) >> g;
        let tiles = groups * (c / W);
        let workers = par::threads().min(tiles);
        dsig_field::traffic::pass::<GF2_64>(n, 1, 1);
        par::for_each_worker(workers, |w| {
            let mut cols = vec![GF2_64::ZERO; W << g];
            for tile in w * tiles / workers..(w + 1) * tiles / workers {
                let (group, j0) = (tile / (c / W), tile % (c / W) * W);
                // The group's rows: `g` bits from bit `done` of the row index up.
                let first = (group >> done << (done + g)) | (group & ((1 << done) - 1));
                let at = |k: usize| (first | (k << done)) * c + j0;
                for (k, col) in cols.chunks_exact_mut(W).enumerate() {
                    // SAFETY: tile `(group, j0)` alone reads and writes these words of its rows.
                    col.copy_from_slice(unsafe { out.range(at(k), W) });
                }
                mobius_layers(&mut cols, W);
                for (k, col) in cols.chunks_exact(W).enumerate() {
                    // SAFETY: as above.
                    unsafe { out.range(at(k), W) }.copy_from_slice(col);
                }
            }
        });
        done += g;
    }
}

/// In-place binary Möbius / XOR transform over `{0, 1}^k` for `E` (involution over `GF(2)`),
/// parallelized across worker threads.
pub fn xor_transform_ext<E: ChallengeField>(values: &mut [E]) {
    let n = values.len();
    assert!(n.is_power_of_two());
    let mut half = 1;
    while half < n {
        let step = half << 1;
        for_each_block_mut(values, step, 1 << 12, |chunk| {
            for blk in chunk.chunks_exact_mut(step) {
                let (lo, hi) = blk.split_at_mut(half);
                for (a, b) in lo.iter().zip(hi.iter_mut()) {
                    *b ^= *a;
                }
            }
        });
        half = step;
    }
}

/// Streaming factored representation of `eq(point, ·)` over `{0, 1}^k` using at most `80 KiB`
/// (`<= 2^10` low + `<= 2^10` mid `E` entries) regardless of `k`.
///
/// Any hypercube index `idx = (block << lo_vars) | low` satisfies
/// `eq(point, idx) = eq_lo[low] * block_scale(block)`, allowing parallel chunked evaluation and
/// accumulation without ever allocating a `2^k` `eq_table`.
#[derive(Clone)]
pub struct StreamingEq<E = BinExt> {
    lo_vars: usize,
    mid_vars: usize,
    eq_lo: Vec<E>,
    eq_mid: Vec<E>,
    top: Vec<E>,
    monomial: bool,
}

/// The monomial table `z^c = prod_{i in c} z_i` over `c in {0, 1}^k`: the dual of `eq(z, .)` under the
/// Möbius transform, `sum_{y >= c} eq(z, y) = z^c`.
pub fn monomial_table<E: ChallengeField>(point: &[E]) -> Vec<E> {
    let mut table = vec![E::ZERO; 1 << point.len()];
    table[0] = E::ONE;
    for (i, &z) in point.iter().enumerate() {
        let (lo, hi) = table[..2 << i].split_at_mut(1 << i);
        for (h, &l) in hi.iter_mut().zip(lo.iter()) {
            *h = l * z;
        }
    }
    table
}

impl<E: ChallengeField> StreamingEq<E> {
    pub fn new(point: &[E]) -> Self {
        let lo_vars = point.len().min(10);
        let mid_vars = (point.len() - lo_vars).min(10);
        let eq_lo = eq_table(&point[..lo_vars]);
        let eq_mid = eq_table(&point[lo_vars..lo_vars + mid_vars]);
        let top = point[lo_vars + mid_vars..].to_vec();
        Self { lo_vars, mid_vars, eq_lo, eq_mid, top, monomial: false }
    }

    /// The same streaming form of the monomial table `z^c` ([`monomial_table`]) in place of
    /// `eq(z, .)`.
    pub fn new_monomial(point: &[E]) -> Self {
        let lo_vars = point.len().min(10);
        let mid_vars = (point.len() - lo_vars).min(10);
        let eq_lo = monomial_table(&point[..lo_vars]);
        let eq_mid = monomial_table(&point[lo_vars..lo_vars + mid_vars]);
        let top = point[lo_vars + mid_vars..].to_vec();
        Self { lo_vars, mid_vars, eq_lo, eq_mid, top, monomial: true }
    }

    fn top_factor(&self, idx: usize) -> E {
        if self.monomial {
            self.top.iter().enumerate().filter(|(i, _)| (idx >> i) & 1 == 1).fold(E::ONE, |acc, (_, &z)| acc * z)
        } else {
            eq_at_index(&self.top, idx)
        }
    }

    #[inline(always)]
    pub fn lo_vars(&self) -> usize {
        self.lo_vars
    }

    #[inline(always)]
    pub fn lo_len(&self) -> usize {
        self.eq_lo.len()
    }

    #[inline(always)]
    pub fn lo_table(&self) -> &[E] {
        &self.eq_lo
    }

    #[inline(always)]
    pub fn total_len(&self) -> usize {
        1usize << (self.lo_vars + self.mid_vars + self.top.len())
    }

    /// High factor `eq(point[lo_vars..], block_idx)` (or its monomial) for `block_idx = idx >> lo_vars`.
    #[inline(always)]
    pub fn block_scale(&self, block_idx: usize) -> E {
        if self.top.is_empty() {
            self.eq_mid[block_idx]
        } else {
            let mid_mask = (1usize << self.mid_vars) - 1;
            self.eq_mid[block_idx & mid_mask] * self.top_factor(block_idx >> self.mid_vars)
        }
    }

    /// Evaluate `eq(point, idx)` in `O(1)` for `point.len() <= 20` (and `O(point.len() - 20)` above).
    #[inline(always)]
    pub fn eval_at(&self, idx: usize) -> E {
        let lo_mask = self.eq_lo.len() - 1;
        self.eq_lo[idx & lo_mask] * self.block_scale(idx >> self.lo_vars)
    }

    /// Parallel accumulation `dst[i] ^= scale * eq(point, i)` over `dst.len() == 2^point.len()`.
    pub fn accumulate_scaled(&self, dst: &mut [E], scale: E) {
        assert_eq!(dst.len(), self.total_len());
        if scale == E::ZERO {
            return;
        }
        let lo_len = self.eq_lo.len();
        let lo_vars = self.lo_vars;
        par::for_each_aligned_chunk_mut(dst, lo_len, 4, |start, chunk| {
            for (sub_idx, sub) in chunk.chunks_exact_mut(lo_len).enumerate() {
                let blk = (start >> lo_vars) + sub_idx;
                let s = scale * self.block_scale(blk);
                if s == E::ZERO {
                    continue;
                }
                mul_add_slice(s, &self.eq_lo, sub);
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::Field;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn streaming_monomial_matches_the_mobius_dual_of_eq() {
        let mut rng = SplitMix64::new(808);
        for k in [0usize, 1, 5, 10, 11, 14] {
            let pt: Vec<BinExt> = (0..k).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            let mono = StreamingEq::new_monomial(&pt);
            let mut dual = if k <= 11 { eq_table(&pt) } else { Vec::new() };
            // `sum_{y >= c} eq(z, y)`: the transpose of the Möbius transform, `lo ^= hi` per layer.
            let mut half = 1;
            while half < dual.len() {
                for blk in dual.chunks_exact_mut(half << 1) {
                    let (lo, hi) = blk.split_at_mut(half);
                    lo.iter_mut().zip(hi.iter()).for_each(|(l, h)| *l ^= *h);
                }
                half <<= 1;
            }
            let table = monomial_table(&pt);
            for i in (0..1usize << k).step_by(if k > 11 { 997 } else { 1 }) {
                assert_eq!(mono.eval_at(i), table[i], "k={k} i={i}");
                if k <= 11 {
                    assert_eq!(table[i], dual[i], "k={k} i={i}");
                }
            }
        }
    }

    #[test]
    fn streaming_eq_matches_full_eq_table_across_widths() {
        let mut rng = SplitMix64::new(707);
        for k in [0usize, 1, 5, 10, 11, 14] {
            let pt: Vec<BinExt> = (0..k).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            let scale = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
            let full = eq_table(&pt);
            let stream = StreamingEq::new(&pt);
            for (i, &want) in full.iter().enumerate() {
                assert_eq!(stream.eval_at(i), want, "eval_at mismatch at k={k}, i={i}");
            }
            let mut acc = vec![BinExt::ONE; 1 << k];
            stream.accumulate_scaled(&mut acc, scale);
            for (i, &want) in full.iter().enumerate() {
                assert_eq!(acc[i], BinExt::ONE ^ (scale * want), "accumulate mismatch at k={k}, i={i}");
            }
        }
        // Verify top-tier (> 20 vars) spot checks without allocating a 2^23 table.
        let pt23: Vec<BinExt> = (0..23).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let stream23 = StreamingEq::new(&pt23);
        for idx in [0usize, 1, 1023, 1024, (1 << 20) + 77, (1 << 23) - 1] {
            assert_eq!(stream23.eval_at(idx), eq_at_index(&pt23, idx));
        }
    }

    #[test]
    fn eq_eval_in_char2_and_mle_bits_match_direct_sum() {
        let mut rng = SplitMix64::new(505);
        let p1: Vec<BinExt> = (0..10).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let p2: Vec<BinExt> = (0..10).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        assert_eq!(eq_eval(&p1, &p2), mle_eval(&eq_table(&p1), &p2));

        let words: Vec<u64> = (0..16).map(|_| rng.next_u64()).collect();
        let full_eq = eq_table(&p1);
        let direct = (0..1024)
            .filter(|&i| (words[i / 64] >> (i % 64)) & 1 == 1)
            .fold(BinExt::ZERO, |acc, i| acc ^ full_eq[i]);
        assert_eq!(mle_eval_bits(&words, &p1), direct);

        // Generic Lagrange interpolation over characteristic-2 `BinExt` domain nodes.
        let coeffs: Vec<BinExt> = (0..6).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let evals: Vec<BinExt> = (0..6).map(|i| horner(&coeffs, BinExt::domain_node(i))).collect();
        let r = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        assert_eq!(interpolate_at(&evals, r), horner(&coeffs, r));
        assert_eq!(interpolate_coeffs(&evals), coeffs);

        // Self-inverse property of binary Möbius transform.
        let orig: Vec<GF2_64> = (0..256).map(|_| GF2_64(rng.next_u64())).collect();
        let mut cur = orig.clone();
        mobius_gf64(&mut cur);
        mobius_gf64(&mut cur);
        assert_eq!(cur, orig);

        // The transform by passes is the transform: `out[i] = sum_{j subset of i} v[j]`, below its
        // `2^13`-word block and with one pass and two above it.
        for k in [0usize, 5, 13, 15, 22, 23] {
            let v: Vec<GF2_64> = (0..1usize << k).map(|_| GF2_64(rng.next_u64())).collect();
            let mut got = v.clone();
            mobius_gf64(&mut got);
            let mut want = v.clone();
            for bit in 0..k {
                for i in 0..want.len() {
                    if i >> bit & 1 == 1 {
                        want[i] = want[i] + want[i ^ (1 << bit)];
                    }
                }
            }
            assert_eq!(got, want, "2^{k}");
        }
    }

    /// The dispatched transpose is the portable one.
    #[test]
    fn transpose64_matches_the_portable_transpose() {
        let mut rng = SplitMix64::new(0x7A64);
        for round in 0..64 {
            let mut m: [u64; 64] = core::array::from_fn(|_| rng.next_u64());
            if round == 0 {
                m = core::array::from_fn(|r| 1u64 << r);
            }
            let (mut x, mut y) = (m, m);
            transpose64(&mut x);
            transpose64_portable(&mut y);
            assert_eq!(x, y, "round {round}");
            for r in 0..64 {
                for c in 0..64 {
                    assert_eq!((x[c] >> r) & 1, (m[r] >> c) & 1);
                }
            }
        }
    }

    /// The sums of bit columns against their definition, at both fields, for lengths that end
    /// inside a group, words with zero halves and zero values.
    #[test]
    fn bit_column_sums_are_their_definition() {
        fn check<E: ChallengeField>(rng: &mut SplitMix64) {
            for n in [0usize, 1, 63, 64, 65, 300] {
                for mask in [u64::MAX, 0xFFFF_FFFF, 0, 0xFF00_0000_0000_0001] {
                    let words: Vec<u64> = (0..n).map(|_| rng.next_u64() & mask).collect();
                    let values: Vec<E> = (0..n)
                        .map(|k| if k % 7 == 3 { E::ZERO } else { E::from_words(&(0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect::<Vec<_>>()) })
                        .collect();
                    let mut want = [E::ZERO; 64];
                    for (&w, &v) in words.iter().zip(&values) {
                        want.iter_mut().enumerate().filter(|(t, _)| w >> t & 1 == 1).for_each(|(_, x)| *x ^= v);
                    }
// In two halves, one added to the other, twice from the same sums.
                    let (mut x, mut y) = (BitSums::new(72), BitSums::new(72));
                    for _ in 0..2 {
                        for (at, (ws, vs)) in words.chunks(64).zip(values.chunks(64)).enumerate() {
                            let (mut planes, mut weights) = ([0u64; 64], [E::ZERO; 64]);
                            planes[..ws.len()].copy_from_slice(ws);
                            weights[..vs.len()].copy_from_slice(vs);
                            transpose64(&mut planes);
                            let into = if at % 2 == 0 { &mut x } else { &mut y };
                            into.add_at(8, &WordBitMap::new(&weights), &planes);
                        }
                        x.absorb(&y);
                        assert!(x.take()[8..] == want, "absorbed: n {n} mask {mask:x}");
                        y.take();
                    }
                                        assert!(bit_column_sums(n, |at, out: &mut [E]| out.copy_from_slice(&values[at..at + out.len()]), |k| words[k]) == want, "n {n} mask {mask:x}");
                    let mut once = [E::ZERO; 64];
                    for (ws, vs) in words.chunks(64).zip(values.chunks(64)) {
                        let (mut planes, mut weights) = ([0u64; 64], [E::ZERO; 64]);
                        planes[..ws.len()].copy_from_slice(ws);
                        weights[..vs.len()].copy_from_slice(vs);
                        transpose64(&mut planes);
                        add_bit_sums_once(&mut once, &weights, &planes);
                    }
                    assert!(once == want, "by fours: n {n} mask {mask:x}");
                }
            }
        }
        let mut rng = SplitMix64::new(0xB175);
        check::<BinExt>(&mut rng);
        check::<crate::ext::BinExt192>(&mut rng);
    }

    #[test]
    fn word_bitmap_simd_matches_portable_and_direct() {
        let mut rng = SplitMix64::new(0x6F11_CAFE);
        let dense: [BinExt; 64] =
            core::array::from_fn(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))));
        let mut sparse = [BinExt::ZERO; 64];
        sparse[13] = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        sparse[57] = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        let zero = [BinExt::ZERO; 64];

        let m_dense = WordBitMap::new(&dense);
        let p_dense = WordBitMap::new_portable(&dense);
        let m_sparse = WordBitMap::new(&sparse);
        let p_sparse = WordBitMap::new_portable(&sparse);
        let m_zero = WordBitMap::new(&zero);
        let p_zero = WordBitMap::new_portable(&zero);

        let edges = [0u64, 1, 1 << 7, 1 << 63, u64::MAX, 0x00FF_0000_0000_00AA, 0x1234_5678_9ABC_DEF0, 0xDEAD_BEEF];
        for (m, p, wts) in [(&m_dense, &p_dense, &dense), (&m_sparse, &p_sparse, &sparse), (&m_zero, &p_zero, &zero)] {
            for &w in &edges {
                let direct = (0..64)
                    .filter(|&b| (w >> b) & 1 == 1)
                    .fold(BinExt::ZERO, |acc, b| acc ^ wts[b]);
                assert_eq!(m.eval(w), direct);
                assert_eq!(p.eval(w), direct);
            }
            assert_eq!(m.eval8(&edges), p.eval8(&edges));
        }
        assert_eq!(WordBitMap::eval8_pair(&m_dense, &m_sparse, &edges), WordBitMap::eval8_pair(&p_dense, &p_sparse, &edges));
        assert_eq!(
            WordBitMap::eval8_triple(&m_dense, &m_sparse, &m_zero, &edges),
            WordBitMap::eval8_triple(&p_dense, &p_sparse, &p_zero, &edges)
        );
        for _ in 0..256 {
            let batch: [u64; 8] = core::array::from_fn(|_| rng.next_u64());
            assert_eq!(m_dense.eval8(&batch), p_dense.eval8(&batch));
            assert_eq!(
                WordBitMap::eval8_triple(&m_dense, &m_sparse, &m_dense, &batch),
                WordBitMap::eval8_triple(&p_dense, &p_sparse, &p_dense, &batch)
            );
            for &w in &batch {
                assert_eq!(m_dense.eval(w), p_dense.eval(w));
            }
        }
        #[cfg(target_arch = "x86_64")]
        if let (Some(a_dense), Some(a_sparse), Some(a_zero)) = (
            WordBitMap::new_avx2_gfni(&dense),
            WordBitMap::new_avx2_gfni(&sparse),
            WordBitMap::new_avx2_gfni(&zero),
        ) {
            for (m, p) in [(&a_dense, &p_dense), (&a_sparse, &p_sparse), (&a_zero, &p_zero)] {
                for &w in &edges {
                    assert_eq!(m.eval(w), p.eval(w));
                }
                assert_eq!(m.eval8(&edges), p.eval8(&edges));
            }
            assert_eq!(
                WordBitMap::eval8_pair(&a_dense, &a_sparse, &edges),
                WordBitMap::eval8_pair(&p_dense, &p_sparse, &edges)
            );
            assert_eq!(
                WordBitMap::eval8_triple(&a_dense, &a_sparse, &a_zero, &edges),
                WordBitMap::eval8_triple(&p_dense, &p_sparse, &p_zero, &edges)
            );
            for _ in 0..256 {
                let batch: [u64; 8] = core::array::from_fn(|_| rng.next_u64());
                assert_eq!(a_dense.eval8(&batch), p_dense.eval8(&batch));
                assert_eq!(
                    WordBitMap::eval8_pair(&a_dense, &a_sparse, &batch),
                    WordBitMap::eval8_pair(&p_dense, &p_sparse, &batch)
                );
                assert_eq!(
                    WordBitMap::eval8_triple(&a_dense, &a_sparse, &a_dense, &batch),
                    WordBitMap::eval8_triple(&p_dense, &p_sparse, &p_dense, &batch)
                );
                for &w in &batch {
                    assert_eq!(a_dense.eval(w), p_dense.eval(w));
                }
            }
        }
    }
}
