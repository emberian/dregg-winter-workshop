//! Prepare the row-major matrix and its court columns from the same quantization.
use super::*;

/// Equivalent to transcode + column commitments + ColMaxNorm7 quantization.
/// A zero group is committed as an encoded zero block with integer scale one.
/// This also accepts concatenated GGUF column streams for fused projections.
pub fn ptq1_with_column_roots(
    raw: &[u8],
    k: usize,
    n: usize,
    name: &str,
) -> Result<(IntWeight, Option<Vec<[u8; 32]>>), InferenceError> {
    let q = quantize_ptq1_columns(raw, k, n, ScaleQuantMode::ColMaxNorm7)?;
    let iw = q.to_int_weight(name)?;
    if n % TILE != 0 || q.stats.zero_columns == n {
        return Ok((iw, None));
    }
    let kb = k / TILE;
    let zero = zero_block();
    let roots = raw
        .par_chunks_exact(kb * PTQ1_0_BLOCK_BYTES)
        .zip(q.group_scales.par_chunks_exact(kb))
        .map_init(
            || vec![[0u8; PTQ1_0_BLOCK_BYTES]; kb],
            |scratch, (column, scales)| {
                for ((dst, src), &m) in scratch
                    .iter_mut()
                    .zip(column.chunks_exact(PTQ1_0_BLOCK_BYTES))
                    .zip(scales)
                {
                    dst[..26].copy_from_slice(if m == 0 { &zero } else { &src[..26] });
                    dst[26..].copy_from_slice(&m.max(1).to_le_bytes());
                }
                w_col_root(scratch)
            },
        )
        .collect();
    Ok((iw, Some(roots)))
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "ssse3,popcnt")]
pub(super) unsafe fn expand(q: &QuantizedPtq1Matrix, w: &mut [i8]) -> Option<(u64, u64, u32)> {
    use std::arch::x86_64::*;
    // Public matrices can be manually constructed. Check all slice extents
    // before using vector loads and reject non-ternary lanes to the scalar path.
    if q.n % 16 != 0
        || q.k % 128 != 0
        || q.trits.len() != w.len()
        || q.k.checked_mul(q.n) != Some(w.len())
        || q.group_scales.len() != w.len() / 128
        || q.group_scales.iter().any(|&x| x > 127)
    {
        return None;
    }
    let (mut max1, mut max2, mut maxw) = (0, 0, 0);
    let kb = q.k / 128;
    for c in (0..q.n).step_by(16) {
        let mut l1 = [0u64; 16];
        let mut l2 = [0u64; 16];
        for g in 0..kb {
            let mut rows = [[_mm_setzero_si128(); 16]; 8];
            for x in 0..16 {
                let scale = q.group_scales[(c + x) * kb + g] as u64;
                let mut nz = 0u64;
                for sub in 0..8 {
                    // SAFETY: c..c+16 and 128*g..128*g+128 are in bounds.
                    let v = unsafe {
                        _mm_loadu_si128(
                            q.trits
                                .as_ptr()
                                .add((c + x) * q.k + 128 * g + 16 * sub)
                                .cast(),
                        )
                    };
                    let abs = _mm_abs_epi8(v);
                    if _mm_movemask_epi8(_mm_cmpeq_epi8(abs, _mm_min_epu8(abs, _mm_set1_epi8(1))))
                        != 65535
                    {
                        return None;
                    }
                    nz += _mm_movemask_epi8(_mm_cmpgt_epi8(abs, _mm_setzero_si128())).count_ones()
                        as u64;
                    rows[sub][x] = _mm_sign_epi8(_mm_set1_epi8(scale as i8), v);
                }
                l1[x] += scale * nz;
                l2[x] += scale * scale * nz;
                if nz != 0 {
                    maxw = maxw.max(scale as u32);
                }
            }
            for (sub, r) in rows.iter().enumerate() {
                // Byte, word, dword, qword interleaves transpose the 16x16 tile.
                macro_rules! stage {
                    ($src:expr,$lo:ident,$hi:ident) => {{
                        let mut out = [_mm_setzero_si128(); 16];
                        for i in 0..8 {
                            out[i] = $lo($src[2 * i], $src[2 * i + 1]);
                            out[i + 8] = $hi($src[2 * i], $src[2 * i + 1]);
                        }
                        out
                    }};
                }
                let a = stage!(r, _mm_unpacklo_epi8, _mm_unpackhi_epi8);
                let b = stage!(a, _mm_unpacklo_epi16, _mm_unpackhi_epi16);
                let d = stage!(b, _mm_unpacklo_epi32, _mm_unpackhi_epi32);
                let transposed = stage!(d, _mm_unpacklo_epi64, _mm_unpackhi_epi64);
                for (i, &v) in transposed.iter().enumerate() {
                    let row = 128 * g + 16 * sub + (i.reverse_bits() >> (usize::BITS - 4));
                    // SAFETY: transposed rows are within this block, c+16 <= q.n.
                    unsafe {
                        _mm_storeu_si128(w.as_mut_ptr().add(row * q.n + c).cast(), v);
                    }
                }
            }
        }
        max1 = max1.max(*l1.iter().max().unwrap());
        max2 = max2.max(*l2.iter().max().unwrap());
    }
    Some((max1, max2, maxw))
}

#[cfg(target_arch = "x86_64")]
pub(super) fn decode(
    raw: &[u8],
    k: usize,
    n: usize,
) -> Result<(Vec<i8>, Vec<f32>), InferenceError> {
    use std::arch::x86_64::*;
    if k == 0
        || k % TILE != 0
        || n == 0
        || k.checked_mul(n)
            .is_none_or(|len| len / TILE * 28 != raw.len())
    {
        return Err(bad("invalid PTQ1_0 shape or byte count"));
    }
    let mut trits = vec![0i8; k * n];
    let mut scales = Vec::with_capacity(raw.len() / 28);
    for (i, (b, t)) in raw
        .chunks_exact(28)
        .zip(trits.chunks_exact_mut(128))
        .enumerate()
    {
        let scale = bonsai_model::hadamard::f16_to_f32(u16::from_le_bytes([b[26], b[27]]));
        if !scale.is_finite() || scale < 0.0 {
            return Err(bad(format!(
                "non-finite or negative PTQ1_0 scale {scale} at row {} block {}",
                i / (k / TILE),
                i % (k / TILE)
            )));
        }
        scales.push(scale);
        // SSE2 is baseline on x86-64. ((3*b)>>8)-1 is -1 for b<=85,
        // +1 for b>=171. Wrapping tripling advances a base-three digit.
        // SAFETY: loads span 0..16 and 12..28; stores cover 0..80, 80..120,
        // and 120..128. Each input/output chunk has exactly 28/128 bytes.
        unsafe {
            let mut a = _mm_loadu_si128(b.as_ptr().cast());
            let mut z = _mm_srli_si128::<4>(_mm_loadu_si128(b.as_ptr().add(12).cast()));
            for p in 0..5 {
                let digit = |b| {
                    let v = _mm_xor_si128(b, _mm_set1_epi8(-128));
                    _mm_sub_epi8(
                        _mm_cmpgt_epi8(_mm_set1_epi8(-42), v),
                        _mm_cmpgt_epi8(v, _mm_set1_epi8(42)),
                    )
                };
                _mm_storeu_si128(t.as_mut_ptr().add(p * 16).cast(), digit(a));
                let d = digit(z);
                _mm_storel_epi64(t.as_mut_ptr().add(80 + p * 8).cast(), d);
                if p < 4 {
                    std::ptr::write_unaligned(
                        t.as_mut_ptr().add(120 + p * 2).cast::<i16>(),
                        _mm_extract_epi16::<4>(d) as i16,
                    );
                }
                a = _mm_add_epi8(a, _mm_add_epi8(a, a));
                z = _mm_add_epi8(z, _mm_add_epi8(z, z));
            }
        }
    }
    Ok((trits, scales))
}
