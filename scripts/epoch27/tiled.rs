// SPDX-License-Identifier: AGPL-3.0-or-later
use bonsai_model::hadamard::f16_to_f32;
use std::arch::x86_64::*;
pub fn tiled(f: &mut File, line: &str) -> IntWeight {
    let d: Vec<usize> = line
        .split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect();
    let k = d[0];
    let n = d[2..].iter().step_by(2).sum::<usize>();
    assert!(k % 128 == 0 && n % 64 == 0 && d.len() % 2 == 1);
    let blocks = k / 128;
    let stride = blocks * 28;
    let mut raw = vec![0u8; n * stride];
    let mut cursor = 0;
    for p in d[1..].chunks_exact(2) {
        let end = cursor + p[1] * stride;
        f.seek(SeekFrom::Start(p[0] as u64)).unwrap();
        f.read_exact(&mut raw[cursor..end]).unwrap();
        cursor = end;
    }
    let mut scales: Vec<_> = raw
        .chunks_exact(stride)
        .map(|col| {
            col.chunks_exact(28)
                .map(|b| {
                    let s = f16_to_f32(u16::from_le_bytes([b[26], b[27]]));
                    assert!(s.is_finite() && s >= 0.);
                    s
                })
                .fold(0.0f32, f32::max)
        })
        .collect();
    let mut w = vec![0i8; k * n];
    assert!(is_x86_feature_detected!("avx512bw") && is_x86_feature_detected!("avx512f"));
    let mut norms = vec![[0u64; 3]; n];
    std::thread::scope(|s| {
        let mut handles = vec![];
        let part = blocks.div_ceil(4);
        for (worker, dst) in w.chunks_mut(part * 128 * n).enumerate() {
            let raw = &raw;
            let scales = &scales;
            // SAFETY: runtime feature checks above, disjoint complete 128-row strips.
            handles
                .push(s.spawn(move || unsafe { expand(raw, scales, stride, worker * part, dst) }));
        }
        for handle in handles {
            for (acc, local) in norms.iter_mut().zip(handle.join().unwrap()) {
                acc[0] += local[0];
                acc[1] += local[1];
                acc[2] = acc[2].max(local[2]);
            }
        }
    });
    drop(raw);
    for s in &mut scales {
        *s /= 127.;
    }
    let maximum = |i: usize| norms.iter().map(|item| item[i]).max().unwrap();
    IntWeight {
        name: "registered".into(),
        k,
        n,
        w,
        col_scale: scales,
        lq: 127,
        col_l1_max: maximum(0),
        col_l2sq_max: maximum(1),
        wmax: maximum(2) as u32,
        scale_rel_err_rms: 0.,
    }
}

#[target_feature(enable = "avx512bw,avx512f")]
unsafe fn expand(
    raw: &[u8],
    maxima: &[f32],
    stride: usize,
    first: usize,
    dst: &mut [i8],
) -> Vec<[u64; 3]> {
    let n = maxima.len();
    let mut norms = vec![[0u64; 3]; n];
    let zero = _mm512_setzero_si512();
    for (g, strip) in dst.chunks_exact_mut(128 * n).enumerate() {
        for col in (0..n).step_by(64) {
            // Transpose before expanding the 26 input bytes into 128 trits.
            let mut bs = [[0u8; 64]; 26];
            let mut factors = [0i8; 64];
            for j in 0..64 {
                let start = (col + j) * stride + (first + g) * 28;
                let b = &raw[start..start + 28];
                let s = f16_to_f32(u16::from_le_bytes([b[26], b[27]]));
                let m = maxima[col + j];
                if m > 0. {
                    factors[j] = (f64::from(s) * 127. / f64::from(m)).round() as i8;
                }
                for i in 0..26 {
                    bs[i][j] = b[i];
                }
            }
            let mut counts = zero;
            let pos: __m512i = std::mem::transmute(factors);
            let neg = _mm512_sub_epi8(zero, pos);
            for (start, width, planes, offset) in [(0, 16, 5, 0), (16, 8, 5, 80), (24, 2, 4, 120)] {
                for j in 0..width {
                    let mut v: __m512i = std::mem::transmute(bs[start + j]);
                    for p in 0..planes {
                        // floor((v*3)/256) - 1 is negative for v < 86,
                        // positive for v >= 171. Next digit uses (3*v) mod 256.
                        let lo = _mm512_cmplt_epu8_mask(v, _mm512_set1_epi8(86));
                        let hi = _mm512_cmpge_epu8_mask(v, _mm512_set1_epi8(-85));
                        counts = _mm512_mask_add_epi8(counts, lo | hi, counts, _mm512_set1_epi8(1));
                        let z = _mm512_mask_mov_epi8(_mm512_maskz_mov_epi8(lo, neg), hi, pos);
                        let out = (offset + p * width + j) * n + col;
                        let row: [i8; 64] = std::mem::transmute(z);
                        strip[out..out + 64].copy_from_slice(&row);
                        v = _mm512_add_epi8(v, _mm512_add_epi8(v, v));
                    }
                }
            }
            // At most 128 nonzero trits per group and output column.
            let hits: [u8; 64] = std::mem::transmute(counts);
            for j in 0..64 {
                let q = factors[j] as u64;
                let count = u64::from(hits[j]);
                let acc = &mut norms[col + j];
                acc[0] += count * q;
                acc[1] += count * q * q;
                if count != 0 {
                    acc[2] = acc[2].max(q);
                }
            }
        }
    }
    norms
}
