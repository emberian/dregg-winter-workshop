//! Same ColMaxNorm7 / 10-bit activation arithmetic as the portable backend.
//! Weight layout from kernel.rs. Specialize scan_fast.rs for two signed
//! digits and ordinary integer output rather than field elements.
use super::*;
use bonsai_model::fast_lm_head::quantize_activations_absmax;
use dark_3pc_core::par::{par_chunks_mut, par_map};
use std::arch::x86_64::*;

#[derive(Clone)]
pub(crate) struct Block {
    pub(crate) scales: [u8; 16],
    planes: [[u64; 2]; 32],
}
pub struct Packed {
    pub(crate) blocks: Vec<Block>,
    pub(crate) scales: Vec<[f32; 16]>,
    name: String,
    k: usize,
}
impl Packed {
    pub fn new(w: &BonsaiPtq1Weight) -> Self {
        assert!(
            is_x86_feature_detected!("avx512f")
                && is_x86_feature_detected!("avx512bw")
                && is_x86_feature_detected!("avx512vnni")
        );
        let k = w.k;
        let kb = k / 128;
        assert!(k % 128 == 0 && k <= 17408 && w.n % 16 == 0);
        assert!(matches!(w.quant, BonsaiWeightQuant::Ptq1_0));
        assert_eq!(w.raw_blocks.len(), w.n * kb * 28);
        let tiles = par_map(w.n / 16, |t| {
            let size = 16 * kb * 28;
            let raw = &w.raw_blocks[t * size..(t + 1) * size];
            let (tr, sc) = bonsai_model::algebraic::decode_ptq1_0_matrix(raw, k, 16).unwrap();
            let mut scales = [0.; 16];
            let mut blocks: Vec<_> = (0..kb)
                .map(|_| Block {
                    scales: [0; 16],
                    planes: [[0; 2]; 32],
                })
                .collect();
            for j in 0..16 {
                let values = &sc[j * kb..(j + 1) * kb];
                let max = values.iter().copied().fold(0f32, f32::max);
                let (step, top) = Q.0.column_step(max).unwrap();
                scales[j] = step;
                for (b, block) in blocks.iter_mut().enumerate() {
                    block.scales[j] = Q.0.quantize_group(values[b], max, step, top) as u8;
                    let start = j * k + b * 128;
                    for (four, [p, m]) in tr[start..start + 128]
                        .chunks_exact(4)
                        .zip(&mut block.planes)
                    {
                        let mut pos = 0u64;
                        let mut neg = 0u64;
                        for (i, &a) in four.iter().enumerate() {
                            pos |= ((a > 0) as u64) << i;
                            neg |= ((a < 0) as u64) << i;
                        }
                        *p |= pos << (4 * j);
                        *m |= neg << (4 * j);
                    }
                }
            }
            (scales, blocks)
        });
        let (scales, blocks): (Vec<_>, Vec<_>) = tiles.into_iter().unzip();
        Self {
            k,
            name: w.name.clone(),
            scales,
            blocks: blocks.concat(),
        }
    }
    pub fn bytes(&self) -> usize {
        self.blocks.len() * std::mem::size_of::<Block>() + self.scales.len() * 64
    }
    pub fn project(&self, w: &BonsaiPtq1Weight, x: &[f32], rows: usize) -> Vec<f32> {
        assert_eq!(
            (&w.name, w.k, w.n),
            (&self.name, self.k, self.scales.len() * 16)
        );
        let qa = quantize_activations_absmax(x, rows, w.k, Q.1).unwrap();
        let mut out = vec![0.; w.n * rows];
        let mut r = 0;
        while r < rows {
            let count = match rows - r {
                1 => 1,
                2..=3 => 2,
                4..=7 => 4,
                _ => 8,
            };
            let inputs = &qa.data[r * w.k..(r + count) * w.k];
            let dest = &mut out[r * w.n..(r + count) * w.n];
            let scales = &qa.act_scales[r..r + count];
            match count {
                1 => self.batch::<1>(inputs, scales, dest),
                2 => self.batch::<2>(inputs, scales, dest),
                4 => self.batch::<4>(inputs, scales, dest),
                _ => self.batch::<8>(inputs, scales, dest),
            }
            r += count;
        }
        out
    }
    fn batch<const R: usize>(&self, x: &[i16], sc: &[f32], dest: &mut [f32]) {
        let mut data = vec![[[0i32; 2]; R]; self.k / 4];
        let mut correction = [0i32; R];
        for (r, row) in x.chunks_exact(self.k).enumerate() {
            for (v, group) in row.chunks_exact(4).zip(&mut data) {
                for (j, &a) in v.iter().enumerate() {
                    correction[r] += 128 * i32::from(a);
                    group[r][0] |= i32::from(a as u8) << (8 * j);
                    group[r][1] |= i32::from(((a + 128) >> 8) as u8) << (8 * j);
                }
            }
        }
        let kb = self.k / 128;
        let mut tiles = vec![[0f32; 16]; R * self.scales.len()];
        par_chunks_mut(&mut tiles, R, |i, out| {
            // SAFETY: feature-checked on start, each block holds 16 scale bytes.
            let sums = unsafe { dot(&self.blocks[i * kb..(i + 1) * kb], &data) };
            for r in 0..R {
                for j in 0..16 {
                    let y = sums[r][j].wrapping_sub(correction[r]);
                    out[r][j] = (y as f64 * sc[r] as f64 * self.scales[i][j] as f64) as f32;
                }
            }
        });
        for (r, row) in dest.chunks_exact_mut(self.scales.len() * 16).enumerate() {
            for (v, tile) in row.chunks_exact_mut(16).zip(tiles.chunks_exact(R)) {
                v.copy_from_slice(&tile[r]);
            }
        }
    }
}

#[target_feature(enable = "avx512f,avx512bw,avx512vnni")]
unsafe fn dot<const R: usize>(blocks: &[Block], data: &[[[i32; 2]; R]]) -> [[i32; 16]; R] {
    let mut acc = [[_mm512_setzero_si512(); 2]; R];
    let bias = _mm512_set1_epi8(-128);
    for (block, chunk) in blocks.iter().zip(data.chunks_exact(32)) {
        let sc = _mm512_mullo_epi32(
            _mm512_cvtepu8_epi32(unsafe { _mm_loadu_si128(block.scales.as_ptr().cast()) }),
            _mm512_set1_epi32(0x01010101),
        );
        let plus = _mm512_add_epi8(bias, sc);
        let minus = _mm512_sub_epi8(bias, sc);
        for (&[p, m], input) in block.planes.iter().zip(chunk) {
            let w = _mm512_mask_mov_epi8(_mm512_mask_mov_epi8(bias, p, plus), m, minus);
            for r in 0..R {
                for d in 0..2 {
                    acc[r][d] = _mm512_dpbusd_epi32(acc[r][d], w, _mm512_set1_epi32(input[r][d]));
                }
            }
        }
    }
    // Signed digits have magnitude <=128 and <=2. Each partial fits i32,
    // but their biased sum can exceed it. SIMD recombines modulo 2^32.
    acc.map(|[lo, hi]| unsafe {
        std::mem::transmute::<__m512i, [i32; 16]>(_mm512_add_epi32(lo, _mm512_slli_epi32::<8>(hi)))
    })
}

#[cfg(test)]
#[test]
fn extreme_dot_and_uneven_rows() {
    use bonsai_model::algebraic::pack_ptq1_0_block;
    // At K=17408 the biased all-positive dot exceeds i32::MAX.
    // Include low-digit sign transitions and negative high digits.
    let k = 17408;
    let mut raw_blocks = Vec::new();
    for j in 0..16 {
        for b in 0..k / 128 {
            let trits = std::array::from_fn(|i| match j {
                0 => 1,
                1 => -1,
                2 => 0,
                _ => ((i + j + b) % 3) as i8 - 1,
            });
            raw_blocks.extend(pack_ptq1_0_block(&trits, 0x3c00));
        }
    }
    let w = BonsaiPtq1Weight {
        name: "overflow".into(),
        k,
        n: 16,
        rotated: true,
        quant: BonsaiWeightQuant::Ptq1_0,
        raw_blocks,
    };
    let p = Packed::new(&w);
    let x: Vec<f32> = (0..15 * k)
        .map(|i| match i / k {
            0 => 511.,
            1 => -511.,
            2 => 0.,
            _ => [
                -511., -385., -384., -129., -128., -127., 127., 128., 129., 383., 384., 511.,
            ][i % 12],
        })
        .collect();
    let expected = w.apply_col_quant_rows(&x, 15, Q.0, Q.1).unwrap();
    let got = p.project(&w, &x, 15);
    assert!(got
        .iter()
        .map(|v| v.to_bits())
        .eq(expected.iter().map(|v| v.to_bits())));
}
