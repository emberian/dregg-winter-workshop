// Open model. Store positive and negative trit planes and one unsigned scale per 128 weights.
// One tile is 16 columns. A pair of 64-bit planes describes four rows, ready for dpbusd.
use super::Columns;
use dark_pouw::par::par_map;
struct Tile {
    groups: Vec<[i8; 16]>,
    bits: Vec<[u64; 2]>,
    max_sum: u64,
}
pub struct Matrix {
    pub k: usize,
    pub n: usize,
    pub scales: Vec<f32>,
    tiles: Vec<Tile>,
}
impl Matrix {
    pub(super) fn new(c: Columns) -> Self {
        let Columns {
            k,
            n,
            tr,
            scales,
            groups,
        } = c;
        assert!(n % 16 == 0 && k % 128 == 0 && k <= 17408);
        assert!(groups.iter().all(|&q| q >= 0));
        let tiles = par_map(n / 16, |tile| {
            let mut bits = vec![[0; 2]; k / 4];
            let mut sums = [0u64; 16];
            let mut gs = vec![[0; 16]; k / 128];
            for (g, row) in gs.iter_mut().enumerate() {
                for (j, scale) in row.iter_mut().enumerate() {
                    let col = tile * 16 + j;
                    *scale = groups[col * (k / 128) + g];
                    let offset = col * k + g * 128;
                    let block = &tr[offset..offset + 128];
                    for (t, src) in block.chunks_exact(4).enumerate() {
                        let mut a = 0;
                        let mut b = 0;
                        for (i, &v) in src.iter().enumerate() {
                            a |= ((v > 0) as u64) << i;
                            b |= ((v < 0) as u64) << i;
                        }
                        let dst = &mut bits[g * 32 + t];
                        dst[0] |= a << (4 * j);
                        dst[1] |= b << (4 * j);
                        sums[j] += (a | b).count_ones() as u64 * (*scale as u64);
                    }
                }
            }
            Tile {
                groups: gs,
                bits,
                max_sum: *sums.iter().max().unwrap(),
            }
        });
        Self {
            k,
            n,
            scales,
            tiles,
        }
    }
    pub fn col_l1(&self) -> u64 {
        self.tiles.iter().map(|t| t.max_sum).max().unwrap()
    }
    pub fn bytes(&self) -> usize {
        self.k * self.n / 4 + self.k / 128 * self.n + self.n * 4
    }
    pub fn scan<const D: usize>(&self, x: &[u64], p: u64) -> Vec<u64> {
        assert!(matches!(D, 4 | 8) && (D == 8 || p <= 1 << 32));
        assert_eq!(x.len(), self.k);
        assert!(x.iter().all(|&a| a < p));
        let mut inputs = vec![[0u32; D]; self.k / 4];
        for (dst, four) in inputs.iter_mut().zip(x.chunks_exact(4)) {
            for (b, v) in dst.iter_mut().enumerate() {
                for i in 0..4 {
                    *v |= (((four[i] >> (8 * b)) & 255) as u32) << (i * 8);
                }
            }
        }
        par_map(self.tiles.len(), |t| {
            let tile = &self.tiles[t];
            #[cfg(target_arch = "x86_64")]
            if is_x86_feature_detected!("avx512vnni")
                && is_x86_feature_detected!("avx512bw")
                && is_x86_feature_detected!("avx512f")
            {
                // SAFETY: gated instructions. Each load covers one complete [i8;16].
                return unsafe { dot(tile, &inputs, p) };
            }
            scalar(tile, x, p)
        })
        .concat()
    }
}
fn scalar(tile: &Tile, x: &[u64], p: u64) -> [u64; 16] {
    std::array::from_fn(|j| {
        let mut s = 0i128;
        for (i, &a) in x.iter().enumerate() {
            let [pos, neg] = tile.bits[i / 4];
            let b = 4 * j + i % 4;
            s += (a as i128)
                * (((pos >> b) & 1) as i128 - ((neg >> b) & 1) as i128)
                * tile.groups[i / 128][j] as i128;
        }
        s.rem_euclid(p as i128) as u64
    })
}
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512vnni,avx512bw,avx512f")]
unsafe fn dot<const D: usize>(tile: &Tile, input: &[[u32; D]], p: u64) -> [u64; 16] {
    use std::arch::x86_64::*;
    let z = _mm512_setzero_si512();
    let mut acc = [z; D];
    for ((sc, blocks), data) in tile
        .groups
        .iter()
        .zip(tile.bits.chunks_exact(32))
        .zip(input.chunks_exact(32))
    {
        let m = _mm512_mullo_epi32(
            _mm512_cvtepu8_epi32(_mm_loadu_si128(sc.as_ptr().cast())),
            _mm512_set1_epi32(0x01010101),
        );
        let minus = _mm512_sub_epi8(z, m);
        for (&[pos, neg], row) in blocks.iter().zip(data) {
            let w = _mm512_mask_mov_epi8(_mm512_maskz_mov_epi8(pos, m), neg, minus);
            // Each lane has at most 17408*255*127 < 2^30 in absolute value.
            for b in 0..D {
                acc[b] = _mm512_dpbusd_epi32(acc[b], _mm512_set1_epi32(row[b] as i32), w);
            }
        }
    }
    let lanes = acc.map(|v| std::mem::transmute::<__m512i, [i32; 16]>(v));
    std::array::from_fn(|j| {
        let mut s = 0i128;
        for d in lanes.iter().rev() {
            s = s * 256 + d[j] as i128;
        }
        s.rem_euclid(p as i128) as u64
    })
}

#[path = "scan_fast.rs"]
mod scan_fast;
