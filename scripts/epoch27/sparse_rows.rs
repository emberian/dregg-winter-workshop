// Store one 33-byte group per 128 trits, now tiled in row order for eW.
struct Rows {
    k: usize,
    masks: Vec<[u64; 2]>,
    scales: Vec<[i8; 64]>,
}
impl Rows {
    fn pack(c: &Columns) -> Self {
        let (k, n) = (c.k, c.n);
        assert_eq!(n % 64, 0);
        // A sparse scan consumes one 64-column tile at a time. Sorting
        // support then walks consecutive cache lines within each tile.
        let mut masks = vec![[0u64; 2]; k * n / 64];
        let scales = par_map(k / 128 * n / 64, |b| {
            let (g, j) = (b % (k / 128), b / (k / 128) * 64);
            std::array::from_fn(|l| c.groups[(j + l) * (k / 128) + g])
        });
        par_chunks_mut(&mut masks, k, |tile, strip| {
            for l in 0..64 {
                let start = (tile * 64 + l) * k;
                for (out, &v) in strip.iter_mut().zip(&c.tr[start..start + k]) {
                    out[0] |= ((v > 0) as u64) << l;
                    out[1] |= ((v < 0) as u64) << l;
                }
            }
        });
        Self { k, masks, scales }
    }

    // Support-dependent reads must be local and private. Pack four sampled
    // rows as VPDPBUSD operands, one accumulator for each byte of e.
    #[target_feature(enable = "avx512bw,avx512f,avx512vnni")]
    unsafe fn sparse<const MOD: u64>(
        &self,
        n: usize,
        noise: &[Vec<(usize, u32)>],
        out: &mut [u32],
    ) {
        let groups: Vec<Vec<_>> = noise
            .iter()
            .map(|entries| {
                entries
                    .chunks(4)
                    .map(|part| {
                        let mut indices = [0; 4];
                        let mut digits = [0u32; 4];
                        for (j, &(i, x)) in part.iter().enumerate() {
                            indices[j] = i;
                            for (d, byte) in x.to_le_bytes().into_iter().enumerate() {
                                digits[d] |= u32::from(byte) << (8 * j);
                            }
                        }
                        (indices, digits)
                    })
                    .collect()
            })
            .collect();
        par_chunks_mut(out, 64, |b, dst| {
            let (row, col) = (b / (n / 64), b % (n / 64));
            let mut sums = [[_mm512_setzero_si512(); 4]; 4];
            for &(indices, digits) in &groups[row] {
                let [a, b, c, d] = indices.map(|i| {
                    let [pos, neg] = self.masks[col * self.k + i];
                    // SAFETY: 64 independent byte lanes, any pattern valid.
                    let factor: __m512i =
                        std::mem::transmute(self.scales[(col * self.k + i) / 128]);
                    let plus = _mm512_maskz_mov_epi8(pos, factor);
                    _mm512_mask_sub_epi8(plus, neg, _mm512_setzero_si512(), factor)
                });
                let ab = _mm512_unpacklo_epi8(a, b);
                let cd = _mm512_unpacklo_epi8(c, d);
                let ef = _mm512_unpackhi_epi8(a, b);
                let gh = _mm512_unpackhi_epi8(c, d);
                let weights = [
                    _mm512_unpacklo_epi16(ab, cd),
                    _mm512_unpackhi_epi16(ab, cd),
                    _mm512_unpacklo_epi16(ef, gh),
                    _mm512_unpackhi_epi16(ef, gh),
                ];
                // Even for dense support each lane <= 17408*255*127 < 2^30.
                for d in 0..4 {
                    let x = _mm512_set1_epi32(digits[d] as i32);
                    for g in 0..4 {
                        sums[g][d] = _mm512_dpbusd_epi32(sums[g][d], x, weights[g]);
                    }
                }
            }
            for (g, s) in sums.into_iter().enumerate() {
                let limbs = s.map(|v| std::mem::transmute::<__m512i, [i32; 16]>(v));
                for l in 0..16 {
                    // Unpack only interleaves within a 128-bit lane.
                    let j = 16 * (l / 4) + 4 * g + l % 4;
                    let v = limbs
                        .iter()
                        .rev()
                        .fold(0i64, |v, limb| v * 256 + i64::from(limb[l]));
                    dst[j] = (i64::from(dst[j]) + v).rem_euclid(MOD as i64) as u32;
                }
            }
        });
    }
}
