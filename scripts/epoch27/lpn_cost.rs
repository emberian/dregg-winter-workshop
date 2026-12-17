//! Shape-weighted buyer preprocessing experiment, no queries or inventory files.
//! Requires x86-64 AVX-512BW, AVX-512VNNI, and the epoch27 release libraries.
#[allow(dead_code)]
mod bench {
    include!("stock.rs");
    use dark_pouw::{
        lpn_mask::{LpnParams, LpnPublic},
        par::{par_chunks_mut, par_map},
    };
    use std::arch::x86_64::*;
    const D: usize = 512;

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
        unsafe fn sparse(&self, n: usize, noise: &[Vec<(usize, u32)>], out: &mut [u32]) {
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
                        dst[j] = (i64::from(dst[j]) + v).rem_euclid(P as i64) as u32;
                    }
                }
            });
        }
    }

    fn tile_dense(source: &[u32]) -> Vec<u32> {
        let width = source.len() / D;
        let mut dest = vec![0; source.len()];
        par_chunks_mut(&mut dest, D * 256, |b, tile| {
            for (row, src) in tile.chunks_exact_mut(256).zip(source.chunks_exact(width)) {
                row.copy_from_slice(&src[b * 256..b * 256 + 256]);
            }
        });
        dest
    }

    // Process a tile for all prefill rows before moving on.
    fn dense(h: &[u32], matrix: &[u32], width: usize) -> Vec<u32> {
        assert_eq!(width % 256, 0);
        assert_eq!(matrix.len(), width * D);
        let tiles = par_map(width / 256, |b| {
            let mut sums = vec![[0u64; 256]; h.len() / D];
            for i in 0..D / 4 {
                let cols: [&[u32]; 4] = std::array::from_fn(|l| {
                    let p = (b * D + i * 4 + l) * 256;
                    &matrix[p..p + 256]
                });
                for (hs, row) in h.chunks_exact(D).zip(&mut sums) {
                    let four = &hs[i * 4..i * 4 + 4];
                    for t in 0..256 {
                        // After the fold carry < 5P+5. 4(P-1)^2+5P+5 < 2^64.
                        let mut s = row[t];
                        for l in 0..4 {
                            s = s.wrapping_add(u64::from(cols[l][t]) * u64::from(four[l]));
                        }
                        row[t] = (s & P) + (s >> 31);
                    }
                }
            }
            sums
        });
        let mut out = vec![0; h.len() / D * width];
        for (r, dst) in out.chunks_exact_mut(width).enumerate() {
            for (chunk, tile) in dst.chunks_exact_mut(256).zip(&tiles) {
                for (x, &v) in chunk.iter_mut().zip(&tile[r]) {
                    *x = (v % P) as u32;
                }
            }
        }
        out
    }

    struct Sample {
        w: Matrix,
        rows: Rows,
        hint: Vec<u32>,
    }
    fn product(w: &Matrix, r: &[u32]) -> Vec<u32> {
        let x = r.iter().map(|&a| a as u64).collect::<Vec<_>>();
        w.scan_rows::<4>(&x, P)
            .into_iter()
            .map(|a| a as u32)
            .collect()
    }

    fn noise(k: usize, t: usize, count: usize) -> (Vec<u32>, Vec<Vec<(usize, u32)>>) {
        let mut h = vec![];
        let mut e = vec![];
        for _ in 0..count {
            let mut rng = Ts::new(ds::NOISE);
            rng.absorb(b"epoch27/lpn-cost").absorb(&from_os_rng());
            let mut st = rng.reader();
            h.extend((0..D).map(|_| st.next_below(P) as u32));
            let mut seen = vec![false; k];
            let mut row = Vec::with_capacity(t);
            while row.len() < t {
                let i = st.next_below(k as u64) as usize;
                if !seen[i] {
                    seen[i] = true;
                    row.push((i, 1 + st.next_below(P - 1) as u32));
                }
            }
            row.sort_unstable_by_key(|p| p.0);
            e.push(row);
        }
        (h, e)
    }

    pub fn run() {
        assert!(is_x86_feature_detected!("avx512bw") && is_x86_feature_detected!("avx512vnni"));
        let mut args = std::env::args().skip(1);
        let mut file = File::open(args.next().unwrap()).unwrap();
        let index = std::fs::read_to_string(args.next().unwrap()).unwrap();
        let base: usize = args.next().unwrap().parse().unwrap();
        assert!(base % 16 == 0 && base < 256);
        let mut generators = std::collections::BTreeMap::new();
        for (k, t) in [(5120, 903), (6144, 1099), (17408, 3321)] {
            let params = LpnParams::for_profile_n1(D, k);
            assert_eq!(params.t, t);
            let a = LpnPublic::generate(params, &[17; 32]);
            generators.insert(k, (t, a.lt().iter().map(|&x| x as u32).collect::<Vec<_>>()));
        }
        let mut samples = vec![];
        let mut sizes = std::collections::BTreeMap::new();
        for (i, line) in index.lines().enumerate().skip(base).take(16) {
            let c = columns(&mut file, line);
            let (k, n) = (c.k, c.n);
            *sizes.entry((k, n)).or_insert(0) += 1;
            let check = Check::new(&c);
            let rows = Rows::pack(&c);
            let w = Matrix::new(c);
            assert!(w.col_l1() * 511 <= P / 2);
            let a = &generators[&k].1;
            let (hint, build) = timed(|| product(&w, a));
            let (_, verify) = timed(|| {
                assert!(par_map(D, |r| check
                    .valid(&a[r * k..(r + 1) * k], &hint[r * n..(r + 1) * n]))
                .into_iter()
                .all(|v| v))
            });
            let mut bad = hint[..n].to_owned();
            bad[0] = add(bad[0], 1);
            assert!(!check.valid(&a[..k], &bad));
            samples.push(Sample {
                w,
                rows,
                hint: tile_dense(&hint),
            });
            println!("setup {i} {k} {n} {build:.6} {verify:.6}");
        }
        assert_eq!(
            sizes,
            [
                ((5120, 16384), 3),
                ((5120, 14336), 1),
                ((5120, 34816), 4),
                ((6144, 5120), 4),
                ((17408, 5120), 4)
            ]
            .into()
        );
        for (_, a) in generators.values_mut() {
            *a = tile_dense(a);
        }
        for rep in 0..5 {
            let mut secs = [0.; 6];
            for (pass, batch) in [5, 1, 1, 1, 1].into_iter().enumerate() {
                for (i, Sample { w, rows, hint }) in samples.iter().enumerate() {
                    let (k, n) = (w.k, w.n);
                    let (t, a) = &generators[&k];
                    let direct = || {
                        let (pads, s) = timed(|| {
                            (0..batch)
                                .flat_map(|slot| expand(&from_os_rng(), i, slot, 0, k))
                                .collect::<Vec<_>>()
                        });
                        let (y, batched) = timed(|| product(w, &pads));
                        let (z, stock) = timed(|| {
                            pads.chunks_exact(k)
                                .flat_map(|r| worker(w, r))
                                .collect::<Vec<_>>()
                        });
                        assert_eq!(y, z);
                        [s, batched, stock]
                    };
                    let lpn = || {
                        let ((r, h, e), mask) = timed(|| {
                            let (h, e) = noise(k, *t, batch);
                            let mut r = dense(&h, a, k);
                            for (row, err) in r.chunks_exact_mut(k).zip(&e) {
                                for &(j, v) in err {
                                    row[j] = add(row[j], v);
                                }
                            }
                            (r, h, e)
                        });
                        let (mut correction, image) = timed(|| dense(&h, hint, n));
                        // SAFETY: checked AVX-512 support at entry.
                        let (_, sparse) = timed(|| unsafe { rows.sparse(n, &e, &mut correction) });
                        ([mask, image, sparse], r, correction)
                    };
                    let (d, l) = if (rep + i + pass) % 2 == 0 {
                        (direct(), lpn())
                    } else {
                        let l = lpn();
                        (direct(), l)
                    };
                    let (l, r, correction) = l;
                    assert_eq!(product(w, &r), correction);
                    for (total, x) in secs.iter_mut().zip(d.into_iter().chain(l)) {
                        *total += x;
                    }
                }
            }
            println!("trunk_seconds {rep} {:?}", secs.map(|s| s * 16.));
        }
    }
}
fn main() {
    bench::run()
}
