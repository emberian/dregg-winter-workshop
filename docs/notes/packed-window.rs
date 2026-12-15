//! Exact arithmetic control over the production packed weights and reference GEMM.
//! Synthetic inputs only. DSIG_THREADS=2, no model files or service calls.
use bonsai_model::four_russians_sumcheck::{decode_4_trits, PackedFourRussiansTernary as Weight};

const G: usize = 128;
const FULL: u64 = i16::MAX as u64 / G as u64;
const HALF: u64 = i16::MAX as u64 / (G / 2) as u64;

fn tiled<const T: usize>(w: &Weight, x: &[i64]) -> Vec<i128> {
    assert!(T > 0);
    let (k, n) = (w.cols(), w.rows());
    assert_eq!(x.len() % k, 0);
    let mut y = Vec::with_capacity(x.len() / k * n);
    let trits: [[i16; 4]; 81] = std::array::from_fn(|c| decode_4_trits(c as u8).map(i16::from));
    for tile in x.chunks(T * k) {
        let peak = tile.iter().map(|v| v.unsigned_abs()).max().unwrap();
        let Some(scales) = w
            .group_scales_i64()
            .filter(|_| peak <= HALF && tile.len() == T * k)
        else {
            y.extend(w.cleartext_gemm_i128(tile, tile.len() / k));
            continue;
        };
        // An 8-bit tile fits in one sum. At 10 bits widen both halves
        // separately before applying this group's exact signed scale.
        let span = if peak <= FULL { G } else { G / 2 };
        let mut xt = vec![[0i16; T]; k];
        for (t, token) in tile.chunks_exact(k).enumerate() {
            for (col, &v) in xt.iter_mut().zip(token) {
                col[t] = v as i16;
            }
        }
        let start = y.len();
        y.resize(start + T * n, 0);
        for (strip, codes) in w.packed().chunks_exact(k).enumerate() {
            for j in (0..k).step_by(span) {
                let mut sums = [[0i16; T]; 4];
                for (&code, inputs) in codes[j..j + span].iter().zip(&xt[j..j + span]) {
                    for (lane, &trit) in sums.iter_mut().zip(&trits[code as usize]) {
                        for t in 0..T {
                            lane[t] += trit * inputs[t];
                        }
                    }
                }
                for (r, sums) in sums.iter().enumerate() {
                    let row = 4 * strip + r;
                    if row >= n {
                        break;
                    }
                    let scale = i128::from(scales[row * (k / G) + j / G]);
                    for t in 0..T {
                        y[start + t * n + row] += i128::from(sums[t]) * scale;
                    }
                }
            }
        }
    }
    y
}

fn check<const T: usize>(w: &Weight) {
    // Force a full tile and a trailing row. Include both threshold crossings.
    for peak in [0, 127, 128, 255, 256, 511, 512] {
        let k = w.cols();
        let mut x = vec![peak; (T + 1) * k];
        for (t, token) in x.chunks_exact_mut(k).enumerate() {
            match t % 3 {
                0 => token.fill(-peak),
                1 => {}
                _ => {
                    for (j, v) in token.iter_mut().enumerate() {
                        *v = if j % 2 == 0 { peak } else { -peak };
                    }
                }
            }
        }
        assert_eq!(
            tiled::<T>(w, &x),
            w.cleartext_gemm_i128(&x, T + 1),
            "T={T}, peak={peak}"
        );
    }
}

fn main() {
    let (n, k) = (7, 256);
    let trits: Vec<i8> = (0..n * k)
        .map(|i| match i / k {
            0 => 1,
            1 => -1,
            2 => 0,
            _ => ((i * 7 + i / k) % 3) as i8 - 1,
        })
        .collect();
    let scales: Vec<i64> = (0..n * k / G)
        .map(|i| if i % 2 == 0 { (1 << 40) - 1 } else { -31 })
        .collect();
    for w in [
        Weight::from_trits_with_group128_scales(n, k, &trits, scales).unwrap(),
        Weight::from_trits(n, k, &trits).unwrap(),
    ] {
        check::<4>(&w);
        check::<8>(&w);
        check::<16>(&w);
        check::<32>(&w);
    }
    println!("56 exact GEMM comparisons passed at widths 4, 8, 16, 32");
}
