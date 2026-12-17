// Buyer-side arithmetic experiment only. Public benchmark weights.
// Measures a small, deliberately non-deployable D=512 mask dimension.
// No key distribution, network operations, security or privacy claims.
#![allow(dead_code)]
include!("weights.rs");
mod kernel;
use dark_pouw::{
    par::{par_chunks_mut, par_map},
    xof::{ds, from_os_rng, Ts},
};
use kernel::Matrix;
use std::arch::x86_64::*;
include!("sparse_rows.rs");
const D: usize = 512;
const M: u64 = 1_673_450_759;
const R: [u64; 5] = [61, 67, 71, 73, 79];
type Sparse = Vec<Vec<(usize, u32)>>;

fn coefficients() -> [u64; 5] {
    assert_eq!(M, R.iter().product::<u64>());
    R.map(|r| {
        let h = M / r;
        h * (1..r).find(|x| x * h % r == 1).unwrap()
    })
}
fn uniform(n: usize) -> Vec<u64> {
    let mut t = Ts::new(ds::NOISE);
    t.absorb(b"syndropil/crt/bench/uniform")
        .absorb(&from_os_rng());
    let mut stream = t.reader();
    (0..n).map(|_| stream.next_below(M)).collect()
}
fn noises(width: usize, rows: usize, coeff: &[u64; 5]) -> Sparse {
    let mut t = Ts::new(ds::NOISE);
    t.absorb(b"syndropil/crt/bench/noise")
        .absorb(&from_os_rng());
    let mut stream = t.reader();
    (0..rows)
        .map(|_| {
            let mut row = Vec::with_capacity(width / 5);
            for i in 0..width {
                let bits = stream.next_below(1 << 25);
                let mut x = 0;
                for j in 0..5 {
                    if (bits >> (5 * j)) & 31 == 0 {
                        x += coeff[j] * stream.next_below(R[j]);
                    }
                }
                x %= M;
                if x != 0 {
                    row.push((i, x as u32))
                }
            }
            row
        })
        .collect()
}
// Public matrices in row order. Six 31-bit products and the prior reduced
// sum fit a u64 at this particular modulus. Compute on 256-column stripes.
fn sparse_wide(h: &Sparse, a: &[u32], n: usize) -> Vec<u32> {
    const _: () = assert!(6 * (M - 1) * (M - 1) + M - 1 < u64::MAX);
    assert_eq!(a.len(), D * n);
    let mut out = vec![0u32; h.len() * n];
    par_chunks_mut(&mut out, 256, |b, y| {
        let col = b * 256 % n;
        let mut acc = [0u64; 256];
        for chunk in h[b * 256 / n].chunks(6) {
            for &(i, x) in chunk {
                let j = i * n + col;
                for (s, &v) in acc.iter_mut().zip(&a[j..j + 256]) {
                    *s += v as u64 * x as u64
                }
            }
            for v in &mut acc {
                *v %= M;
            }
        }
        for (d, v) in y.iter_mut().zip(acc) {
            *d = v as u32;
        }
    });
    out
}
fn main() {
    assert!(is_x86_feature_detected!("avx512bw") && is_x86_feature_detected!("avx512vnni"));
    let args: Vec<_> = std::env::args().collect();
    let mut file = File::open(&args[1]).unwrap();
    let idx = std::fs::read_to_string(&args[2]).unwrap();
    let coeff = coefficients();
    let mut gen = std::collections::BTreeMap::new();
    for k in [5120, 6144, 17408] {
        gen.insert(
            k,
            uniform(D * k)
                .into_iter()
                .map(|a| a as u32)
                .collect::<Vec<_>>(),
        );
    }
    let mut secs = [[0f64; 6]; 3];
    let mut setup = 0.;
    let mut checked = 0;
    let mut cells = 0;
    let mut support = [0usize; 2];
    assert_eq!(idx.lines().count(), 256);
    for (i, line) in idx.lines().enumerate() {
        let c = columns(&mut file, line);
        let (k, n) = (c.k, c.n);
        assert_eq!((k % 256, n % 256), (0, 0));
        let rows = Rows::pack(&c);
        let w = Matrix::new(c);
        assert!(w.col_l1() * 511 < M / 2);
        let a = &gen[&k];
        let start = Instant::now();
        let hint = w
            .scan_rows::<4>(&a.iter().map(|&v| v as u64).collect::<Vec<_>>(), M)
            .into_iter()
            .map(|v| v as u32)
            .collect::<Vec<_>>();
        setup += start.elapsed().as_secs_f64();
        for (rep, s) in secs.iter_mut().enumerate() {
            for (pass, batch) in [5, 1, 1, 1, 1].into_iter().enumerate() {
                let direct = || {
                    let t = Instant::now();
                    let pad = uniform(k * batch);
                    let t1 = Instant::now();
                    let z = w.scan_rows::<4>(&pad, M);
                    let t2 = Instant::now();
                    std::hint::black_box(z);
                    [(t1 - t).as_secs_f64(), (t2 - t1).as_secs_f64()]
                };
                let sparse = || {
                    let t = Instant::now();
                    let h = noises(D, batch, &coeff);
                    let e = noises(k, batch, &coeff);
                    let t1 = Instant::now();
                    let mut q = sparse_wide(&h, a, k);
                    for (out, entries) in q.chunks_exact_mut(k).zip(&e) {
                        for &(j, x) in entries {
                            out[j] = ((out[j] as u64 + x as u64) % M) as u32;
                        }
                    }
                    let t2 = Instant::now();
                    let mut z = sparse_wide(&h, &hint, n);
                    let t3 = Instant::now();
                    // SAFETY: the required AVX-512 features are checked at entry.
                    unsafe {
                        rows.sparse::<M>(n, &e, &mut z);
                    }
                    let t4 = Instant::now();
                    (
                        [t1 - t, t2 - t1, t3 - t2, t4 - t3].map(|d| d.as_secs_f64()),
                        q,
                        z,
                        [
                            h.iter().map(Vec::len).sum::<usize>(),
                            e.iter().map(Vec::len).sum::<usize>(),
                        ],
                    )
                };
                let (ds, (sp, q, z, nnz)) = if (i + rep + pass) % 2 == 0 {
                    (direct(), sparse())
                } else {
                    let r = sparse();
                    (direct(), r)
                };
                for (dt, num) in s.iter_mut().zip(ds.into_iter().chain(sp)) {
                    *dt += num
                }
                for (n, m) in support.iter_mut().zip(nnz) {
                    *n += m
                }
                let reference =
                    w.scan_rows::<4>(&q.iter().map(|&v| v as u64).collect::<Vec<_>>(), M);
                assert!(reference.into_iter().eq(z.into_iter().map(u64::from)));
                checked += batch;
                cells += batch * n;
            }
        }
        if i % 16 == 15 {
            println!("period {} setup={setup:.5} rows={checked} cells={cells} support={support:?} times={secs:?}",i/16+1);
        }
    }
    assert_eq!((checked, cells), (6912, 105_283_584));
}
