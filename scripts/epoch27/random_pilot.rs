// One verifier-secret Freivalds vector shared by prefix across 256 matrices.
// Unlike stock.rs's four fresh per-matrix probes, the random table occupies
// only 34816 words. Wb still needs one word per input channel per matrix.
//
// This co-located arithmetic experiment does not isolate roles. A real
// verifier must independently obtain x,y and protect b, Wb and intermediate
// residuals from the provider. One fixed inconsistent trace passes with
// probability at most 1/(2^31-1) under ideal uniform probes: pick its first
// bad row. Reusing b does NOT multiply assurance across rows.
//
// Run like syndrome.rs with "driver PINNED_GGUF france 5 /path/to/random_pilot".
#[allow(dead_code)]
mod bench {
    include!("stock.rs");
    const N: usize = 34816;
    fn pilot() -> Vec<u32> {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"epoch27/shared-pilot/v1").absorb(&from_os_rng());
        let mut r = h.reader();
        (0..N).map(|_| r.next_below(P) as u32).collect()
    }
    fn residue(x: i64) -> u32 {
        x.rem_euclid(P as i64) as u32
    }
    fn channel(c: &Columns, b: &[u32]) -> Vec<u32> {
        assert!(c.k <= 17408 && c.k % 128 == 0 && c.n <= b.len() && b.len() <= N);
        // 34816 * 127 * P < 2^54.
        let chunks = dark_pouw::par::par_map(c.k / 128, |g| {
            let mut acc = [0i64; 128];
            for (j, &v) in b[..c.n].iter().enumerate() {
                let a = c.groups[j * (c.k / 128) + g] as i64 * v as i64;
                let start = j * c.k + g * 128;
                for (s, &z) in acc.iter_mut().zip(&c.tr[start..start + 128]) {
                    *s += z as i64 * a;
                }
            }
            acc.map(residue)
        });
        chunks.concat()
    }
    fn diff(wb: &[u32], b: &[u32], x: &[i16], y: &[u64]) -> u32 {
        assert_eq!(x.len(), wb.len());
        assert!(y.iter().all(|&v| v < P));
        // Reduce each product with 2^31 = 1 mod P. Accumulate in signed
        // i64 and reduce once at the end. Avoid u128 in the hot loop.
        let mut sum = 0i64;
        for (&v, &r) in y.iter().zip(&b[..y.len()]) {
            let z = v * r as u64;
            sum += ((z & P) + (z >> 31)) as i64;
        }
        for (&a, &w) in x.iter().zip(wb) {
            sum -= a as i64 * w as i64;
        }
        residue(sum)
    }

    // If the pilot leaks, a two-coordinate discrepancy can always annihilate
    // it. Reduce b0/b1 modulo P using the Euclidean algorithm to keep both
    // changes small, instead of simply adding (b1, -b0).
    fn adaptive(b0: u32, b1: u32) -> [i64; 2] {
        if b1 == 0 {
            return [0, 1];
        }
        let mut r = b1 as u64;
        let mut x = b0 as u64;
        let mut power = P - 2;
        while power != 0 {
            if power & 1 != 0 {
                x = x * r % P;
            }
            r = r * r % P;
            power >>= 1;
        }
        let (mut prev, mut curr, mut a, mut d) = (P as i64, x as i64, 0i64, 1i64);
        while curr > 46341 {
            let q = prev / curr;
            (prev, curr) = (curr, prev - q * curr);
            (a, d) = (d, a - q * d);
        }
        assert!(d != 0 && d.abs() <= 46341 && residue(d * b0 as i64 - curr * b1 as i64) == 0);
        [d, -curr]
    }

    fn controls(file: &mut File, line: &str, wb: &[u32], b: &[u32], x: &[i16], y: &[u64]) {
        // Same actual three-trit substitution as syndrome.rs. Confirm W'b
        // differs and use the alternate packed matrix on the live input.
        let mut c = columns(file, line);
        for (j, delta) in [(144, 1), (145, -2), (146, 1)] {
            assert_eq!(c.groups[j * (c.k / 128)], 101);
            let v = &mut c.tr[j * c.k + 12];
            *v += delta;
            assert!((-1..=1).contains(v));
        }
        assert_ne!(channel(&c, b), wb);
        let other = Matrix::new(c);
        assert!(other.col_l1() * 511 <= P / 2);
        let q: Vec<_> = x.iter().map(|&z| residue(z as i64) as u64).collect();
        let changed = other.scan_rows::<4>(&q, P);
        assert_eq!(changed.iter().zip(y).filter(|(a, d)| a != d).count(), 3);
        assert_ne!(diff(wb, b, x, &changed), 0);
        // Leaked-pilot control. No secret coefficients or errors are logged.
        let mut forged = y.to_vec();
        for (v, e) in forged.iter_mut().zip(adaptive(b[0], b[1])) {
            *v = residue(*v as i64 + e) as u64;
        }
        assert_ne!(forged, y);
        assert_eq!(diff(wb, b, x, &forged), 0);
        // Independent late check against original weights after fixing y'.
        let late = pilot();
        let expected = channel(&columns(file, line), &late);
        assert_eq!(diff(&expected, &late, x, y), 0);
        assert_ne!(diff(&expected, &late, x, &forged), 0);
    }

    pub fn run() {
        let mut file = File::open(std::env::args().nth(1).unwrap()).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        assert_eq!(index.lines().count(), 256);
        let (b, mut setup) = timed(pilot);
        let mut pack = 0.;
        let mut weights = vec![];
        let mut parity = vec![];
        for line in index.lines() {
            let (c, d) = timed(|| columns(&mut file, line));
            pack += d;
            let (wb, d) = timed(|| channel(&c, &b));
            setup += d;
            let (w, d) = timed(|| Matrix::new(c));
            pack += d;
            assert!(w.col_l1() * 511 <= P / 2);
            weights.push(w);
            parity.push(wb);
        }
        let coeff_bytes = parity.iter().map(|v| v.len() * 4).sum::<usize>();
        let table_bytes = b.len() * 4;
        let packed_bytes = weights.iter().map(Matrix::bytes).sum::<usize>();
        eprintln!("pilot decode_pack_s={pack:.4} setup_s={setup:.4} packed_bytes={packed_bytes} coeff_bytes={coeff_bytes} table_bytes={table_bytes}");
        let mut seen = 0;
        let mut flags = 0u32;
        let (mut scan, mut check, mut control) = (0., 0., None);
        serve(|i, t, k, n, x| {
            let w = &weights[i];
            project(w, k, n, x, |a, rows| {
                assert!(t + rows <= 9 && a.iter().all(|&z| (-511..=511).contains(&z)));
                let v: Vec<_> = a.iter().map(|&z| residue(z as i64) as u64).collect();
                let (y, d) = timed(|| w.scan_rows::<4>(&v, P));
                scan += d;
                assert_eq!(y.len(), rows * n);
                let start = Instant::now();
                for (x, ans) in a.chunks_exact(k).zip(y.chunks_exact(n)) {
                    flags |= diff(&parity[i], &b, x, ans);
                    seen += 1;
                }
                check += start.elapsed().as_secs_f64();
                assert_eq!(flags, 0, "pilot failure");
                if i == 255 && t + rows == 9 {
                    let (_, d) = timed(|| {
                        controls(
                            &mut file,
                            index.lines().last().unwrap(),
                            &parity[i],
                            &b,
                            &a[a.len() - k..],
                            &y[y.len() - n..],
                        )
                    });
                    control = Some(d);
                }
                y.into_iter()
                    .map(|z| {
                        if z > P / 2 {
                            z as i64 - P as i64
                        } else {
                            z as i64
                        }
                    })
                    .collect()
            })
        });
        assert_eq!(seen, 2304);
        eprintln!("pilot rows={seen} flags={flags} scan_s={scan:.6} parity_s={check:.6} controls_s={:.6} trits=reject leaked_adaptive=accept fresh_adaptive=reject",control.unwrap());
    }
}
fn main() {
    bench::run();
}
