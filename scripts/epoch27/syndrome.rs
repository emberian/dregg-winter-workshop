// Two public parity channels over the quantized M31 trunk. The local worker
// runs all projections. Only an independent verifier can check a hostile
// provider. A zero syndrome by itself is never evidence of execution.
//
// Build with the flags for stock.rs in scripts/epoch27/build. In a fresh
// directory with a trusted index from "driver PINNED_GGUF index", run
// "driver PINNED_GGUF france 5 /absolute/path/to/syndrome".
#[allow(dead_code)]
mod bench {
    include!("stock.rs");

    // b[j] = (1,j). Compute Wb once from unpacked trits, separately from
    // the packed matrix used for inference. 127 * n^2 < 2^38.
    fn channels(c: &Columns) -> Vec<[u32; 2]> {
        assert!(c.k <= 17408 && c.k % 128 == 0 && (3..=34816).contains(&c.n));
        let chunks = dark_pouw::par::par_map(c.k / 128, |g| {
            let mut acc = [[0i64; 2]; 128];
            for j in 0..c.n {
                let scale = c.groups[j * (c.k / 128) + g] as i64;
                let start = j * c.k + g * 128;
                let moment = scale * j as i64;
                for (s, &trit) in acc.iter_mut().zip(&c.tr[start..start + 128]) {
                    s[0] += trit as i64 * scale;
                    s[1] += trit as i64 * moment;
                }
            }
            acc.map(|pair| pair.map(residue))
        });
        chunks.concat()
    }
    fn residue(x: i64) -> u32 {
        x.rem_euclid(P as i64) as u32
    }

    // Each coordinate of y is canonical. Both running sums fit i64:
    // P * (34816^2 + 511*17408) < 2^62.
    fn syndrome(wb: &[[u32; 2]], x: &[i16], y: &[u64]) -> [u32; 2] {
        assert_eq!(wb.len(), x.len());
        assert!(y.iter().all(|&v| v < P));
        let mut diff = [0i64; 2];
        for (j, &v) in y.iter().enumerate() {
            diff[0] += v as i64;
            diff[1] += v as i64 * j as i64;
        }
        for (&a, &pair) in x.iter().zip(wb) {
            diff[0] -= a as i64 * pair[0] as i64;
            diff[1] -= a as i64 * pair[1] as i64;
        }
        diff.map(residue)
    }

    // Exercise the diagnostic on the final position and final trunk matrix.
    // The real inference always consumes the unchanged row.
    fn controls(file: &mut File, line: &str, wb: &[[u32; 2]], x: &[i16], y: &[u64]) {
        let mut altered = y.to_vec();
        let i = y.len() - 3;
        altered[i] = residue(y[i] as i64 + 1) as u64;
        assert_eq!(syndrome(wb, x, &altered), [1, i as u32]);
        altered[i + 1] = residue(y[i + 1] as i64 - 1) as u64;
        assert_eq!(syndrome(wb, x, &altered), [0, P as u32 - 1]);
        // The second finite difference vanishes on both 1 and j.
        altered[i + 1] = residue(y[i + 1] as i64 - 2) as u64;
        altered[i + 2] = residue(y[i + 2] as i64 + 1) as u64;
        assert_ne!(y, altered);
        assert_eq!(syndrome(wb, x, &altered), [0, 0]);
        // A stronger control changes legal trits *in the model*. Seek three
        // equally spaced columns with a common nonzero group scale and a
        // legal (+1,-2,+1) change on an active input. W'b = Wb exactly, so
        // these channels cannot distinguish the two models for any input.
        let mut c = columns(file, line);
        let kb = c.k / 128;
        let (position, indices, scale) = 'choice: {
            for g in 0..kb {
                for pitch in 1..=64 {
                    for j in 0..c.n - 2 * pitch {
                        let js = [j, j + pitch, j + 2 * pitch];
                        let [a, b, d] = js.map(|j| c.groups[j * kb + g]);
                        if a <= 0 || b != a || d != a {
                            continue;
                        }
                        for row in g * 128..(g + 1) * 128 {
                            let [p, q, r] = js.map(|j| j * c.k + row);
                            if x[row] != 0 && c.tr[p] <= 0 && c.tr[q] == 1 && c.tr[r] <= 0 {
                                c.tr[p] += 1;
                                c.tr[q] -= 2;
                                c.tr[r] += 1;
                                break 'choice (row, js, a);
                            }
                        }
                    }
                }
            }
            panic!("no legal nullspace substitution on this fixture");
        };
        assert_eq!(channels(&c), wb);
        let other = Matrix::new(c);
        assert!(other.col_l1() * 511 <= P / 2);
        let q: Vec<_> = x.iter().map(|&z| residue(z as i64) as u64).collect();
        let changed = other.scan_rows::<4>(&q, P);
        assert_eq!(changed.iter().zip(y).filter(|(u, v)| u != v).count(), 3);
        let delta = x[position] as i64 * scale as i64;
        for (j, multiplier) in indices.into_iter().zip([1, -2, 1]) {
            assert_eq!(changed[j], residue(y[j] as i64 + delta * multiplier) as u64);
        }
        assert_eq!(syndrome(wb, x, &changed), [0, 0]);
        // Freeze both modified rows first, then draw four fresh secret probes
        // against the original GGUF.
        let verifier = Check::new(&columns(file, line));
        let v: Vec<_> = x.iter().map(|&z| residue(z as i64)).collect();
        let narrow = |r: &[u64]| r.iter().map(|&z| z as u32).collect::<Vec<_>>();
        assert!(verifier.valid(&v, &narrow(y)));
        assert!(!verifier.valid(&v, &narrow(&altered)));
        assert!(!verifier.valid(&v, &narrow(&changed)));
        eprintln!("changed_model matrix=255 position=8 input_index={position} cols={indices:?} scale={scale} delta={delta} identical_Wb=true public=accept private=reject");
    }

    pub fn run() {
        let mut file = File::open(std::env::args().nth(1).unwrap()).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        assert_eq!(index.lines().count(), 256);
        let (mut pack, mut setup) = (0., 0.);
        let mut weights = vec![];
        let mut parity = vec![];
        for line in index.lines() {
            let (c, d) = timed(|| columns(&mut file, line));
            pack += d;
            let (wb, d) = timed(|| channels(&c));
            setup += d;
            let (w, d) = timed(|| Matrix::new(c));
            pack += d;
            assert!(w.col_l1() * 511 <= P / 2);
            weights.push(w);
            parity.push(wb);
        }
        let coeff_bytes = parity.iter().map(|v| v.len() * 8).sum::<usize>();
        let packed_bytes = weights.iter().map(Matrix::bytes).sum::<usize>();
        eprintln!("syndrome decode_pack_s={pack:.4} setup_s={setup:.4} packed_bytes={packed_bytes} coeff_bytes={coeff_bytes}");
        let mut seen = 0;
        let mut flags = [0u32; 2];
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
                    let s = syndrome(&parity[i], x, ans);
                    // An OR prevents cancellation between different rows.
                    flags[0] |= s[0];
                    flags[1] |= s[1];
                    seen += 1;
                }
                check += start.elapsed().as_secs_f64();
                assert_eq!(flags, [0, 0], "public checksum failure at {i}/{t}");
                if i == 255 && t + rows == 9 {
                    let (_, d) = timed(|| {
                        controls(
                            &mut file,
                            index.lines().last().unwrap(),
                            &parity[i],
                            &a[a.len() - k..],
                            &y[y.len() - n..],
                        );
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
        eprintln!("syndrome rows={seen} flags={flags:?} scan_s={scan:.6} parity_s={check:.6} controls_s={:.6} public_1=reject public_2=reject public_3=accept private_3=reject",control.unwrap());
    }
}
fn main() {
    bench::run();
}
