// Five secret M31 probes as ordinary ternary output channels. No verifier
// key enters the inference kernel. A co-located benchmark measures both
// roles and compares every tag against an independent scalar dot product
// in the warmup. The verifier must know the true x,y and authenticate the
// inter-layer transitions. Do not expose any check residuals to the prover.
include!("weights.rs");
include!("io.rs");
include!("matched.rs");
use dark_pouw::xof::{ds, from_os_rng, Ts};
const P: u64 = (1 << 31) - 1;
const LANES: usize = 5;
const TRITS: usize = 20;
const EXTRA: usize = (LANES * TRITS).next_multiple_of(16);
type Probe = [u32; LANES];

mod kernel {
    include!("kernel.rs");

    // Alternate arms in one process without copying the six GB trunk.
    impl Matrix {
        pub(super) fn toggle(&mut self, t: &mut Matrix, n: usize, enabled: bool) {
            assert_eq!((self.k, self.n + t.n), (t.k, n + super::EXTRA));
            if enabled && self.n == n {
                self.tiles.append(&mut t.tiles);
                self.n += t.n;
                t.n = 0;
            } else if !enabled && self.n != n {
                t.tiles = self.tiles.split_off(n / 16);
                t.n = self.n - n;
                self.n = n;
            }
            assert_eq!(self.n, n + usize::from(enabled) * super::EXTRA);
        }
    }
}

fn probes(key: &[u8; 32], id: usize, n: usize) -> Vec<Probe> {
    let mut xof = Ts::new(ds::FREIVALDS);
    xof.absorb(b"epoch27/trit-tag/v1")
        .absorb(key)
        .absorb_u64(id as u64);
    let mut r = xof.reader();
    (0..n)
        .map(|_| std::array::from_fn(|_| r.next_below(P) as u32))
        .collect()
}
fn rem(z: i64) -> u32 {
    z.rem_euclid(P as i64) as u32
}
fn center(y: u64) -> i64 {
    if y > P / 2 {
        y as i64 - P as i64
    } else {
        y as i64
    }
}

// Build t=Wb+r once. The five lanes use the same walk over the trits.
fn masked(c: &Columns, b: &[Probe], r: &[Probe]) -> Vec<Probe> {
    assert!(c.n <= 34816 && b.len() >= c.n && c.k == r.len());
    dark_pouw::par::par_map(c.k / 128, |g| {
        let mut acc = [[0i64; 128]; LANES];
        for (j, probe) in b[..c.n].iter().enumerate() {
            let scale = c.groups[j * c.k / 128 + g] as i64;
            let head = j * c.k + 128 * g;
            let block = &c.tr[head..head + 128];
            for h in 0..LANES {
                let v = scale * probe[h] as i64;
                for (a, &w) in acc[h].iter_mut().zip(block) {
                    *a += v * w as i64;
                }
            }
        }
        std::array::from_fn::<_, 128, _>(|i| {
            std::array::from_fn(|h| rem(acc[h][i] + r[g * 128 + i][h] as i64))
        })
    })
    .concat()
}

fn encode(t: &[Probe]) -> Columns {
    let k = t.len();
    // Center first: (3^20 - 1)/2 > floor(P/2).
    let mut tr = vec![0i8; k * EXTRA];
    for (i, v) in t.iter().enumerate() {
        for (h, &a) in v.iter().enumerate() {
            let mut z = center(a as u64);
            for d in 0..TRITS {
                let a = (z + 1).rem_euclid(3) - 1;
                tr[k * (h * TRITS + d) + i] = a as i8;
                z = (z - a) / 3;
            }
            assert_eq!(z, 0);
        }
    }
    Columns {
        k,
        n: EXTRA,
        tr,
        groups: vec![1; k / 128 * EXTRA],
        scales: vec![1.; EXTRA],
    }
}
fn decode(row: &[u64]) -> Probe {
    assert_eq!(row.len(), EXTRA);
    std::array::from_fn(|h| {
        let d = &row[h * TRITS..(h + 1) * TRITS];
        // Each digit is a whole signed sum. Absolute radix-weighted sum
        // ≤ 17408*511*(3^20-1)/2, within i64.
        rem(d.iter().rev().fold(0i64, |s, &x| s * 3 + center(x)))
    })
}
fn linear(x: &[i16], r: &[Probe]) -> [i64; LANES] {
    assert_eq!(x.len(), r.len());
    let mut a = [0i64; LANES];
    for (&x, z) in x.iter().zip(r) {
        for h in 0..LANES {
            a[h] += x as i64 * z[h] as i64;
        }
    }
    a
}
fn verify(x: &[i16], y: &[u64], b: &[Probe], r: &[Probe], tag: Probe) -> bool {
    let mut a = linear(x, r);
    for (&v, coeff) in y.iter().zip(&b[..y.len()]) {
        if v >= P {
            return false;
        }
        for h in 0..LANES {
            let t = v * coeff[h] as u64;
            a[h] += ((t & P) + (t >> 31)) as i64;
        }
    }
    a.map(rem) == tag
}
fn main() {
    let mut file = File::open(std::env::args().nth(1).unwrap()).unwrap();
    let index = std::fs::read_to_string("index").unwrap();
    let key = from_os_rng();
    let b = probes(&key, 256, 34816);
    let mut tables = Vec::new();
    let start = Instant::now();
    let mut setup = 0.;
    let mut extra = 0;
    let mut bytes = 0;
    for (i, line) in index.lines().enumerate() {
        let c = columns(&mut file, line);
        let ((r, t, panel), s) = timed(|| {
            let r = probes(&key, i, c.k);
            let t = masked(&c, &b, &r);
            let panel = Matrix::new(encode(&t));
            (r, t, panel)
        });
        setup += s;
        let w = Matrix::new(c);
        assert!(w.col_l1() * 511 <= P / 2 && w.k <= 17408);
        extra += panel.bytes();
        bytes += w.bytes();
        tables.push((w, panel, r, t));
        if i % 32 == 31 {
            eprintln!(
                "loaded={} elapsed={:.3}",
                i + 1,
                start.elapsed().as_secs_f64()
            );
        }
    }
    assert_eq!(tables.len(), 256);
    eprintln!(
        "ready_s={:.6} auth_setup_s={setup:.6} base={bytes} extra={extra}",
        start.elapsed().as_secs_f64()
    );
    let mut times = [[0.; 3]; 7];
    let mut checked = [0; 7];
    let mut controls = 0;
    serve(|i, t, k, n, input| {
        let trial = t / 9;
        let on = MATCHED[trial];
        let (w, panel, r, tag_data) = &mut tables[i];
        w.toggle(panel, n, on);
        project_scaled(&w.scales, k, n, input, |x, rows| {
            assert!(x.iter().all(|v| (-511..=511).contains(v)));
            let v = x.iter().map(|&a| rem(a as i64) as u64).collect::<Vec<_>>();
            let (out, dt) = timed(|| w.scan_rows::<4>(&v, P));
            times[trial][0] += dt;
            assert_eq!(out.len(), rows * w.n);
            let mut y = Vec::with_capacity(rows * n);
            for (input, row) in x.chunks_exact(k).zip(out.chunks_exact(w.n)) {
                let z = &row[..n];
                if on {
                    let (tag, d) = timed(|| decode(&row[n..]));
                    times[trial][1] += d;
                    let (ok, d) = timed(|| verify(input, z, &b, r, tag));
                    times[trial][2] += d;
                    assert!(ok);
                    checked[trial] += 1;
                    if trial == 0 {
                        assert_eq!(tag, linear(input, tag_data).map(rem));
                        let mut forged = z.to_vec();
                        forged[n - 1] = (forged[n - 1] + 1) % P;
                        assert!(!verify(input, &forged, &b, r, tag));
                        let mut altered = tag;
                        altered[0] = (altered[0] + 1) % (P as u32);
                        assert!(!verify(input, z, &b, r, altered));
                        if i == 255 && t == 8 {
                            // Actual last matrix's three legal edits at input index 12.
                            assert_ne!(input[12], 0);
                            let mut other = z.to_vec();
                            for (j, d) in [(144, 1), (145, -2), (146, 1)] {
                                other[j] = rem(z[j] as i64 + 101 * d * input[12] as i64) as u64;
                            }
                            assert!(!verify(input, &other, &b, r, tag));
                            controls += 1;
                        }
                    }
                }
                y.extend(z.iter().copied().map(center));
            }
            y
        })
    });
    assert_eq!(controls, 1);
    for (i, on) in MATCHED.into_iter().enumerate() {
        assert_eq!(checked[i], if on { 2304 } else { 0 });
        let [scan, fold, verify] = times[i].map(|d| d * 1e3);
        eprintln!(
            "bench={i} rows={} scan_ms={scan:.3} fold_ms={fold:.3} verify_ms={verify:.3}",
            checked[i]
        );
    }
}
