// Per-matrix masked verifier preprocessing. Run like random_pilot.rs.
// One OS seed per independent setup. The verifier alone computes Wb from
// authenticated model weights and publishes t = Wb + r. The provider tags
// each row with x·t. Verification needs x,y and a scalar tag, not Wb or t.
//
// Roles are co-located for measurement. The real verifier must independently
// establish x, enforce the execution order, and keep its key and intermediate
// checks secret. A tag is linear and replayable for the same x. It does not
// establish provenance, freshness, nonlinear transitions or output selection.
// A single hidden ideal prefix gives only 1/P error against fixed bad rows.
// Never reuse a pilot/mask pair across weight versions.
#[allow(dead_code)]
mod bench {
    include!("stock.rs");
    const N: usize = 34816;

    type Key = [u8; 32];
    // Domain-separated streams under this setup's fresh key. Use both
    // 32-bit halves of each XOF lane with exact rejection at P.
    fn words(key: &Key, role: u64, matrix: usize) -> impl Iterator<Item = u32> {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"epoch27/masked-pilot/v1")
            .absorb(key)
            .absorb_u64(role)
            .absorb_u64(matrix as u64);
        let mut r = h.reader();
        std::iter::repeat_with(move || r.next_u64())
            .flat_map(|v| [(v & P) as u32, ((v >> 32) & P) as u32])
            .filter(|&v| v < P as u32)
    }
    fn pilot(key: &Key) -> Vec<u32> {
        words(key, 0, 0).take(N).collect()
    }
    fn masked(c: &Columns, key: &Key, i: usize, b: &[u32]) -> Vec<u32> {
        let mut t = channel(c, b);
        for (v, r) in t.iter_mut().zip(words(key, 1, i)) {
            *v = add(*v, r);
        }
        t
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

    // 511 * 17408 * P < 2^55. Inputs are the same signed 10-bit
    // quantizations as the ordinary projection kernels.
    fn dot(x: &[i16], v: impl Iterator<Item = u32>) -> i64 {
        x.iter().zip(v).map(|(&a, r)| a as i64 * r as i64).sum()
    }
    fn tag(t: &[u32], x: &[i16]) -> u32 {
        assert_eq!(x.len(), t.len());
        residue(dot(x, t.iter().copied()))
    }
    fn verify(
        key: &Key,
        i: usize,
        x: &[i16],
        y: &[u64],
        tau: u32,
        mut pilot: impl Iterator<Item = u32>,
    ) -> bool {
        if tau as u64 >= P || y.iter().any(|&v| v >= P) {
            return false;
        }
        let mut sum = dot(x, words(key, 1, i));
        for &v in y {
            let Some(b) = pilot.next() else { return false };
            let z = v * b as u64;
            sum += ((z & P) + (z >> 31)) as i64;
        }
        residue(sum) == tau
    }
    fn controls(file: &mut File, line: &str, t: &[u32], key: &Key, x: &[i16], y: &[u64]) {
        let tau = tag(t, x);
        let valid = |i, ans: &[u64], tag| verify(key, i, x, ans, tag, words(key, 0, 0));
        assert!(valid(255, y, tau));
        assert!(!verify(
            key,
            255,
            x,
            y,
            tau,
            words(key, 0, 0).take(y.len() - 1)
        ));
        assert!(!valid(255, y, add(tau, 1)));
        assert!(!valid(255, y, P as u32));
        assert!(!valid(251, y, tau));
        let fresh = from_os_rng();
        assert!(!verify(&fresh, 255, x, y, tau, words(&fresh, 0, 0)));
        // Change three legal trits as in syndrome.rs.
        let mut c = columns(file, line);
        for (j, delta) in [(144, 1), (145, -2), (146, 1)] {
            assert_eq!(c.groups[j * (c.k / 128)], 101);
            let v = &mut c.tr[j * c.k + 12];
            *v += delta;
            assert!((-1..=1).contains(v));
        }
        // Deliberately publish a second t with the identical pad and b.
        // A provider now knows (W'-W)b by subtraction, and can translate
        // the old tag into a valid tag for the incorrect result.
        let reused = masked(&c, key, 255, &pilot(key));
        let independent = masked(&c, &fresh, 255, &pilot(&fresh));
        assert_eq!(reused.iter().zip(t).filter(|(a, b)| a != b).count(), 1);
        let w = Matrix::new(c);
        assert!(w.col_l1() * 511 <= P / 2);
        let v: Vec<_> = x.iter().map(|&z| residue(z as i64) as u64).collect();
        let changed = w.scan_rows::<4>(&v, P);
        assert_eq!(changed.iter().zip(y).filter(|(a, b)| a != b).count(), 3);
        assert!(!valid(255, &changed, tau));
        let leaked = residue(reused[12] as i64 - t[12] as i64);
        let forged = residue(tau as i64 + x[12] as i64 * leaked as i64);
        assert_eq!(forged, tag(&reused, x));
        assert!(valid(255, &changed, forged));
        assert!(!valid(255, &changed, tag(&independent, x)));
        assert!(verify(
            &fresh,
            255,
            x,
            &changed,
            tag(&independent, x),
            words(&fresh, 0, 0)
        ));
    }

    pub fn run() {
        let mut file = File::open(std::env::args().nth(1).unwrap()).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        assert_eq!(index.lines().count(), 256);
        let key = from_os_rng();
        let (b, mut setup) = timed(|| pilot(&key));
        let mut pack = 0.;
        let mut weights = vec![];
        let mut public = vec![];
        for (i, line) in index.lines().enumerate() {
            let (c, d) = timed(|| columns(&mut file, line));
            pack += d;
            let (t, d) = timed(|| masked(&c, &key, i, &b));
            setup += d;
            let (w, d) = timed(|| Matrix::new(c));
            pack += d;
            assert!(w.col_l1() * 511 <= P / 2);
            weights.push(w);
            public.push(t);
        }
        drop(b);
        let public_bytes = public.iter().map(|v| v.len() * 4).sum::<usize>();
        let (cached, cache_s) = timed(|| pilot(&key));
        eprintln!("masked decode_pack_s={pack:.4} setup_s={setup:.4} public_bytes={public_bytes} verifier_seed_bytes={} optional_prefix_bytes={} cache_s={cache_s:.6}",key.len(),cached.len()*4);
        let mut seen = 0usize;
        let (mut scan, mut tags, mut streaming, mut caching, mut control) = (0., 0., 0., 0., None);
        let mut previous = None;
        serve(|i, t, k, n, x| {
            let w = &weights[i];
            project(w, k, n, x, |a, rows| {
                assert!(t + rows <= 9 && a.iter().all(|&z| (-511..=511).contains(&z)));
                let v: Vec<_> = a.iter().map(|&z| residue(z as i64) as u64).collect();
                let (y, d) = timed(|| w.scan_rows::<4>(&v, P));
                scan += d;
                assert_eq!(y.len(), rows * n);
                for (row, (x, ans)) in a.chunks_exact(k).zip(y.chunks_exact(n)).enumerate() {
                    let (tau, d) = timed(|| tag(&public[i], x));
                    tags += d;
                    let (ok, d) = timed(|| verify(&key, i, x, ans, tau, words(&key, 0, 0)));
                    streaming += d;
                    assert!(ok, "streaming verification failed");
                    let (ok, d) =
                        timed(|| verify(&key, i, x, ans, tau, cached[..n].iter().copied()));
                    caching += d;
                    assert!(ok, "cached verification failed");
                    seen += 1;
                    if i == 255 && t + row == 7 {
                        previous = Some(tau);
                    }
                    if i == 255 && t + row == 8 {
                        let (_, d) = timed(|| {
                            assert!(!verify(
                                &key,
                                i,
                                x,
                                ans,
                                previous.unwrap(),
                                words(&key, 0, 0)
                            ));
                            controls(
                                &mut file,
                                index.lines().last().unwrap(),
                                &public[i],
                                &key,
                                x,
                                ans,
                            );
                        });
                        control = Some(d);
                    }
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
        eprintln!("masked rows={seen} tag_bytes={} scan_s={scan:.6} tag_s={tags:.6} seed_only_s={streaming:.6} cached_s={caching:.6} controls_s={:.6} trits=reject stale=reject wrong_matrix=reject wrong_key=reject reused_mask_forgery=accept fresh_mask_forgery=reject",4*seen,control.unwrap());
    }
    include!("matched.rs");

    // This local control alternates checking inside the same process so
    // allocation, weight layout, prompt and IPC stay fixed across both arms.
    pub fn paired() {
        let mut f = File::open(std::env::args().nth(1).unwrap()).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        let mut tables = vec![];
        let key = from_os_rng();
        let b = pilot(&key);
        let mut prep = 0.;
        let t0 = Instant::now();
        for (i, line) in index.lines().enumerate() {
            let c = columns(&mut f, line);
            let (tags, d) = timed(|| masked(&c, &key, i, &b));
            prep += d;
            let w = Matrix::new(c);
            assert!(w.col_l1() * 511 <= P / 2);
            tables.push((w, tags));
        }
        assert_eq!(tables.len(), 256);
        eprintln!(
            "ready_s={:.6} helper_setup_s={prep:.6}",
            t0.elapsed().as_secs_f64()
        );
        let mut counts = [0; 7];
        let mut times = [[0.; 2]; 7];
        serve(|i, t, k, n, x| {
            let (w, public) = &tables[i];
            let trial = t / 9;
            project(w, k, n, x, |a, rows| {
                assert_eq!(rows, if t % 9 == 0 { 5 } else { 1 });
                assert!(a.iter().all(|z| (-511..=511).contains(z)));
                let v: Vec<_> = a.iter().map(|&u| residue(u as i64) as u64).collect();
                let (y, dt) = timed(|| w.scan_rows::<4>(&v, P));
                times[trial][0] += dt;
                if MATCHED[trial] {
                    let now = Instant::now();
                    for (row, ans) in a.chunks_exact(k).zip(y.chunks_exact(n)) {
                        let tau = tag(public, row);
                        assert!(verify(&key, i, row, ans, tau, b[..n].iter().copied()));
                        counts[trial] += 1;
                    }
                    times[trial][1] += now.elapsed().as_secs_f64();
                }
                y.into_iter()
                    .map(|v| {
                        if v > P / 2 {
                            v as i64 - P as i64
                        } else {
                            v as i64
                        }
                    })
                    .collect()
            })
        });
        for (i, checking) in MATCHED.into_iter().enumerate() {
            assert_eq!(counts[i], if checking { 2304 } else { 0 });
            eprintln!(
                "trial={i} checked_rows={} scan_ms={:.3} tag_verify_ms={:.3}",
                counts[i],
                times[i][0] * 1000.,
                times[i][1] * 1000.
            );
        }
    }
}
fn main() {
    if std::env::args().nth(2).as_deref() == Some("paired") {
        bench::paired()
    } else {
        bench::run();
    }
}
