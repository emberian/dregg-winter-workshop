// One untrusted, stateless scan worker. No external supplier. Only the buyer
// creates the pad seeds, their images and the secret projection checks.
mod sandbox;
#[allow(dead_code)]
mod client {
    include!("stock.rs");
    pub fn scan(path: &str) {
        let mut f = File::open(path).unwrap();
        let layers: Vec<_> = std::fs::read_to_string("index")
            .unwrap()
            .lines()
            .map(|s| Matrix::new(columns(&mut f, s)))
            .collect();
        assert_eq!(layers.len(), 256);
        let mut rx = BufReader::new(std::io::stdin().lock());
        let mut tx = BufWriter::new(std::io::stdout().lock());
        tx.write_all(b"SCANM031").unwrap();
        tx.flush().unwrap();
        loop {
            let mut h = [0; 2];
            if rx.read(&mut h[..1]).unwrap() == 0 {
                break;
            }
            rx.read_exact(&mut h[1..]).unwrap();
            let w = &layers[h[0] as usize];
            let rows = h[1] as usize;
            assert!((1..=5).contains(&rows));
            let mut data = vec![0; 4 * w.k * rows];
            rx.read_exact(&mut data).unwrap();
            let q: Vec<_> = data
                .chunks_exact(4)
                .map(|a| u32::from_le_bytes(a.try_into().unwrap()) as u64)
                .collect();
            for v in w.scan_rows::<4>(&q, P) {
                tx.write_all(&(v as u32).to_le_bytes()).unwrap();
            }
            tx.flush().unwrap();
        }
    }
    include!("matched.rs");
    pub fn run(model: &str, mixer: bool, paired: bool) {
        let requests = if paired {
            MATCHED.iter().filter(|&&v| v).count()
        } else {
            1
        };
        let slots = requests * 9;
        let mut child = super::sandbox::isolated_worker(model, "worker");
        let mut tx = BufWriter::new(child.stdin.take().unwrap());
        let mut rx = BufReader::new(child.stdout.take().unwrap());
        let mut file = File::open(model).unwrap();
        let idx = std::fs::read_to_string("index").unwrap();
        assert_eq!(idx.lines().count(), 256);
        let mut tables = vec![];
        let mut scales = vec![];
        let mut checks = vec![];
        let mut stock = vec![];
        let mut setup = [0.; 3];
        let start = Instant::now();
        for (i, line) in idx.lines().enumerate() {
            let (c, load) = timed(|| columns(&mut file, line));
            let local = mixer && i % 4 == 1;
            let (check, prep) = timed(|| (!local).then(|| Check::new(&c)));
            let (w, pack) = timed(|| Matrix::new(c));
            assert!(w.col_l1() * 511 <= P / 2);
            let (q, fill) = timed(|| {
                (0..if local { 0 } else { slots })
                    .map(|t| supply(&w, i, t, 0))
                    .collect::<VecDeque<_>>()
            });
            stock.push(q);
            checks.push(check);
            scales.push(w.scales.clone());
            tables.push((local || paired).then_some(w));
            setup[0] += load + pack;
            setup[1] += prep;
            setup[2] += fill;
        }
        let mut b = [0; 8];
        rx.read_exact(&mut b).unwrap();
        assert_eq!(&b, b"SCANM031");
        eprintln!(
            "buyer prep={setup:?} ready={:.4}",
            start.elapsed().as_secs_f64()
        );
        let mut calls = 0;
        let mut sent = 0;
        let mut received = 0;
        serve(|i, t, k, n, x| {
            project_scaled(&scales[i], k, n, x, |a, rows| {
                let center = |z: u64| {
                    if z > P / 2 {
                        z as i64 - P as i64
                    } else {
                        z as i64
                    }
                };
                assert!(a.iter().all(|&v| (-511..=511).contains(&v)));
                // An unmasked row stays inside the buyer. The worker never
                // receives the reference inputs, not even during the paired run.
                let clear = if paired {
                    !MATCHED[t / 9]
                } else {
                    mixer && i % 4 == 1
                };
                if clear {
                    let w = tables[i].as_ref().unwrap();
                    let v: Vec<_> = a
                        .iter()
                        .map(|&x| (x as i64).rem_euclid(P as i64) as u64)
                        .collect();
                    return w.scan_rows::<4>(&v, P).into_iter().map(center).collect();
                }
                let slot = if paired {
                    9 * MATCHED[..t / 9].iter().filter(|&&v| v).count() + t % 9
                } else {
                    t
                };
                assert_eq!(stock[i].len() + slot, slots);
                let mut masked = Vec::with_capacity(k * rows);
                let mut corrections = Vec::with_capacity(rows);
                for (dr, row) in a.chunks_exact(k).enumerate() {
                    let packet = stock[i].pop_front().expect("mask exhausted");
                    let r = expand(&packet.seed, i, slot + dr, 0, k);
                    masked.extend(
                        row.iter()
                            .zip(r)
                            .map(|(&x, m)| (m as i64 + x as i64).rem_euclid(P as i64) as u32),
                    );
                    corrections.push(packet.correction);
                }
                tx.write_all(&[i as u8, rows as u8]).unwrap();
                for m in &masked {
                    tx.write_all(&m.to_le_bytes()).unwrap();
                }
                tx.flush().unwrap();
                let mut data = vec![0; 4 * n * rows];
                rx.read_exact(&mut data).unwrap();
                sent += 2 + masked.len() * 4;
                received += data.len();
                calls += 1;
                let response: Vec<_> = data
                    .chunks_exact(4)
                    .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
                    .collect();
                let check = checks[i].as_ref().unwrap();
                for (q, r) in masked.chunks_exact(k).zip(response.chunks_exact(n)) {
                    assert!(check.valid(q, r), "scan verification failed at {i}");
                }
                response
                    .into_iter()
                    .zip(corrections.into_iter().flatten())
                    .map(|(z, m)| center((z as u64 + P - m as u64) % P))
                    .collect()
            })
        });
        drop(tx);
        assert!(child.wait().unwrap().success());
        assert!(stock.iter().all(|q| q.is_empty()));
        assert_eq!(calls, if mixer { 960 } else { 1280 * requests });
        eprintln!(
            "verified scan calls={calls} sent={sent} received={received} mixer_local={mixer}"
        );
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    if sandbox::preflight(&args) {
        return;
    }
    match args.get(2).map(String::as_str) {
        Some("worker") => {
            assert_eq!(args.len(), 3);
            client::scan(&args[1]);
        }
        Some("paired") => client::run(&args[1], false, true),
        Some("mixer") | None => client::run(&args[1], args.len() > 2, false),
        _ => panic!("expected [mixer|paired]"),
    }
}
