// Buyer-local control. Reuse the epoch27 benchmark's private projection checks,
// model parser and exact worker scan. Only worker(w, &q) is delegated logically.
// This is one trusted process and no network; the driver's pipe is buyer-only.
#[allow(dead_code)]
mod local {
    include!("../../scripts/epoch27/stock.rs");

    // No worker transport. This control sends clear inputs only into the local
    // scan to measure the effect of retaining the expanded trit-plane layout.
    pub fn local_control() {
        let mut f = File::open(std::env::args_os().nth(1).unwrap()).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        let (matrices, load) = timed(|| {
            index
                .lines()
                .map(|line| Matrix::new(columns(&mut f, line)))
                .collect::<Vec<_>>()
        });
        assert_eq!(matrices.len(), 256);
        assert!(matrices.iter().all(|w| w.col_l1() * 511 <= P / 2));
        eprintln!("control load={load:.4}");
        serve(|i, _, k, n, x| {
            let w = &matrices[i];
            project(w, k, n, x, |a, _| {
                a.chunks_exact(k)
                    .flat_map(|row| {
                        let v: Vec<_> = row
                            .iter()
                            .map(|&x| (x as i64).rem_euclid(P as i64) as u32)
                            .collect();
                        worker(w, &v).into_iter().map(|z| {
                            if z > P as u32 / 2 {
                                z as i64 - P as i64
                            } else {
                                z as i64
                            }
                        })
                    })
                    .collect()
            })
        })
    }

    pub fn run() {
        let mut file = File::open(std::env::args_os().nth(1).unwrap()).unwrap();
        let idx = std::fs::read_to_string("index").unwrap();
        assert_eq!(idx.lines().count(), 256);
        let start = Instant::now();
        let mut matrices = Vec::new();
        let mut checks = Vec::new();
        let mut pads = Vec::new();
        let (mut load, mut setup, mut fill) = (0., 0., 0.);
        let (mut check_bytes, mut inventory_bytes) = (0, 0);
        for (i, line) in idx.lines().enumerate() {
            let (c, d) = timed(|| columns(&mut file, line));
            load += d;
            let (check, d) = timed(|| Check::new(&c));
            setup += d;
            let (w, d) = timed(|| Matrix::new(c));
            load += d;
            assert!(w.col_l1() * 511 <= P / 2);
            let (queue, d) = timed(|| (0..9).map(|t| supply(&w, i, t, 0)).collect::<VecDeque<_>>());
            fill += d;
            check_bytes += (w.n + w.k) * CHECKS * 4;
            inventory_bytes += 9 * (32 + w.n * 4);
            checks.push(check);
            pads.push(queue);
            matrices.push(w);
            if i % 32 == 31 {
                eprintln!(
                    "offline {} load={load:.4} setup={setup:.4} fill={fill:.4}",
                    i + 1
                );
            }
        }
        eprintln!(
            "ready elapsed={:.4} check_bytes={check_bytes} inventory_bytes={inventory_bytes}",
            start.elapsed().as_secs_f64()
        );
        let (mut scan, mut online, mut wire) = (0., 0., 0usize);
        serve(|i, t, k, n, x| {
            let w = &matrices[i];
            assert_eq!(pads[i].len() + t, 9);
            let (result, dt) = timed(|| {
                project(w, k, n, x, |a, _| {
                    let mut y = vec![];
                    for (dr, row) in a.chunks_exact(k).enumerate() {
                        let packet = pads[i].pop_front().expect("one-use buyer stock exhausted");
                        let r = expand(&packet.seed, i, t + dr, 0, k);
                        let q: Vec<_> = row
                            .iter()
                            .zip(r)
                            .map(|(&v, m)| (v as i64 + m as i64).rem_euclid(P as i64) as u32)
                            .collect();
                        let (answer, d) = timed(|| worker(w, &q));
                        scan += d;
                        wire += 4 * (k + n);
                        assert!(checks[i].valid(&q, &answer), "bad worker answer");
                        for (b, m) in answer.into_iter().zip(packet.correction) {
                            let z = (b as i64 - m as i64).rem_euclid(P as i64);
                            y.push(if z > (P / 2) as i64 { z - P as i64 } else { z });
                        }
                    }
                    y
                })
            });
            online += dt;
            if i == 255 {
                eprintln!(
                    "rows={} scan={scan:.4} online={online:.4} wire={wire}",
                    t + x.len() / k
                );
            }
            result
        });
        assert!(pads.iter().all(VecDeque::is_empty));
        assert_eq!(wire, 218234880);
        eprintln!("PASS buyer-only stock depleted");
    }
}
fn main() {
    if std::env::args().nth(2).as_deref() == Some("--local-control") {
        local::local_control();
    } else {
        local::run();
    }
}
