//! Fold each use of W into one running equation. This benchmark assumes
//! an observer sees the real quantized x and y, choosing each challenge
//! after the row is fixed. The provider and observer are colocated here.
//! The closing computation is public arithmetic, not a transferable proof.
#[allow(dead_code)]
mod bench {
    include!("stock.rs");
    struct Fold {
        x: Vec<u32>,
        y: Vec<u32>,
        count: usize,
    }
    fn add_row(dst: &mut [u32], row: &[u64], c: u64) {
        assert_eq!(dst.len(), row.len());
        for (v, &a) in dst.iter_mut().zip(row) {
            *v = ((*v as u64 + c * a) % P) as u32;
        }
    }
    fn run_close(w: &Matrix, fold: &Fold) -> Vec<u64> {
        let x: Vec<_> = fold.x.iter().map(|&a| a as u64).collect();
        w.scan::<4>(&x, P)
    }
    pub fn run() {
        let mut file = File::open(&std::env::args().nth(1).unwrap()).unwrap();
        let ws: Vec<_> = std::fs::read_to_string("index")
            .unwrap()
            .lines()
            .map(|s| Matrix::new(columns(&mut file, s)))
            .collect();
        assert_eq!(ws.len(), 256);
        assert!(ws.iter().all(|w| w.col_l1() * 511 <= P / 2));
        let mut folds: Vec<_> = ws
            .iter()
            .map(|w| Fold {
                x: vec![0; w.k],
                y: vec![0; w.n],
                count: 0,
            })
            .collect();
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"epoch27/rolling/v1").absorb(&from_os_rng());
        let mut rng = h.reader();
        let (mut scan, mut updates) = (0., 0.);
        let mut last_c = 0;
        serve(|i, t, k, n, x| {
            project(&ws[i], k, n, x, |a, rows| {
                assert!(t + rows <= 9);
                assert!(a.iter().all(|&v| (-511..=511).contains(&v)));
                let v: Vec<_> = a
                    .iter()
                    .map(|&u| (u as i64).rem_euclid(P as i64) as u64)
                    .collect();
                let (y, d) = timed(|| ws[i].scan_rows::<4>(&v, P));
                scan += d;
                let start = Instant::now();
                let fold = &mut folds[i];
                assert_eq!(fold.count, t);
                for (row, ans) in v.chunks_exact(k).zip(y.chunks_exact(n)) {
                    let c = rng.next_below(P - 1) + 1;
                    add_row(&mut fold.x, row, c);
                    add_row(&mut fold.y, ans, c);
                    fold.count += 1;
                    if i == 255 {
                        last_c = c;
                    }
                }
                updates += start.elapsed().as_secs_f64();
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
        let bytes: usize = folds.iter().map(|f| 4 * (f.x.len() + f.y.len())).sum();
        let start = Instant::now();
        for (i, (w, fold)) in ws.iter().zip(&folds).enumerate() {
            assert_eq!(fold.count, 9);
            let expected = run_close(w, fold);
            assert!(expected
                .iter()
                .map(|&v| v as u32)
                .eq(fold.y.iter().copied()));
            if i == 255 {
                // Effect on the fold of changing the final y by the three
                // observed deltas. A *single* changed row cannot cancel.
                let mut tampered = fold.y.clone();
                for (j, d) in [(144, -2121i64), (145, 4242), (146, -2121)] {
                    tampered[j] =
                        (tampered[j] as i64 + last_c as i64 * d).rem_euclid(P as i64) as u32;
                }
                assert_ne!(tampered, fold.y);
            }
        }
        eprintln!("folded_rows=2304 equations=256 coefficient_bytes={bytes} scan_s={scan:.6} updates_s={updates:.6} close_s={:.6} changed_final_row=rejected",start.elapsed().as_secs_f64());
    }
}
fn main() {
    bench::run();
}
