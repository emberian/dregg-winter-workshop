// Include at the end of a scratch copy of cosnark_zoda.rs. See market-cosnark.md.
#[cfg(test)]
mod market_cost {
    use super::*;
    use crate::zoda::ZodaSecurityTarget;
    use std::{hint::black_box, time::Instant};

    // Separate build to keep atomic accounting off the timed path.
    #[cfg(count_heap)]
    mod heap {
        use std::alloc::{GlobalAlloc, Layout, System};
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        struct Meter;
        #[global_allocator]
        static M: Meter = Meter;
        pub static LIVE: AtomicUsize = AtomicUsize::new(0);
        pub static HIGH: AtomicUsize = AtomicUsize::new(0);
        pub static CALLS: AtomicUsize = AtomicUsize::new(0);
        unsafe impl GlobalAlloc for Meter {
            unsafe fn alloc(&self, l: Layout) -> *mut u8 {
                let p = unsafe { System.alloc(l) };
                if !p.is_null() {
                    CALLS.fetch_add(1, Relaxed);
                    HIGH.fetch_max(LIVE.fetch_add(l.size(), Relaxed) + l.size(), Relaxed);
                }
                p
            }
            unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
                unsafe { System.dealloc(p, l) };
                LIVE.fetch_sub(l.size(), Relaxed);
            }
        }
        pub fn begin() -> usize {
            let start = LIVE.load(Relaxed);
            HIGH.store(start, Relaxed);
            CALLS.store(0, Relaxed);
            start
        }
        pub fn end(start: usize) -> (usize, usize, usize) {
            (
                LIVE.load(Relaxed).saturating_sub(start),
                HIGH.load(Relaxed).saturating_sub(start),
                CALLS.load(Relaxed),
            )
        }
    }

    fn measure<T>(label: &str, f: impl FnOnce() -> T) -> T {
        #[cfg(count_heap)]
        let start = heap::begin();
        let t = Instant::now();
        let result = black_box(f());
        let us = t.elapsed().as_secs_f64() * 1e6;
        #[cfg(count_heap)]
        let counts = heap::end(start);
        #[cfg(not(count_heap))]
        let counts = (0, 0, 0);
        println!(
            "cost,{label},{us:.2},{},{},{}",
            counts.0, counts.1, counts.2
        );
        result
    }

    fn partials(
        net: &PairwiseMacNetwork,
        mat: &AuthVec,
        a: &[BinExt],
        b: &[BinExt],
        fast: bool,
    ) -> Vec<BinExt> {
        let mut out = Vec::with_capacity(a.len() + b.len());
        if fast {
            let (y, w) = mat.tensor_partials(a, b);
            for v in [&y, &w] {
                for i in 0..v.len {
                    out.push(net.open_and_verify(&v.get(i), None, None).unwrap());
                }
            }
        } else {
            for (rows, cols, weights, transpose) in
                [(a.len(), b.len(), b, false), (b.len(), a.len(), a, true)]
            {
                for i in 0..rows {
                    let mut acc = net.zero();
                    for (j, &weight) in weights.iter().enumerate() {
                        let k = if transpose {
                            j * rows + i
                        } else {
                            i * cols + j
                        };
                        acc.add_assign(&mat.get(k).scale(weight));
                    }
                    out.push(net.open_and_verify(&acc, None, None).unwrap());
                }
            }
        }
        out
    }

    #[test]
    fn profile_reuse() {
        for (rv, cv) in [(4, 4), (6, 7)] {
            let p = TensorZodaPlan::new(rv, cv, 2, 2, ZodaSecurityTarget::Qrom128).unwrap();
            let mut rng = SeatRng::from_fixed_seed_for_testing([6; 32]);
            let seats = 3;
            let mut rngs: Vec<_> = (0..seats)
                .map(|i| SeatRng::from_fixed_seed_for_testing([10 + i as u8; 32]))
                .collect();
            let net = PairwiseMacNetwork::new(seats, &mut rngs, vec![0]);
            let data: Vec<Vec<_>> = (0..seats)
                .map(|_| {
                    (0..p.total_data_words())
                        .map(|_| GF2_64(rng.next_u64()))
                        .collect()
                })
                .collect();
            for rep in 0..if cfg!(count_heap) { 1 } else { 6 } {
                println!("case,{rv},{cv},{rep}");
                let mat = measure("auth", || {
                    AuthVec::authenticate_gf64_rows(&net, &data, &mut rngs)
                });
                let states = measure("commit", || {
                    data.iter()
                        .map(|m| commit_zoda(&p, m).unwrap().1)
                        .collect::<Vec<_>>()
                });
                let mut tr = BinTranscript::new(b"market/cost");
                let queries: Vec<_> = (0..16)
                    .map(|_| {
                        let rows = draw_unique_zoda_samples(p.sample_rows, rv + 2, &mut tr);
                        let cols = draw_unique_zoda_samples(p.sample_cols, cv + 2, &mut tr);
                        let mut weights =
                            |n| eq_table(&(0..n).map(|_| rng.next_ext()).collect::<Vec<_>>());
                        (rows, cols, weights(rv), weights(cv))
                    })
                    .collect();
                let trees = |fast: bool, i: usize| {
                    let (rows, cols, _, _) = &queries[i];
                    states
                        .iter()
                        .map(|s| {
                            if fast {
                                s.sample_siblings(rows, cols)
                            } else {
                                open_zoda_seat_siblings(&p, s.data(), rows, cols)
                            }
                        })
                        .collect::<Vec<_>>()
                };
                let eval =
                    |fast: bool, i: usize| partials(&net, &mat, &queries[i].2, &queries[i].3, fast);
                if rep == 0 {
                    for i in 0..16 {
                        assert_eq!(trees(false, i), trees(true, i));
                        assert_eq!(eval(false, i), eval(true, i));
                    }
                }
                for count in [1, 4, 16] {
                    println!("reuse,{count}");
                    for fast in [rep % 2 == 0, rep % 2 != 0] {
                        measure(if fast { "cache" } else { "rebuild" }, || {
                            for i in 0..count {
                                black_box(trees(fast, i));
                            }
                        });
                        measure(if fast { "plane" } else { "scalar" }, || {
                            for i in 0..count {
                                black_box(eval(fast, i));
                            }
                        });
                    }
                }
            }
        }
    }
}
