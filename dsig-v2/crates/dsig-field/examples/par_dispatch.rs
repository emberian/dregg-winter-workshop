//! What a `par` dispatch costs, and from what size a split pays.
//!
//! `cargo run --release -p dsig-field --example par_dispatch -- [reps]`, thread count from
//! `DSIG_THREADS`. Prints, per line, medians (and for `empty` the minimum) over `reps` calls
//! (default 2000):
//!
//! * `empty`: `for_each_chunk_mut` over one element per worker with nothing to do, back to back,
//!   and after a gap of serial work on the calling thread (20 us, 200 us, 2 ms), by which time
//!   idle workers may have gone to sleep;
//! * `assemble`: `threads` tasks that each wait for all the others to start, so the time until
//!   the last worker has joined (after the same gaps);
//! * `fold n`: a `fold_range` over `n` calls of an opaque function (about 30 ns each), split as finely
//!   as the pool allows (`min_chunk` 1), against the same fold on the calling thread: alternating
//!   with it (the workers idle for as long as the one-thread fold takes) and back to back. The
//!   first `n` at which the split wins is the grain below which a caller should not dispatch.

use std::hint::black_box;
use std::time::{Duration, Instant};

use dsig_field::par;

fn spin(gap: Duration) {
    let g = Instant::now();
    while g.elapsed() < gap {
        core::hint::spin_loop();
    }
}

fn stats(mut v: Vec<f64>) -> (f64, f64) {
    v.sort_by(f64::total_cmp);
    (v[v.len() / 2], v[0])
}

/// About 30 ns of work on `i`, behind a call the optimizer cannot see through, so both arms of
/// the comparison run the same machine code (inlined, the arms vectorize differently).
#[inline(never)]
fn work(i: usize) -> u64 {
    let mut x = i as u64 ^ 0x9e37_79b9_7f4a_7c15;
    for _ in 0..8 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
    }
    x
}

fn main() {
    let reps: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(2000);
    let t = par::threads();
    let mut buf = vec![0u64; t];
    // Warm the pool.
    for i in 0..100 {
        par::for_each_chunk_mut(&mut buf, 1, |off, part| part[0] = (off + i) as u64);
    }
    for gap_us in [0u64, 20, 200, 2000] {
        let gap = Duration::from_micros(gap_us);
        let r = if gap_us >= 2000 { reps / 4 } else { reps };
        let mut samples = Vec::with_capacity(r);
        for i in 0..r {
            spin(gap);
            let s = Instant::now();
            par::for_each_chunk_mut(&mut buf, 1, |off, part| part[0] = (off + i) as u64);
            samples.push(s.elapsed().as_secs_f64() * 1e6);
        }
        let (med, min) = stats(samples);
        println!("threads {t} empty gap {gap_us:>4} us: median {med:8.2} us, min {min:8.2} us");
    }
    // Team assembly: `threads` tasks that each wait until all have started (a task that waits
    // more than 50 ms gives up), so the time is how long the last worker takes to join.
    for gap_us in [0u64, 200, 2000] {
        let gap = Duration::from_micros(gap_us);
        let r = if gap_us >= 2000 { reps / 4 } else { reps };
        let mut samples = Vec::with_capacity(r);
        let mut gave_up = 0usize;
        for _ in 0..r {
            spin(gap);
            let arrived = std::sync::atomic::AtomicUsize::new(0);
            let late = std::sync::atomic::AtomicUsize::new(0);
            let s = Instant::now();
            par::for_each_worker(t, |_| {
                arrived.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let w = Instant::now();
                while arrived.load(std::sync::atomic::Ordering::SeqCst) < t {
                    if w.elapsed() > Duration::from_millis(50) {
                        late.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        return;
                    }
                    core::hint::spin_loop();
                }
            });
            samples.push(s.elapsed().as_secs_f64() * 1e6);
            gave_up += late.into_inner().min(1);
        }
        let (med, min) = stats(samples);
        println!("threads {t} assemble gap {gap_us:>4} us: median {med:8.2} us, min {min:8.2} us, gave up {gave_up}/{r}");
    }
    for log_n in [8usize, 10, 12, 14, 16, 18, 20] {
        let n = 1usize << log_n;
        let r = (reps >> (log_n.saturating_sub(10))).max(20);
        let split = || black_box(par::fold_range(black_box(n), 1, || 0u64, |a, i| a ^ work(i), |a, b| a ^ b));
        let (mut after_s, mut seq_s, mut hot_s) = (Vec::with_capacity(r), Vec::with_capacity(r), Vec::with_capacity(r));
        for _ in 0..r {
            let s = Instant::now();
            split();
            after_s.push(s.elapsed().as_secs_f64() * 1e6);
            let s = Instant::now();
            black_box((0..black_box(n)).fold(0u64, |a, i| a ^ work(i)));
            seq_s.push(s.elapsed().as_secs_f64() * 1e6);
        }
        for _ in 0..r {
            let s = Instant::now();
            split();
            hot_s.push(s.elapsed().as_secs_f64() * 1e6);
        }
        let ((am, _), (sm, _), (hm, _)) = (stats(after_s), stats(seq_s), stats(hot_s));
        println!(
            "threads {t} fold n 2^{log_n:<2}: one thread {sm:9.2} us; split after it {am:9.2} us ({:.2}x), back to back {hm:9.2} us ({:.2}x)",
            sm / am,
            sm / hm
        );
    }
}
