//! Scoped-thread data parallelism on `std` alone.

use std::sync::OnceLock;

/// Worker threads: `DSIG_THREADS` if set, else the available parallelism.
pub fn threads() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("DSIG_THREADS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
            .max(1)
    })
}

/// Run `f(offset, chunk)` over contiguous chunks of `data` in parallel; chunks are at least
/// `min_chunk` long, so small inputs stay on the calling thread.
pub fn for_each_chunk_mut<T: Send>(data: &mut [T], min_chunk: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    let n = data.len();
    let workers = threads().min(n.div_ceil(min_chunk.max(1))).max(1);
    if workers == 1 {
        f(0, data);
        return;
    }
    let chunk = n.div_ceil(workers);
    std::thread::scope(|s| {
        for (k, part) in data.chunks_mut(chunk).enumerate() {
            let f = &f;
            s.spawn(move || f(k * chunk, part));
        }
    });
}

/// `(0..n).map(f).collect()` in parallel, in order.
pub fn map_range<R: Send>(n: usize, min_chunk: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    let mut out: Vec<Option<R>> = (0..n).map(|_| None).collect();
    for_each_chunk_mut(&mut out, min_chunk, |off, part| {
        for (k, o) in part.iter_mut().enumerate() {
            *o = Some(f(off + k));
        }
    });
    out.into_iter().map(|o| o.expect("every slot is written")).collect()
}

/// Reduce `(0..n)` in parallel: each worker folds a contiguous range with `f`, the partial
/// results are combined with `combine` in order.
pub fn fold_range<R: Send>(
    n: usize,
    min_chunk: usize,
    init: impl Fn() -> R + Sync,
    f: impl Fn(R, usize) -> R + Sync,
    combine: impl Fn(R, R) -> R,
) -> R {
    let workers = threads().min(n.div_ceil(min_chunk.max(1))).max(1);
    if workers == 1 {
        return (0..n).fold(init(), &f);
    }
    let chunk = n.div_ceil(workers);
    let parts: Vec<R> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|w| {
                let (f, init) = (&f, &init);
                s.spawn(move || (w * chunk..((w + 1) * chunk).min(n)).fold(init(), f))
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("worker panicked")).collect()
    });
    parts.into_iter().reduce(combine).unwrap_or_else(init)
}
