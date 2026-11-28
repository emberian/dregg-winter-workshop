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

/// `(0..n).map(f).collect()` in parallel, in order, written straight into the output buffer.
///
/// If `f` panics the panic propagates out of the scope before the length is set, so the
/// already-written values are leaked (never dropped, never read) and the buffer is freed empty.
pub fn map_range<R: Send>(n: usize, min_chunk: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    let mut out: Vec<R> = Vec::with_capacity(n);
    for_each_chunk_mut(&mut out.spare_capacity_mut()[..n], min_chunk, |off, part| {
        for (k, slot) in part.iter_mut().enumerate() {
            slot.write(f(off + k));
        }
    });
    // SAFETY: `for_each_chunk_mut` returned normally, so its chunks (which tile `0..n`) were all
    // visited and every slot in `0..n` was initialized exactly once by `slot.write`.
    unsafe { out.set_len(n) };
    out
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
