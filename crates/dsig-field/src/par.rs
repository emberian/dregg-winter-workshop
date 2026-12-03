//! Data parallelism: a persistent `rayon` thread pool under `std`; without it every operation
//! runs sequentially on the calling thread, so no-`std` targets (Solana SBF, embedded) compile
//! the same call sites unchanged.
//!
//! Under `std`, honors `DSIG_THREADS` first, then `RAYON_NUM_THREADS`, then
//! `std::thread::available_parallelism`.

#[cfg(feature = "std")]
mod imp {
    use std::sync::OnceLock;

    use rayon::prelude::*;

    /// Worker thread count: `DSIG_THREADS` if set and > 0, else `RAYON_NUM_THREADS` if set and > 0,
    /// else the system's available parallelism (at least 1).
    pub fn threads() -> usize {
        static N: OnceLock<usize> = OnceLock::new();
        *N.get_or_init(|| {
            // `wasm32` has no OS threads: every call site takes its sequential path.
            if cfg!(target_arch = "wasm32") {
                return 1;
            }
            std::env::var("DSIG_THREADS")
                .ok()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&n| n > 0)
                .or_else(|| {
                    std::env::var("RAYON_NUM_THREADS")
                        .ok()
                        .and_then(|s| s.parse::<usize>().ok())
                        .filter(|&n| n > 0)
                })
                .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
                .max(1)
        })
    }

    /// Shared persistent thread pool sized to [`threads`].
    pub fn pool() -> &'static rayon::ThreadPool {
        static POOL: OnceLock<rayon::ThreadPool> = OnceLock::new();
        POOL.get_or_init(|| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads())
                .thread_name(|i| format!("dsig-worker-{i}"))
                .build()
                .expect("failed to build dsig rayon thread pool")
        })
    }

    /// Execute `op` inside the shared persistent thread pool.
    #[inline]
    pub fn install<R: Send>(op: impl FnOnce() -> R + Send) -> R {
        if threads() <= 1 {
            op()
        } else {
            pool().install(op)
        }
    }

    /// Run two closures concurrently on the shared persistent thread pool.
    #[inline]
    pub fn join<A: Send, B: Send>(a: impl FnOnce() -> A + Send, b: impl FnOnce() -> B + Send) -> (A, B) {
        if threads() <= 1 {
            (a(), b())
        } else {
            pool().join(a, b)
        }
    }

    /// Run `f(offset, chunk)` over contiguous chunks of `data` in parallel; chunks are at least
    /// `min_chunk` long, so small inputs stay on the calling thread without pool dispatch overhead.
    pub fn for_each_chunk_mut<T: Send>(data: &mut [T], min_chunk: usize, f: impl Fn(usize, &mut [T]) + Sync) {
        let n = data.len();
        let workers = threads().min(n.div_ceil(min_chunk.max(1))).max(1);
        if workers == 1 {
            f(0, data);
            return;
        }
        let chunk = n.div_ceil(workers);
        pool().install(|| {
            data.par_chunks_mut(chunk).enumerate().for_each(|(k, part)| {
                f(k * chunk, part);
            });
        });
    }

    /// Like [`for_each_chunk_mut`], keeping every chunk offset and interior boundary a multiple of
    /// `align` elements (`align >= 1`).
    pub fn for_each_aligned_chunk_mut<T: Send>(
        data: &mut [T],
        align: usize,
        min_units: usize,
        f: impl Fn(usize, &mut [T]) + Sync,
    ) {
        assert!(align >= 1);
        let units = data.len().div_ceil(align);
        let workers = threads().min(units.div_ceil(min_units.max(1))).max(1);
        if workers <= 1 || units <= 1 {
            if !data.is_empty() {
                f(0, data);
            }
            return;
        }
        let chunk = units.div_ceil(workers) * align;
        pool().install(|| {
            data.par_chunks_mut(chunk).enumerate().for_each(|(k, part)| {
                f(k * chunk, part);
            });
        });
    }

    /// `(0..n).map(f).collect()` in parallel, in order, written straight into the output buffer.
    ///
    /// If `f` panics the panic propagates out of the scope before the length is set, so the
    /// already-written values are leaked (never dropped, never read) and the buffer is freed empty.
    #[cfg(feature = "alloc")]
    pub fn map_range<R: Send>(n: usize, min_chunk: usize, f: impl Fn(usize) -> R + Sync) -> alloc::vec::Vec<R> {
        let mut out: alloc::vec::Vec<R> = alloc::vec::Vec::with_capacity(n);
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
        let parts: alloc::vec::Vec<R> = pool().install(|| {
            (0..workers)
                .into_par_iter()
                .map(|w| (w * chunk..((w + 1) * chunk).min(n)).fold(init(), &f))
                .collect()
        });
        parts.into_iter().reduce(combine).unwrap_or_else(init)
    }

    /// Run `f(worker_idx)` across `workers` tasks concurrently on the persistent pool.
    pub fn for_each_worker(workers: usize, f: impl Fn(usize) + Sync) {
        let w = workers.max(1);
        if w == 1 {
            f(0);
            return;
        }
        pool().install(|| {
            (0..w).into_par_iter().for_each(|i| f(i));
        });
    }

    /// Parallelize jointly across `(block, butterfly_segment)` for radix-2 DIF/DIT stages where each
    /// `block_len`-element block splits into `(lo, hi)` halves of length `block_len / 2`.
    pub fn for_each_block_pair_mut<T: Send>(
        data: &mut [T],
        block_len: usize,
        min_butterflies: usize,
        f: impl Fn(usize, &mut [T], &mut [T]) + Sync,
    ) {
        let half = block_len / 2;
        let total_butterflies = data.len() / 2;
        let workers = threads().min(total_butterflies.div_ceil(min_butterflies.max(1))).max(1);
        if workers == 1 {
            for block in data.chunks_exact_mut(block_len) {
                let (lo, hi) = block.split_at_mut(half);
                f(0, lo, hi);
            }
            return;
        }
        let seg = total_butterflies.div_ceil(workers).min(half).max(1);
        pool().install(|| {
            data.par_chunks_exact_mut(block_len).for_each(|block| {
                let (lo, hi) = block.split_at_mut(half);
                lo.par_chunks_mut(seg)
                    .zip(hi.par_chunks_mut(seg))
                    .enumerate()
                    .for_each(|(k, (lp, hp))| f(k * seg, lp, hp));
            });
        });
    }
}

#[cfg(not(feature = "std"))]
mod imp {
    /// Sequential fallback: one worker, the calling thread.
    pub fn threads() -> usize {
        1
    }

    /// Sequential fallback for `install`: run `op` on the calling thread.
    #[inline]
    pub fn install<R: Send>(op: impl FnOnce() -> R + Send) -> R {
        op()
    }

    /// Sequential fallback for `join`: run `a` then `b` on the calling thread.
    #[inline]
    pub fn join<A: Send, B: Send>(a: impl FnOnce() -> A + Send, b: impl FnOnce() -> B + Send) -> (A, B) {
        (a(), b())
    }

    /// Sequential fallback: one chunk, the whole slice.
    pub fn for_each_chunk_mut<T: Send>(data: &mut [T], _min_chunk: usize, f: impl Fn(usize, &mut [T]) + Sync) {
        f(0, data);
    }

    /// Sequential fallback: one aligned chunk, the whole slice.
    pub fn for_each_aligned_chunk_mut<T: Send>(
        data: &mut [T],
        align: usize,
        _min_units: usize,
        f: impl Fn(usize, &mut [T]) + Sync,
    ) {
        assert!(align >= 1);
        if !data.is_empty() {
            f(0, data);
        }
    }

    /// Sequential `(0..n).map(f).collect()`, in order.
    #[cfg(feature = "alloc")]
    pub fn map_range<R: Send>(n: usize, _min_chunk: usize, f: impl Fn(usize) -> R + Sync) -> alloc::vec::Vec<R> {
        (0..n).map(f).collect()
    }

    /// Sequential fold of `(0..n)`: `combine` is unused, matching the single-worker path of the
    /// threaded implementation.
    pub fn fold_range<R: Send>(
        n: usize,
        _min_chunk: usize,
        init: impl Fn() -> R + Sync,
        f: impl Fn(R, usize) -> R + Sync,
        _combine: impl Fn(R, R) -> R,
    ) -> R {
        (0..n).fold(init(), f)
    }

    /// Sequential fallback: run `f(0..workers)` on the calling thread.
    pub fn for_each_worker(workers: usize, f: impl Fn(usize) + Sync) {
        for i in 0..workers.max(1) {
            f(i);
        }
    }

    /// Sequential fallback: every block on the calling thread.
    pub fn for_each_block_pair_mut<T: Send>(
        data: &mut [T],
        block_len: usize,
        _min_butterflies: usize,
        f: impl Fn(usize, &mut [T], &mut [T]) + Sync,
    ) {
        let half = block_len / 2;
        for block in data.chunks_exact_mut(block_len) {
            let (lo, hi) = block.split_at_mut(half);
            f(0, lo, hi);
        }
    }
}

pub use imp::*;
