// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-dependency work-sharing parallelism with runtime thread-count control
//! (allowing exact 1-core cache-hierarchy isolation alongside full multi-core server sweeps).
//!
//! Work runs on a persistent pool: workers are spawned once (lazily, up to the largest thread count asked
//! for) and park on a condition variable between jobs, so a parallel call costs a wake-up rather than
//! `num_threads()` thread spawns. The calling thread takes part in its own job and returns only after every
//! worker has finished it, which is what lets jobs borrow from the caller's stack. A parallel call made from
//! inside a job runs on the calling thread. Concurrent callers from different threads take turns.

use std::cell::Cell;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

static CONFIGURED_THREADS: AtomicUsize = AtomicUsize::new(0);

/// Set active worker thread count (`0` restores `available_parallelism()`).
pub fn set_num_threads(n: usize) {
    CONFIGURED_THREADS.store(n, Ordering::Relaxed);
}

/// Active worker thread count.
pub fn num_threads() -> usize {
    let cfg = CONFIGURED_THREADS.load(Ordering::Relaxed);
    let threads = if cfg > 0 {
        cfg
    } else {
        std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1)
    };
    threads.min(THREAD_LIMIT.get())
}

/// Bound synchronous dispatches from this caller, including the calling thread.
/// Other callers keep their own budgets. Nested scopes can only lower the limit.
pub fn with_thread_limit<T>(limit: usize, f: impl FnOnce() -> T) -> T {
    struct Restore(usize);
    impl Drop for Restore {
        fn drop(&mut self) {
            THREAD_LIMIT.set(self.0);
        }
    }
    let _restore = Restore(THREAD_LIMIT.replace(THREAD_LIMIT.get().min(limit.max(1))));
    f()
}

thread_local! {
    static THREAD_LIMIT: Cell<usize> = const { Cell::new(usize::MAX) };
    /// Set while this thread runs (part of) a pool job.
    static IN_JOB: Cell<bool> = const { Cell::new(false) };
}

/// A job as seen by the workers. Its true lifetime is that of the submitting [`run`] call, which does not
/// return (or unwind) before `running == 0`.
type Job = &'static (dyn Fn() + Sync);

struct State {
    generation: u64,
    job: Option<Job>,
    /// Workers with id `< wanted` take part in the current job.
    wanted: usize,
    /// Participating workers that have not yet finished the current job.
    running: usize,
    spawned: usize,
    worker_panic: Option<Box<dyn std::any::Any + Send>>,
}

struct Pool {
    state: Mutex<State>,
    start: Condvar,
    done: Condvar,
    /// Serializes jobs submitted from different threads.
    submit: Mutex<()>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    // Job panics are caught before any lock is taken, so a poisoned lock only means a panic elsewhere in
    // this module's own bookkeeping; the state is still consistent at every unlock.
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

fn pool() -> &'static Pool {
    static POOL: OnceLock<Pool> = OnceLock::new();
    POOL.get_or_init(|| Pool {
        state: Mutex::new(State { generation: 0, job: None, wanted: 0, running: 0, spawned: 0, worker_panic: None }),
        start: Condvar::new(),
        done: Condvar::new(),
        submit: Mutex::new(()),
    })
}

/// Worker `id`, spawned while generation `seen` was current (so it takes part in the next one).
fn worker(id: usize, mut seen: u64) {
    IN_JOB.with(|c| c.set(true));
    let p = pool();
    loop {
        let job = {
            let mut st = lock(&p.state);
            while st.generation == seen {
                st = p.start.wait(st).unwrap_or_else(PoisonError::into_inner);
            }
            seen = st.generation;
            if id >= st.wanted {
                continue;
            }
            st.job.expect("a job is published with its generation")
        };
        let result = catch_unwind(AssertUnwindSafe(job));
        let mut st = lock(&p.state);
        if let Err(e) = result {
            st.worker_panic.get_or_insert(e);
        }
        st.running -= 1;
        if st.running == 0 {
            p.done.notify_all();
        }
    }
}

/// Runs `job` on `nt` threads (the caller and `nt - 1` pool workers); `job` itself claims work items, so
/// every participant calls it once. Returns after all participants have returned; re-raises a panic.
fn run(nt: usize, job: &(dyn Fn() + Sync)) {
    if nt <= 1 || IN_JOB.with(Cell::get) {
        job();
        return;
    }
    let p = pool();
    let _turn = lock(&p.submit);
    {
        let mut st = lock(&p.state);
        while st.spawned < nt - 1 {
            let (id, seen) = (st.spawned, st.generation);
            std::thread::Builder::new()
                .name(format!("par-{id}"))
                .spawn(move || worker(id, seen))
                .expect("spawn pool worker");
            st.spawned += 1;
        }
        // SAFETY: the reference is only dereferenced by workers while `running > 0`, and this function waits
        // for `running == 0` below before returning or resuming a panic, so `job` outlives every use.
        let job: Job = unsafe { std::mem::transmute::<&(dyn Fn() + Sync), Job>(job) };
        st.job = Some(job);
        st.wanted = nt - 1;
        st.running = nt - 1;
        st.generation += 1;
        p.start.notify_all();
    }
    IN_JOB.with(|c| c.set(true));
    let mine = catch_unwind(AssertUnwindSafe(job));
    IN_JOB.with(|c| c.set(false));
    let theirs = {
        let mut st = lock(&p.state);
        while st.running > 0 {
            st = p.done.wait(st).unwrap_or_else(PoisonError::into_inner);
        }
        st.job = None;
        st.worker_panic.take()
    };
    if let Err(e) = mine {
        resume_unwind(e);
    }
    if let Some(e) = theirs {
        resume_unwind(e);
    }
}

/// Parallel indexed map `0..len -> T` using an `AtomicUsize` dynamic work queue.
pub fn par_map<T: Send>(len: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if len == 0 {
        return Vec::new();
    }
    let nt = num_threads().min(len);
    if nt <= 1 {
        return (0..len).map(f).collect();
    }
    let mut slots: Vec<Option<T>> = (0..len).map(|_| None).collect();
    let next = AtomicUsize::new(0);
    let slots_ptr = SendMutPtr(slots.as_mut_ptr());
    run(nt, &|| {
        let sp = slots_ptr;
        loop {
            let idx = next.fetch_add(1, Ordering::Relaxed);
            if idx >= len {
                break;
            }
            let val = f(idx);
            // SAFETY: Each `idx < len` is claimed by at most one thread via `fetch_add`.
            unsafe { sp.write(idx, Some(val)) };
        }
    });
    slots.into_iter().map(|x| x.expect("all indices populated")).collect()
}

/// Parallel mutable chunk iteration with dynamic work claiming.
pub fn par_chunks_mut<T: Send>(
    slice: &mut [T],
    chunk_len: usize,
    f: impl Fn(usize, &mut [T]) + Sync,
) {
    assert!(chunk_len > 0);
    if slice.is_empty() {
        return;
    }
    let mut chunks: Vec<&mut [T]> = slice.chunks_mut(chunk_len).collect();
    let num_chunks = chunks.len();
    let nt = num_threads().min(num_chunks);
    if nt <= 1 {
        for (i, ch) in chunks.into_iter().enumerate() {
            f(i, ch);
        }
        return;
    }
    let next = AtomicUsize::new(0);
    let ptr = SendMutPtr(chunks.as_mut_ptr());
    run(nt, &|| {
        let p = ptr;
        loop {
            let idx = next.fetch_add(1, Ordering::Relaxed);
            if idx >= num_chunks {
                break;
            }
            // SAFETY: Each `idx < num_chunks` is claimed uniquely via `fetch_add`,
            // and `chunks` holds disjoint mutable sub-slices of `slice`.
            let sub: &mut [T] = unsafe { p.get_mut_slice(idx) };
            f(idx, sub);
        }
    });
}

struct SendMutPtr<T>(*mut T);
impl<T> Copy for SendMutPtr<T> {}
impl<T> Clone for SendMutPtr<T> {
    fn clone(&self) -> Self {
        *self
    }
}
// SAFETY: Only used with disjoint index partitioning enforced by `AtomicUsize::fetch_add`.
unsafe impl<T: Send> Send for SendMutPtr<T> {}
unsafe impl<T: Send> Sync for SendMutPtr<T> {}

impl<T> SendMutPtr<T> {
    #[inline(always)]
    unsafe fn write(self, idx: usize, val: T) {
        self.0.add(idx).write(val);
    }
}

impl<'a, U> SendMutPtr<&'a mut [U]> {
    #[inline(always)]
    unsafe fn get_mut_slice(self, idx: usize) -> &'a mut [U] {
        let slot: &mut &'a mut [U] = &mut *self.0.add(idx);
        std::slice::from_raw_parts_mut(slot.as_mut_ptr(), slot.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thread_limit_is_local_and_restored_on_unwind() {
        let caller = std::thread::current().id();
        with_thread_limit(2, || {
            with_thread_limit(1, || {
                assert_eq!(with_thread_limit(8, num_threads), 1);
                assert_eq!(par_map(8, |_| std::thread::current().id()), vec![caller; 8]);
                assert_eq!(std::thread::spawn(|| THREAD_LIMIT.get()).join().unwrap(), usize::MAX);
            });
            assert_eq!(THREAD_LIMIT.get(), 2);
            assert!(catch_unwind(|| with_thread_limit(1, || panic!("end limited dispatch"))).is_err());
            assert_eq!(THREAD_LIMIT.get(), 2);
        });
        assert_eq!(THREAD_LIMIT.get(), usize::MAX);
    }

    #[test]
    fn par_map_and_chunks_cover_every_index_once() {
        for len in [1usize, 2, 7, 1000, 100_003] {
            assert_eq!(par_map(len, |i| i * 3), (0..len).map(|i| i * 3).collect::<Vec<_>>());
            let mut v = vec![0usize; len];
            par_chunks_mut(&mut v, 13, |c, ch| {
                for (k, x) in ch.iter_mut().enumerate() {
                    *x += c * 13 + k + 1;
                }
            });
            assert!(v.iter().enumerate().all(|(i, &x)| x == i + 1));
        }
    }

    #[test]
    fn nested_calls_run_inline_and_concurrent_callers_take_turns() {
        let outer: Vec<Vec<usize>> = par_map(16, |i| par_map(50, move |j| i * j));
        assert!(outer.iter().enumerate().all(|(i, r)| r.iter().enumerate().all(|(j, &v)| v == i * j)));
        std::thread::scope(|s| {
            for t in 0..4 {
                s.spawn(move || {
                    for _ in 0..50 {
                        assert_eq!(par_map(300, |i| i + t).iter().sum::<usize>(), (0..300).sum::<usize>() + 300 * t);
                    }
                });
            }
        });
    }

    #[test]
    fn worker_panics_reach_the_caller_and_the_pool_survives() {
        let r = std::panic::catch_unwind(|| {
            par_map(10_000, |i| {
                assert!(i != 7_777, "boom at {i}");
                i
            })
        });
        let msg = r.expect_err("the panic must propagate");
        let text = msg.downcast_ref::<String>().cloned().unwrap_or_default();
        assert!(text.contains("boom at 7777"), "{text}");
        assert_eq!(par_map(1000, |i| i).len(), 1000);
    }
}
