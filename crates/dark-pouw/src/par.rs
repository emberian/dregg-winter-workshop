// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-dependency scoped work-stealing parallelism with runtime thread-count control
//! (allowing exact 1-core cache-hierarchy isolation alongside full multi-core server sweeps).

use std::sync::atomic::{AtomicUsize, Ordering};

static CONFIGURED_THREADS: AtomicUsize = AtomicUsize::new(0);

/// Set active worker thread count (`0` restores `available_parallelism()`).
pub fn set_num_threads(n: usize) {
    CONFIGURED_THREADS.store(n, Ordering::Relaxed);
}

/// Active worker thread count.
pub fn num_threads() -> usize {
    let cfg = CONFIGURED_THREADS.load(Ordering::Relaxed);
    if cfg > 0 {
        cfg
    } else {
        std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1)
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
    let f_ref = &f;
    let next_ref = &next;
    let slots_ptr = SendMutPtr(slots.as_mut_ptr());
    std::thread::scope(|s| {
        for _ in 0..nt {
            let sp = slots_ptr;
            s.spawn(move || loop {
                let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                if idx >= len {
                    break;
                }
                let val = f_ref(idx);
                // SAFETY: Each `idx < len` is claimed by at most one thread via `fetch_add`.
                unsafe { sp.write(idx, Some(val)) };
            });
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
    let chunks: Vec<&mut [T]> = slice.chunks_mut(chunk_len).collect();
    let num_chunks = chunks.len();
    let nt = num_threads().min(num_chunks);
    if nt <= 1 {
        for (i, ch) in chunks.into_iter().enumerate() {
            f(i, ch);
        }
        return;
    }
    let next = AtomicUsize::new(0);
    let f_ref = &f;
    let next_ref = &next;
    let mut chunks = chunks;
    let ptr = SendMutPtr(chunks.as_mut_ptr());
    std::thread::scope(|s| {
        for _ in 0..nt {
            let p = ptr;
            s.spawn(move || loop {
                let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                if idx >= num_chunks {
                    break;
                }
                // SAFETY: Each `idx < num_chunks` is claimed uniquely via `fetch_add`,
                // and `chunks` holds disjoint mutable sub-slices of `slice`.
                let sub: &mut [T] = unsafe { p.get_mut_slice(idx) };
                f_ref(idx, sub);
            });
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
