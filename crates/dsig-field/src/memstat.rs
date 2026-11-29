//! Heap accounting for prover memory measurements. With the `memstat` feature this module
//! installs a counting global allocator over [`std::alloc::System`] and [`phase`] records, per
//! named phase, the peak live heap reached during the phase and the live heap at its end.
//! Without the feature [`phase`] is empty and [`take`] returns nothing.
//!
//! The counts are bytes requested from the allocator, not resident pages: allocator slack and
//! untouched pages of a large `vec![0; n]` are not distinguished. Peak RSS from the OS is the
//! cross-check. The counters and the log are process-wide, so measure one prover at a time.

/// One closed phase: the peak live heap reached since the previous [`phase`] call and the live
/// heap when this one was recorded, in bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Phase {
    pub label: &'static str,
    pub peak: usize,
    pub live: usize,
}

#[cfg(feature = "memstat")]
mod imp {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};

    pub static LIVE: AtomicUsize = AtomicUsize::new(0);
    pub static PEAK: AtomicUsize = AtomicUsize::new(0);
    pub static LOG: Mutex<Vec<super::Phase>> = Mutex::new(Vec::new());

    pub struct Counting;

    fn grow(n: usize) {
        let now = LIVE.fetch_add(n, Ordering::Relaxed) + n;
        PEAK.fetch_max(now, Ordering::Relaxed);
    }

    // SAFETY: every method forwards to `System` with the caller's layout and only adjusts two
    // counters, which allocate nothing.
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            let p = unsafe { System.alloc(l) };
            if !p.is_null() {
                grow(l.size());
            }
            p
        }
        unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
            let p = unsafe { System.alloc_zeroed(l) };
            if !p.is_null() {
                grow(l.size());
            }
            p
        }
        unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
            unsafe { System.dealloc(p, l) };
            LIVE.fetch_sub(l.size(), Ordering::Relaxed);
        }
        unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
            let q = unsafe { System.realloc(p, l, new) };
            if !q.is_null() {
                if new >= l.size() {
                    grow(new - l.size());
                } else {
                    LIVE.fetch_sub(l.size() - new, Ordering::Relaxed);
                }
            }
            q
        }
    }

    #[global_allocator]
    static GLOBAL: Counting = Counting;
}

/// Close the current phase under `label` and start the next one.
pub fn phase(label: &'static str) {
    #[cfg(feature = "memstat")]
    {
        use std::sync::atomic::Ordering;
        // Reset the peak first, then raise it to the live heap: an allocation racing with the
        // reset lands in one phase or the next, and no phase reports a peak below its live heap.
        let peak = imp::PEAK.swap(0, Ordering::Relaxed);
        let live = imp::LIVE.load(Ordering::Relaxed);
        imp::PEAK.fetch_max(live, Ordering::Relaxed);
        imp::LOG.lock().unwrap().push(Phase { label, peak: peak.max(live), live });
    }
    #[cfg(not(feature = "memstat"))]
    let _ = label;
}

/// The phases recorded so far, oldest first, clearing the log.
pub fn take() -> Vec<Phase> {
    #[cfg(feature = "memstat")]
    return core::mem::take(&mut *imp::LOG.lock().unwrap());
    #[cfg(not(feature = "memstat"))]
    Vec::new()
}

/// Whether accounting is compiled in.
pub const ENABLED: bool = cfg!(feature = "memstat");

/// `take()` as a table, one phase per line, sizes in MiB.
pub fn report() -> String {
    let mut s = String::new();
    for p in take() {
        s.push_str(&format!("memstat {:<28} peak {:>9.1} MiB  live {:>9.1} MiB\n", p.label, p.peak as f64 / 1048576.0, p.live as f64 / 1048576.0));
    }
    s
}
