//! A global allocator for prover binaries that puts every large heap block on transparent huge
//! pages: [`HugeAlloc`], installed by [`crate::huge_pages_allocator!`].
//!
//! Where transparent huge pages are in `madvise` mode (persvati, hbox), a fresh heap block is
//! backed by `4 KiB` pages unless it is advised `MADV_HUGEPAGE`, and the first touch of each page
//! faults into the kernel, which zeroes and maps it. A proof touches gigabytes of fresh tables:
//! measured on persvati (2^30-bit lane proof, 1 and 3 threads), 4 * 10^5 faults and 9 to 12% of
//! the cycles in the kernel, and the faults of concurrent workers contend in the kernel, so the
//! share grows with threads. [`crate::par::fill_vec`] and [`crate::arena`] already advise the
//! buffers they make; tables made by `vec!`, `collect`, `to_vec` or `Vec::with_capacity` are not.
//! This allocator advises every block of at least [`MIN_BYTES`]: it is allocated aligned to a
//! huge page and advised whole, so its first touch faults once per `2 MiB`. Smaller blocks go to
//! the system allocator unchanged. Measured on `fail_lanes` (65,536 lanes, 2^30 bits, persvati
//! bench cores, two proofs): page faults 727,000 -> 249,000, proving time 6,025-6,061 ->
//! 5,702-5,754 ms at 1 thread and 2,647-2,669 -> 2,481-2,560 ms at 3 threads, the proof unchanged.
//!
//! `DSIG_HUGE_PAGES=0` turns the advice off (the blocks keep their alignment), for comparing a
//! binary with and without it.
//!
//! It is the binary's choice (`#[global_allocator]` can be set once per binary), so the library
//! never installs it; a binary or test target calls [`crate::huge_pages_allocator!`] once. A
//! binary built with the `memstat` feature has that module's counting allocator instead. Off
//! Linux the allocator is the system allocator.

use std::alloc::{GlobalAlloc, Layout, System};

/// A huge page.
const HUGE: usize = 1 << 21;
/// Blocks of at least this many bytes are aligned to a huge page and advised.
pub const MIN_BYTES: usize = 2 * HUGE;

/// The system allocator, with blocks of [`MIN_BYTES`] or more aligned to `2 MiB` and advised
/// `MADV_HUGEPAGE` on Linux.
pub struct HugeAlloc;

/// The layout a block of `l` takes: `l` below [`MIN_BYTES`], else aligned to a huge page.
#[inline]
fn block(l: Layout) -> Layout {
    if cfg!(target_os = "linux") && l.size() >= MIN_BYTES {
        // `HUGE` is a power of two and `l.size()` already fits a valid layout's size bound at
        // `l.align()`; rounding the alignment up keeps the size, which is below `isize::MAX`
        // minus `HUGE` for any block the system allocator can give.
        Layout::from_size_align(l.size(), l.align().max(HUGE)).unwrap_or(l)
    } else {
        l
    }
}

/// Whether `DSIG_HUGE_PAGES` leaves the advice on (unset or anything but `0`), read once. The
/// environment is read with `getenv`, which does not allocate: this runs inside the allocator.
#[cfg(target_os = "linux")]
fn enabled() -> bool {
    use core::sync::atomic::{AtomicU8, Ordering::Relaxed};
    static STATE: AtomicU8 = AtomicU8::new(0);
    match STATE.load(Relaxed) {
        1 => true,
        2 => false,
        _ => {
            // SAFETY: a NUL-terminated name; the result is read before any call that could
            // change the environment from this thread.
            let off = unsafe {
                let v = libc::getenv(c"DSIG_HUGE_PAGES".as_ptr());
                !v.is_null() && *v == b'0' as libc::c_char && *v.add(1) == 0
            };
            STATE.store(if off { 2 } else { 1 }, Relaxed);
            !off
        }
    }
}

#[inline]
fn advise(p: *mut u8, l: Layout) {
    #[cfg(target_os = "linux")]
    if !p.is_null() && l.size() >= MIN_BYTES && enabled() {
        let len = l.size().next_multiple_of(HUGE);
        // SAFETY: `p` starts a block of at least `l.size()` bytes aligned to `HUGE`; the advice
        // covers whole huge pages from it and changes how they are backed, not their contents
        // (a range past the block's end that is not mapped makes the call fail, harmlessly).
        unsafe { libc::madvise(p.cast(), len, libc::MADV_HUGEPAGE) };
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (p, l);
}

/// Advise the whole huge pages inside `size` bytes from `p` (an unaligned block).
#[inline]
fn advise_interior(p: *mut u8, size: usize) {
    #[cfg(target_os = "linux")]
    if !p.is_null() && enabled() {
        let start = (p as usize).next_multiple_of(HUGE);
        let end = (p as usize + size) & !(HUGE - 1);
        if end > start {
            // SAFETY: `start .. end` lies inside the block; the advice changes how its pages are
            // backed, not their contents.
            unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_HUGEPAGE) };
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (p, size);
}

// SAFETY: every block comes from `System`, with the layout `block(l)` (or, zeroed, with `l`), and
// is given back to `System` with `block(l)` (`block` depends only on `l`, which the caller passes
// again); on Unix `System` frees both with `free`.
unsafe impl GlobalAlloc for HugeAlloc {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let b = block(l);
        // SAFETY: `b` has `l`'s nonzero size.
        let p = unsafe { System.alloc(b) };
        advise(p, b);
        p
    }

    /// A large zeroed block keeps the system allocator's own layout: `calloc` maps fresh zero
    /// pages without writing them, where an aligned allocation would be zeroed by one pass on the
    /// calling thread before the advice could apply. Its whole huge pages are advised; it is given
    /// back through the same `free` as an aligned block (`System`'s `dealloc` on Unix frees any
    /// alignment with `free`).
    #[inline]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if block(l) == l {
            // SAFETY: as in `alloc`.
            return unsafe { System.alloc_zeroed(l) };
        }
        // SAFETY: as in `alloc`.
        let p = unsafe { System.alloc_zeroed(l) };
        advise_interior(p, l.size());
        p
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        // SAFETY: `p` came from `System` with `block(l)`.
        unsafe { System.dealloc(p, block(l)) }
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the caller's contract for `realloc`: `new_size` is nonzero and fits a layout at
        // `l.align()`.
        let nl = unsafe { Layout::from_size_align_unchecked(new_size, l.align()) };
        let (b, nb) = (block(l), block(nl));
        if b == l && nb == nl {
            // SAFETY: both layouts are the caller's: the system allocator's own resize.
            return unsafe { System.realloc(p, l, new_size) };
        }
        // SAFETY: `nb` has a nonzero size; on success both blocks are live and distinct, and the
        // old one came from `System` with `b`.
        unsafe {
            let q = System.alloc(nb);
            if !q.is_null() {
                core::ptr::copy_nonoverlapping(p, q, l.size().min(new_size));
                System.dealloc(p, b);
                advise(q, nb);
            }
            q
        }
    }
}

/// Install [`HugeAlloc`] as the global allocator of the binary or test target that calls it
/// (once per binary).
#[cfg(not(feature = "memstat"))]
#[macro_export]
macro_rules! huge_pages_allocator {
    () => {
        #[global_allocator]
        static DSIG_HUGE_PAGES_ALLOCATOR: $crate::huge_alloc::HugeAlloc = $crate::huge_alloc::HugeAlloc;
    };
}

/// With `memstat` the counting allocator of [`crate::memstat`] is the global allocator: nothing.
#[cfg(feature = "memstat")]
#[macro_export]
macro_rules! huge_pages_allocator {
    () => {};
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Blocks on both sides of the threshold, grown and shrunk across it, keep their contents
    /// and the large ones come back aligned to a huge page.
    #[test]
    fn blocks_keep_contents_across_the_threshold() {
        let a = HugeAlloc;
        for &(from, to) in &[(64usize, 128usize), (64, MIN_BYTES + 8), (MIN_BYTES + 8, 64), (MIN_BYTES, 2 * MIN_BYTES), (3 * MIN_BYTES, MIN_BYTES + 1)] {
            let l = Layout::from_size_align(from, 8).unwrap();
            // SAFETY: nonzero sizes; every block is freed with its layout.
            unsafe {
                let p = a.alloc(l);
                assert!(!p.is_null());
                if cfg!(target_os = "linux") && from >= MIN_BYTES {
                    assert_eq!(p as usize % HUGE, 0, "a large block is aligned to a huge page");
                }
                for i in 0..from {
                    *p.add(i) = (i % 251) as u8;
                }
                let q = a.realloc(p, l, to);
                assert!(!q.is_null());
                for i in 0..from.min(to) {
                    assert_eq!(*q.add(i), (i % 251) as u8, "byte {i} of {from} -> {to}");
                }
                a.dealloc(q, Layout::from_size_align(to, 8).unwrap());
            }
        }
        // SAFETY: as above.
        unsafe {
            let l = Layout::from_size_align(MIN_BYTES + 3, 64).unwrap();
            let z = a.alloc_zeroed(l);
            assert!((0..l.size()).step_by(4093).all(|i| *z.add(i) == 0));
            a.dealloc(z, l);
        }
    }
}
