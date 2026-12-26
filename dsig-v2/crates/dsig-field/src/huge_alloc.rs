//! A global allocator for prover binaries that puts every large heap block on transparent huge
//! pages: [`HugeAlloc`], installed by [`crate::huge_pages_allocator!`].
//!
//! Where transparent huge pages are in `madvise` mode, a fresh heap block is
//! backed by `4 KiB` pages unless it is advised `MADV_HUGEPAGE`, and the first touch of each page
//! faults into the kernel, which zeroes and maps it. A block given back to the system is faulted
//! again by the next table, and a fragmented host has no huge page to give. A proof touches
//! gigabytes of fresh tables: measured on a 2^30-bit lane proof (1 and 3 threads), 4 * 10^5 faults and 9 to 12% of
//! the cycles in the kernel, and the faults of concurrent workers contend in the kernel, so the
//! share grows with threads. [`crate::par::fill_vec`] and [`crate::arena`] already advise the
//! buffers they make; tables made by `vec!`, `collect`, `to_vec` or `Vec::with_capacity` are not.
//! This allocator cuts every block of at least [`MIN_BYTES`] from the pool of [`crate::arena`]:
//! aligned to a huge page, advised whole, and its pages kept resident for later tables, of
//! whatever size. Smaller blocks go to the system allocator, which is told to keep their pages too: glibc maps a
//! block of 128 KiB or more by itself and trims its heap after each phase, and the next round's tables then fault
//! the same pages again (`keep_heap_pages`; two proofs of a SolanaSquared batch at 1 thread: 83,000 page faults
//! -> 12,700, 0.44 G -> 0.08 G instructions in the kernel, the peak 10 MiB higher). The advice alone, before the
//! pool, measured on `fail_lanes` (65,536 lanes, 2^30 bits, two proofs): page faults 727,000 ->
//! 249,000, proving time 6,025-6,061 -> 5,702-5,754 ms at 1 thread and 2,647-2,669 -> 2,481-2,560 ms
//! at 3 threads, the proof unchanged.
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

/// The system allocator, with blocks of [`MIN_BYTES`] or more from the arena's pool on Linux.
pub struct HugeAlloc;

static INSTALLED: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// The first large block marks the allocator as this binary's and settles how the system's keeps the small ones.
#[inline]
fn seen() {
    use core::sync::atomic::Ordering::Relaxed;
    if !INSTALLED.load(Relaxed) && !INSTALLED.swap(true, Relaxed) {
        keep_heap_pages();
    }
}

/// Bytes the system allocator may keep free at the top of its heap before it gives any back. The blocks there are
/// below [`MIN_BYTES`], and a prover's all together stay well under this.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
const HEAP_KEEP: libc::c_int = 512 << 20;

/// Blocks below [`MIN_BYTES`] come from the heap and not from mappings of their own, and the heap keeps its pages.
fn keep_heap_pages() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    // SAFETY: `mallopt` takes the allocator's own lock, which this thread does not hold: a large block is not the
    // system allocator's to give.
    unsafe {
        libc::mallopt(libc::M_MMAP_THRESHOLD, MIN_BYTES as libc::c_int);
        libc::mallopt(libc::M_TRIM_THRESHOLD, HEAP_KEEP);
    }
}

/// Whether [`HugeAlloc`] is this binary's allocator, as far as seen: it has given a large block.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn installed() -> bool {
    INSTALLED.load(core::sync::atomic::Ordering::Relaxed)
}

/// The pool block a heap block of `l` takes, if it takes one.
#[inline]
fn pooled(l: Layout) -> Option<usize> {
    (cfg!(target_os = "linux") && l.size() >= MIN_BYTES && l.align() <= HUGE).then(|| crate::arena::capacity(l.size()))
}

/// Whether the environment variable `name` is anything but `0`. Read with `getenv`, which does not
/// allocate: this runs inside the allocator.
#[cfg(target_os = "linux")]
fn on_unless_zero(name: &core::ffi::CStr) -> bool {
    // SAFETY: a NUL-terminated name; the result is read before any call that could change the
    // environment from this thread.
    unsafe {
        let v = libc::getenv(name.as_ptr());
        v.is_null() || *v != b'0' as libc::c_char || *v.add(1) != 0
    }
}

/// Whether `DSIG_HUGE_PAGES` leaves the advice on (unset or anything but `0`), read once.
#[cfg(target_os = "linux")]
pub(crate) fn enabled() -> bool {
    use core::sync::atomic::{AtomicU8, Ordering::Relaxed};
    static STATE: AtomicU8 = AtomicU8::new(0);
    match STATE.load(Relaxed) {
        1 => true,
        2 => false,
        _ => {
            let on = on_unless_zero(c"DSIG_HUGE_PAGES");
            STATE.store(if on { 1 } else { 2 }, Relaxed);
            on
        }
    }
}

// SAFETY: a layout decides by itself ([`pooled`]) whether its block is the system allocator's or
// one of the pool's, whose size is a function of the layout; the caller passes the same layout
// back. A pool block holds `capacity(l.size()) >= l.size()` bytes aligned to `HUGE >= l.align()`.
unsafe impl GlobalAlloc for HugeAlloc {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        match pooled(l) {
            // SAFETY: the caller's contract.
            None => unsafe { System.alloc(l) },
            Some(cap) => {
                seen();
                crate::arena::take_block(cap).map_or(core::ptr::null_mut(), core::ptr::NonNull::as_ptr)
            }
        }
    }

    /// A block cut from the pool is zeroed here, by the caller: a pass over resident pages costs
    /// less than dropping them and faulting them in again.
    #[inline]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        let Some(cap) = pooled(l) else {
            // SAFETY: the caller's contract.
            return unsafe { System.alloc_zeroed(l) };
        };
        seen();
        let Some((block, fresh)) = crate::arena::take_zeroed_block(cap) else { return core::ptr::null_mut() };
        if !fresh {
            // SAFETY: the block holds `l.size()` bytes and is this call's alone.
            unsafe { core::ptr::write_bytes(block.as_ptr(), 0, l.size()) };
        }
        block.as_ptr()
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        match pooled(l) {
            // SAFETY: the caller's contract: `p` came from `System` with `l`.
            None => unsafe { System.dealloc(p, l) },
            // SAFETY: `p` is not null: it is a block of `take_block(cap)`.
            Some(cap) => crate::arena::give_block(unsafe { core::ptr::NonNull::new_unchecked(p) }, cap),
        }
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the caller's contract for `realloc`: `new_size` is nonzero and fits a layout at
        // `l.align()`.
        let nl = unsafe { Layout::from_size_align_unchecked(new_size, l.align()) };
        match (pooled(l), pooled(nl)) {
            // SAFETY: both layouts are the system allocator's: its own resize.
            (None, None) => unsafe { System.realloc(p, l, new_size) },
            (Some(a), Some(b)) if a == b => p,
            // SAFETY: on success both blocks are live and distinct, and `p` came from this
            // allocator with `l`.
            _ => unsafe {
                let q = self.alloc(nl);
                if !q.is_null() {
                    core::ptr::copy_nonoverlapping(p, q, l.size().min(new_size));
                    self.dealloc(p, l);
                }
                q
            },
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
            // The second time the block is the pool's, with the first one's bytes in it.
            for _ in 0..2 {
                let z = a.alloc_zeroed(l);
                assert!((0..l.size()).step_by(4093).all(|i| *z.add(i) == 0));
                core::ptr::write_bytes(z, 0xA5, l.size());
                a.dealloc(z, l);
            }
        }
    }
}
