//! The provers' large buffers: taken from a process-wide pool and given back to it on drop, so a
//! buffer of a size a prover used before comes back without new pages, and filled by the worker
//! threads ([`crate::par`]) that use each range, never by one serial pass on the caller.
//!
//! A buffer of `2 MiB` or more takes a block of whole `2 MiB` pages, aligned to one. The pool holds
//! what was given back as ranges of addresses, neighbours joined, and a block is cut from the
//! shortest range that holds it, so tables of one phase use the pages of another phase's tables of
//! other sizes, their pages resident and never zeroed again. Only when no range is long enough is
//! memory mapped; on Linux it is advised `MADV_HUGEPAGE`, so where transparent huge pages are in
//! `madvise` mode its first touch maps `2 MiB` pages: one fault and one zeroing per `2 MiB` instead
//! of 512 of each, when the host has such pages to give (one with fragmented memory has few, and
//! then each fault may also stall in compaction: the reason not to fault a page twice).
//!
//! The pool does not raise the process's peak: before it maps, it unmaps what would take the blocks
//! in use and the pool together past the most that were ever in use at once. A table written while
//! another's pages are given back ([`zeroed_in_place_of`]) does not count beside it. It keeps at most
//! `DSIG_ARENA_RETAIN_MB` MiB: by default 8192 where the allocator shares the pool (below), else 1024,
//! since there the tables that follow are the system's and the pool's pages would lie beside them.
//! Smaller buffers go to the allocator and back.
//!
//! In a binary with [`crate::huge_alloc::HugeAlloc`] the large blocks of the global allocator
//! (`Vec`s) come from the same pool.
//!
//! [`fill`], [`fill_aligned`] and [`map`] are [`crate::par::fill_vec`],
//! [`crate::par::fill_vec_aligned`] and [`crate::par::map_range`] into a [`Buf`]: the same chunks,
//! so the same values.

use core::mem::MaybeUninit;
use core::ops::{Deref, DerefMut};
use core::ptr::NonNull;
use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::sync::Mutex;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::sync::OnceLock;

use crate::par;

/// A huge page; blocks of at least this size are pooled.
const HUGE: usize = 1 << 21;
/// Alignment of the buffers below [`HUGE`] (a cache line).
const SMALL_ALIGN: usize = 64;

#[cfg_attr(not(any(target_os = "linux", target_os = "macos")), allow(dead_code))]
struct Pool {
    /// The free ranges `(address, bytes)` in order of address, no two of them adjacent.
    free: Vec<(usize, usize)>,
    retained: usize,
    /// Bytes of the blocks in use, and the most there ever were.
    live: usize,
    peak: usize,
}

#[cfg_attr(not(any(target_os = "linux", target_os = "macos")), allow(dead_code))]
impl Pool {
    /// `cap` bytes of the shortest free range that holds them, now in use.
    fn cut(&mut self, cap: usize) -> Option<usize> {
        let (i, _) = self.free.iter().enumerate().filter(|(_, r)| r.1 >= cap).min_by_key(|(_, r)| r.1)?;
        let (at, len) = self.free[i];
        if len == cap {
            self.free.remove(i);
        } else {
            self.free[i] = (at + cap, len - cap);
        }
        self.retained -= cap;
        self.live += cap;
        self.peak = self.peak.max(self.live);
        Some(at)
    }

    /// Put a range back, joined with the free ranges it touches.
    fn put(&mut self, at: usize, cap: usize) {
        self.live -= cap;
        self.retained += cap;
        let i = self.free.partition_point(|r| r.0 < at);
        let (mut from, mut len) = (at, cap);
        if self.free.get(i).is_some_and(|r| r.0 == at + cap) {
            len += self.free.remove(i).1;
        }
        if i > 0 && self.free[i - 1].0 + self.free[i - 1].1 == at {
            from = self.free[i - 1].0;
            len += self.free.remove(i - 1).1;
            self.free.insert(i - 1, (from, len));
        } else {
            self.free.insert(i, (from, len));
        }
    }

    /// Take ranges out of the pool, the shortest first, until it holds at most `keep` bytes.
    fn shed(&mut self, keep: usize) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        while self.retained > keep {
            let Some((i, _)) = self.free.iter().enumerate().min_by_key(|(_, r)| r.1) else { break };
            let (at, len) = self.free[i];
            let part = len.min(self.retained - keep);
            if part == len {
                self.free.remove(i);
            } else {
                self.free[i].1 -= part;
            }
            self.retained -= part;
            out.push((at + len - part, part));
        }
        out
    }
}

static POOL: Mutex<Pool> = Mutex::new(Pool { free: Vec::new(), retained: 0, live: 0, peak: 0 });

fn pool() -> std::sync::MutexGuard<'static, Pool> {
    POOL.lock().unwrap_or_else(|e| e.into_inner())
}

/// Read with [`std::env::var`], which allocates (a few bytes): never called with the pool locked.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn retain_limit() -> usize {
    static SET: OnceLock<Option<usize>> = OnceLock::new();
    let set = *SET.get_or_init(|| std::env::var("DSIG_ARENA_RETAIN_MB").ok().and_then(|v| v.trim().parse::<usize>().ok()));
    set.unwrap_or(if crate::huge_alloc::installed() { 8192 } else { 1024 }).saturating_mul(1 << 20)
}

/// The block size a buffer of `bytes` takes: from [`HUGE`] on, whole huge pages. Panics when that is
/// more than a `usize`, which no [`Layout`]'s size reaches (it is at most `isize::MAX`).
pub(crate) fn capacity(bytes: usize) -> usize {
    if bytes < HUGE { bytes.max(1) } else { bytes.checked_next_multiple_of(HUGE).expect("arena buffer size") }
}

fn layout(cap: usize) -> Layout {
    let align = if cap < HUGE { SMALL_ALIGN } else { HUGE };
    Layout::from_size_align(cap, align).expect("arena block layout")
}

/// `cap` bytes ([`capacity`], at least [`HUGE`]) from the system, aligned to [`HUGE`] and advised.
/// Any whole number of huge pages of it can be given back by itself ([`unmap_pages`]).
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn map_pages(cap: usize) -> Option<usize> {
    let len = cap.checked_add(HUGE)?;
    // SAFETY: a new private mapping of `len` bytes; the parts outside the aligned block are given
    // back whole pages at a time (`HUGE` is a multiple of the page size); the advice changes only
    // how the block's pages are backed.
    unsafe {
        let p = libc::mmap(core::ptr::null_mut(), len, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0);
        if p == libc::MAP_FAILED {
            return None;
        }
        let base = p as usize;
        let start = base.next_multiple_of(HUGE);
        if start > base {
            libc::munmap(p, start - base);
        }
        let (end, block_end) = (base + len, start + cap);
        if end > block_end {
            libc::munmap(block_end as *mut libc::c_void, end - block_end);
        }
        #[cfg(target_os = "linux")]
        if crate::huge_alloc::enabled() {
            libc::madvise(start as *mut libc::c_void, cap, libc::MADV_HUGEPAGE);
        }
        Some(start)
    }
}

/// Give `len` bytes at `at`, a range of the pool nothing uses, back to the system.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn unmap_pages(at: usize, len: usize) {
    // SAFETY: whole pages of private mappings of [`map_pages`] that were taken out of the pool.
    unsafe { libc::munmap(at as *mut libc::c_void, len) };
}

/// A block of `cap` bytes ([`capacity`], at least [`HUGE`]) and whether it is fresh: `true` for a new
/// mapping, all zero; `false` for one cut from the pool, whose pages hold what their last user left.
/// `None` when the system gives none.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn take_block(cap: usize) -> Option<(NonNull<u8>, bool)> {
    let block = pool().cut(cap);
    match block {
        Some(at) => Some((NonNull::new(at as *mut u8)?, false)),
        None => map_block(cap, 0),
    }
}

/// A new mapping of `cap` bytes, written while `leaving` bytes of blocks in use are given back page by page
/// ([`zero_and_release`]): the most in use at once is counted without them.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn map_block(cap: usize, leaving: usize) -> Option<(NonNull<u8>, bool)> {
    let mut pool = pool();
    pool.live += cap;
    pool.peak = pool.peak.max(pool.live.saturating_sub(leaving));
    let keep = pool.peak.saturating_sub(pool.live);
    let old = pool.shed(keep);
    drop(pool);
    old.into_iter().for_each(|(at, len)| unmap_pages(at, len));
    let block = map_pages(cap);
    if block.is_none() {
        self::pool().live -= cap;
    }
    Some((NonNull::new(block? as *mut u8)?, true))
}

/// Give a block of [`take_block`] back.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn give_block(ptr: NonNull<u8>, cap: usize) {
    let limit = retain_limit();
    let mut pool = pool();
    pool.put(ptr.as_ptr() as usize, cap);
    let keep = limit.min(pool.peak.saturating_sub(pool.live));
    let old = pool.shed(keep);
    drop(pool);
    old.into_iter().for_each(|(at, len)| unmap_pages(at, len));
}

/// Elsewhere (no `mmap`) a block is the system allocator's and goes back to it: nothing is pooled.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn take_block(cap: usize) -> Option<(NonNull<u8>, bool)> {
    // SAFETY: the layout has a nonzero size.
    NonNull::new(unsafe { std::alloc::GlobalAlloc::alloc_zeroed(&std::alloc::System, layout(cap)) }).map(|b| (b, true))
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn map_block(cap: usize, _leaving: usize) -> Option<(NonNull<u8>, bool)> {
    take_block(cap)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn give_block(ptr: NonNull<u8>, cap: usize) {
    // SAFETY: `ptr` came from `take_block(cap)`.
    unsafe { std::alloc::GlobalAlloc::dealloc(&std::alloc::System, ptr.as_ptr(), layout(cap)) }
}

/// A block of `cap` bytes ([`capacity`]).
fn take(cap: usize) -> NonNull<u8> {
    let block = if cap >= HUGE {
        take_block(cap).map(|(b, _)| b)
    } else {
        // SAFETY: the layout has a nonzero size.
        NonNull::new(unsafe { alloc(layout(cap)) })
    };
    block.unwrap_or_else(|| handle_alloc_error(layout(cap)))
}

/// Give a block from [`take`] back.
fn give(ptr: NonNull<u8>, cap: usize) {
    if cap >= HUGE {
        return give_block(ptr, cap);
    }
    // SAFETY: `ptr` came from `alloc(layout(cap))` in `take`.
    unsafe { dealloc(ptr.as_ptr(), layout(cap)) };
}

/// The bytes the pool holds in free blocks.
pub fn retained_bytes() -> usize {
    pool().retained
}

/// The bytes of the pool's blocks in use, now and the most there ever were: the large tables that exist,
/// whatever free pages the process keeps resident beside them.
pub fn live_bytes() -> [u64; 2] {
    let pool = pool();
    [pool.live as u64, pool.peak as u64]
}

/// Zero `words` and, on Linux, give the whole huge pages they cover back to the system, though their
/// buffer lives on: a table read for the last time piece by piece leaves memory piece by piece. A later
/// write to such a page maps it again.
///
/// `words` lie in private anonymous memory, as every allocator's and the pool's blocks do. In a mapped
/// file the pages given back would read as the file again, not as zeros.
pub fn zero_and_release(words: &mut [u64]) {
    #[cfg(target_os = "linux")]
    {
        let base = words.as_mut_ptr() as usize;
        let from = base.next_multiple_of(HUGE).min(base + 8 * words.len());
        let to = ((base + 8 * words.len()) / HUGE * HUGE).max(from);
        let (head, tail) = ((from - base) / 8, (to - base) / 8);
        // SAFETY: whole pages inside `words`, borrowed mutably. After the advice they read as zeros in
        // private anonymous memory, and as some `u64`s in any other mapping.
        if to > from && unsafe { libc::madvise(from as *mut libc::c_void, to - from, libc::MADV_DONTNEED) } == 0 {
            words[..head].fill(0);
            words[tail..].fill(0);
            return;
        }
    }
    words.fill(0);
}

/// A buffer of `len` values in an arena block, given back to the pool when dropped.
pub struct Buf<T: Copy> {
    ptr: NonNull<T>,
    len: usize,
    /// The block's size in bytes (`0`: no block).
    cap: usize,
}

// SAFETY: a `Buf` owns its values as a `Vec` does.
unsafe impl<T: Copy + Send> Send for Buf<T> {}
// SAFETY: shared access is only through `&[T]`.
unsafe impl<T: Copy + Sync> Sync for Buf<T> {}

impl<T: Copy> Buf<T> {
    /// No values and no block.
    pub const fn empty() -> Self {
        Self { ptr: NonNull::dangling(), len: 0, cap: 0 }
    }

    /// A block for `n` values, none of them initialized (`len` stays `0` until the caller sets it).
    fn with_room(n: usize) -> Self {
        assert!(core::mem::align_of::<T>() <= SMALL_ALIGN, "arena values are aligned to at most a cache line");
        let bytes = n.checked_mul(core::mem::size_of::<T>()).expect("arena buffer size");
        if bytes == 0 {
            return Self::empty();
        }
        let cap = capacity(bytes);
        Self { ptr: take(cap).cast(), len: 0, cap }
    }

    /// The room for the first `n` values, as uninitialized slots.
    fn room(&mut self, n: usize) -> &mut [MaybeUninit<T>] {
        debug_assert!(n * core::mem::size_of::<T>() <= self.cap);
        // SAFETY: the block holds `n` values of `T` (`with_room(n)`), aligned, and `self` is borrowed mutably.
        unsafe { core::slice::from_raw_parts_mut(self.ptr.as_ptr().cast::<MaybeUninit<T>>(), n) }
    }

    /// # Safety
    /// The first `n` values were initialized.
    unsafe fn set_len(&mut self, n: usize) {
        self.len = n;
    }
}

impl<T: Copy> Drop for Buf<T> {
    fn drop(&mut self) {
        if self.cap > 0 {
            give(self.ptr.cast(), self.cap);
        }
    }
}

impl<T: Copy> Default for Buf<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T: Copy> Deref for Buf<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        // SAFETY: the first `len` values are initialized and the block outlives the borrow.
        unsafe { core::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
    }
}

impl<T: Copy> DerefMut for Buf<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: as in `deref`, borrowed mutably.
        unsafe { core::slice::from_raw_parts_mut(self.ptr.as_ptr(), self.len) }
    }
}

impl<T: Copy + Send + Sync> Clone for Buf<T> {
    fn clone(&self) -> Self {
        copied(self)
    }
}

impl<T: Copy + core::fmt::Debug> core::fmt::Debug for Buf<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<T: Copy + PartialEq> PartialEq for Buf<T> {
    fn eq(&self, other: &Self) -> bool {
        self[..] == other[..]
    }
}

impl<T: Copy + Eq> Eq for Buf<T> {}

/// `n` values of zero bytes, for a table written while `leaving` bytes of other tables are given back page
/// by page ([`zero_and_release`]). A large one is new from the system, whose pages come as they are written.
///
/// # Safety
/// Zero bytes are a value of `T`.
pub unsafe fn zeroed_in_place_of<T: Copy>(n: usize, leaving: usize) -> Buf<T> {
    let bytes = n.checked_mul(core::mem::size_of::<T>()).expect("arena buffer size");
    let cap = capacity(bytes);
    let mut out = if bytes >= HUGE {
        let (block, _) = map_block(cap, leaving).unwrap_or_else(|| handle_alloc_error(layout(cap)));
        Buf { ptr: block.cast(), len: 0, cap }
    } else {
        let mut out = Buf::with_room(n);
        out.room(n).fill(MaybeUninit::zeroed());
        out
    };
    // SAFETY: the bytes are zero, which the caller says is a value.
    unsafe { out.set_len(n) };
    out
}

/// Fill `part` with `value`; the filled slice.
fn init<T: Copy>(part: &mut [MaybeUninit<T>], value: T) -> &mut [T] {
    for slot in part.iter_mut() {
        slot.write(value);
    }
    // SAFETY: every slot was just written, and `MaybeUninit<T>` has the layout of `T`.
    unsafe { &mut *(part as *mut [MaybeUninit<T>] as *mut [T]) }
}

/// [`par::fill_vec`]`(n, value, min_chunk, f)` into a [`Buf`].
#[track_caller]
pub fn fill<T: Copy + Send + Sync>(n: usize, value: T, min_chunk: usize, f: impl Fn(usize, &mut [T]) + Sync) -> Buf<T> {
    let mut out = Buf::with_room(n);
    par::for_each_chunk_mut(out.room(n), min_chunk, |off, part| f(off, init(part, value)));
    // SAFETY: the chunks tile `0..n` and `init` wrote each before `f` ran; on a panic `len` stays
    // `0` and the block goes back unread.
    unsafe { out.set_len(n) };
    out
}

/// [`par::fill_vec_aligned`]`(n, value, align, min_units, f)` into a [`Buf`].
#[track_caller]
pub fn fill_aligned<T: Copy + Send + Sync>(
    n: usize,
    value: T,
    align: usize,
    min_units: usize,
    f: impl Fn(usize, &mut [T]) + Sync,
) -> Buf<T> {
    let mut out = Buf::with_room(n);
    par::for_each_aligned_chunk_mut(out.room(n), align, min_units, |off, part| f(off, init(part, value)));
    // SAFETY: as in `fill`.
    unsafe { out.set_len(n) };
    out
}

/// [`par::map_range`]`(n, min_chunk, f)` into a [`Buf`].
#[track_caller]
pub fn map<R: Copy + Send + Sync>(n: usize, min_chunk: usize, f: impl Fn(usize) -> R + Sync) -> Buf<R> {
    let mut out = Buf::with_room(n);
    par::for_each_chunk_mut(out.room(n), min_chunk, |off, part| {
        for (k, slot) in part.iter_mut().enumerate() {
            slot.write(f(off + k));
        }
    });
    // SAFETY: the chunks tile `0..n` and every slot was written.
    unsafe { out.set_len(n) };
    out
}

/// A buffer of `n` values none of which is written yet: for a pass that writes every value
/// itself (a [`crate::tile`] chain, a transform from another buffer).
///
/// # Safety
/// Every value is written before it is read: until then the buffer holds whatever its block held
/// (`T` must be plain data, valid for any bytes).
pub unsafe fn uninit<T: Copy>(n: usize) -> Buf<T> {
    let mut out = Buf::with_room(n);
    // SAFETY: the caller writes every value before reading it.
    unsafe { out.set_len(n) };
    out
}

/// A copy of `src`, made by the workers.
pub fn copied<T: Copy + Send + Sync>(src: &[T]) -> Buf<T> {
    let mut out = Buf::with_room(src.len());
    par::for_each_chunk_mut(out.room(src.len()), 1 << 14, |off, part| {
        for (slot, &v) in part.iter_mut().zip(&src[off..]) {
            slot.write(v);
        }
    });
    // SAFETY: every slot was written.
    unsafe { out.set_len(src.len()) };
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fill_and_map_are_the_par_vectors() {
        for n in [0usize, 1, 1000, (1 << 18) + 3, 1 << 20] {
            let f = |off: usize, part: &mut [u64]| part.iter_mut().enumerate().for_each(|(k, v)| *v ^= ((off + k) as u64).wrapping_mul(0x9E37));
            assert_eq!(&fill(n, 7u64, 1 << 10, f)[..], &par::fill_vec(n, 7u64, 1 << 10, f)[..]);
            assert_eq!(&fill_aligned(n, 7u64, 64, 2, f)[..], &par::fill_vec_aligned(n, 7u64, 64, 2, f)[..]);
            let g = |i: usize| (i as u64) * 3 + 1;
            assert_eq!(&map(n, 1 << 10, g)[..], &par::map_range(n, 1 << 10, g)[..]);
            let m = map(n, 1 << 10, g);
            assert_eq!(m.clone(), m);
        }
    }

    /// Ranges cut from a pool never overlap, go back joined, and the pool sheds to a bound, against
    /// a map of who holds each page; on addresses only, no memory behind them.
    #[test]
    fn the_pool_cuts_and_joins_ranges() {
        let mut rng = crate::rng::SplitMix64::new(0xA7E4A);
        let page = HUGE;
        let mut p = Pool { free: Vec::new(), retained: 0, live: 0, peak: 0 };
        let mut held: Vec<(usize, usize)> = Vec::new();
        let mut next = page;
        for step in 0..4000 {
            let r = rng.next_u64() as usize;
            if r % 5 < 3 {
                let cap = page * (1 + (r >> 8) % 40);
                let at = p.cut(cap).unwrap_or_else(|| {
                    // A new mapping, now and then beside the last one.
                    next += page * ((r >> 20) % 2);
                    p.live += cap;
                    p.peak = p.peak.max(p.live);
                    next += cap;
                    next - cap
                });
                assert!(held.iter().all(|&(a, n)| at + cap <= a || a + n <= at), "step {step}: a block of its own");
                held.push((at, cap));
            } else if !held.is_empty() {
                let (at, cap) = held.swap_remove((r >> 8) % held.len());
                p.put(at, cap);
            }
            if r % 97 == 0 {
                let keep = p.retained / 2 / page * page;
                let out = p.shed(keep);
                assert!(p.retained <= keep);
                assert!(out.iter().all(|&(a, n)| held.iter().chain(&p.free).all(|&(b, m)| a + n <= b || b + m <= a)), "only free pages leave");
            }
            assert_eq!(p.live, held.iter().map(|h| h.1).sum::<usize>());
            assert_eq!(p.retained, p.free.iter().map(|f| f.1).sum::<usize>());
            assert!(p.free.windows(2).all(|w| w[0].0 + w[0].1 < w[1].0), "step {step}: in order, neighbours joined");
            assert!(p.free.iter().all(|&(a, n)| held.iter().all(|&(b, m)| a + n <= b || b + m <= a)), "free or held");
        }
    }

    /// A table's words are zero wherever its released range starts and ends, the rest are as they were, and
    /// it can be written again; a table made in its place starts at zero.
    #[test]
    fn released_words_are_zero_and_the_others_stay() {
        let n = 5 * HUGE / 8 + 77;
        for (from, to) in [(0, n), (1, n - 1), (3 * HUGE / 8, 4 * HUGE / 8), (HUGE / 8 - 5, 2 * HUGE / 8 + 5), (9, 9), (10, 40)] {
            let mut v: Vec<u64> = (1..=n as u64).collect();
            zero_and_release(&mut v[from..to]);
            // SAFETY: zero is a `u64`.
            let mut next: Buf<u64> = unsafe { zeroed_in_place_of(n, 8 * (to - from)) };
            assert!(next.iter().all(|&w| w == 0));
            assert!(v.iter().enumerate().all(|(i, &w)| w == if (from..to).contains(&i) { 0 } else { i as u64 + 1 }), "{from}..{to}");
            v[from..to].fill(7);
            next[n - 1] = 1;
            assert!(v[from..to].iter().all(|&w| w == 7) && next[n - 1] == 1);
        }
        assert!(retained_bytes() <= retain_limit());
    }

    #[test]
    fn capacities_are_whole_huge_pages_or_a_panic() {
        assert_eq!([0, 1, HUGE - 1, HUGE, HUGE + 1].map(capacity), [1, 1, HUGE - 1, HUGE, 2 * HUGE]);
        assert_eq!(capacity(usize::MAX - HUGE + 1), usize::MAX - HUGE + 1);
        assert!(std::panic::catch_unwind(|| capacity(usize::MAX - HUGE + 2)).is_err());
    }

    #[test]
    fn a_reused_block_is_filled_anew() {
        let n = (1 << 22) / 8;
        drop(fill(n, u64::MAX, 1 << 12, |_, _| {}));
        let b = map(n, 1 << 12, |i| i as u64);
        assert!(b.iter().enumerate().all(|(i, &v)| v == i as u64));
        assert!(retained_bytes() <= retain_limit());
    }
}
