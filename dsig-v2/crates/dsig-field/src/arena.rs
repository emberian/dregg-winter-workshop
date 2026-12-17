//! The provers' large buffers: taken from a process-wide pool and given back to it on drop, so a
//! buffer of a size a prover used before comes back without new pages, and filled by the worker
//! threads ([`crate::par`]) that use each range, never by one serial pass on the caller.
//!
//! A buffer of `2 MiB` or more takes a block of the next power-of-two size, aligned to `2 MiB`;
//! on Linux each new block is advised `MADV_HUGEPAGE`, so where transparent huge pages are in
//! `madvise` mode (persvati, hbox) its first touch maps `2 MiB` pages: one fault and one zeroing
//! per `2 MiB` instead of 512 of each. A block given back stays in the pool (its pages resident,
//! never zeroed again) while the pool holds at most `DSIG_ARENA_RETAIN_MB` (default 8192) MiB;
//! past that it is freed. Smaller buffers go to the allocator and back.
//!
//! [`fill`], [`fill_aligned`] and [`map`] are [`crate::par::fill_vec`],
//! [`crate::par::fill_vec_aligned`] and [`crate::par::map_range`] into a [`Buf`]: the same chunks,
//! so the same values.

use core::mem::MaybeUninit;
use core::ops::{Deref, DerefMut};
use core::ptr::NonNull;
use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::sync::{Mutex, OnceLock};

use crate::par;

/// A huge page; blocks of at least this size are pooled.
const HUGE: usize = 1 << 21;
/// Alignment of the buffers below [`HUGE`] (a cache line).
const SMALL_ALIGN: usize = 64;

struct Block(NonNull<u8>, usize);
// SAFETY: a free block is plain memory owned by the pool.
unsafe impl Send for Block {}

struct Pool {
    free: Vec<Block>,
    retained: usize,
}

static POOL: Mutex<Pool> = Mutex::new(Pool { free: Vec::new(), retained: 0 });

fn retain_limit() -> usize {
    static LIMIT: OnceLock<usize> = OnceLock::new();
    *LIMIT.get_or_init(|| {
        std::env::var("DSIG_ARENA_RETAIN_MB").ok().and_then(|v| v.trim().parse::<usize>().ok()).unwrap_or(8192) << 20
    })
}

/// The block size a buffer of `bytes` takes.
fn capacity(bytes: usize) -> usize {
    if bytes < HUGE { bytes.max(1) } else { bytes.next_power_of_two() }
}

fn layout(cap: usize) -> Layout {
    let align = if cap < HUGE { SMALL_ALIGN } else { HUGE };
    Layout::from_size_align(cap, align).expect("arena block layout")
}

/// A block of `cap` bytes ([`capacity`]): a free one from the pool, or a new one.
fn take(cap: usize) -> NonNull<u8> {
    if cap >= HUGE {
        let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(i) = pool.free.iter().position(|b| b.1 == cap) {
            let block = pool.free.swap_remove(i);
            pool.retained -= cap;
            return block.0;
        }
    }
    let l = layout(cap);
    // SAFETY: `l` has a nonzero size.
    let Some(ptr) = NonNull::new(unsafe { alloc(l) }) else { handle_alloc_error(l) };
    if cap >= HUGE {
        advise_huge(ptr, cap);
    }
    ptr
}

/// Give a block from [`take`] back.
fn give(ptr: NonNull<u8>, cap: usize) {
    if cap >= HUGE {
        let mut pool = POOL.lock().unwrap_or_else(|e| e.into_inner());
        if pool.retained + cap <= retain_limit() {
            pool.retained += cap;
            pool.free.push(Block(ptr, cap));
            return;
        }
    }
    // SAFETY: `ptr` came from `alloc(layout(cap))` in `take`.
    unsafe { dealloc(ptr.as_ptr(), layout(cap)) };
}

#[cfg(target_os = "linux")]
fn advise_huge(ptr: NonNull<u8>, cap: usize) {
    // SAFETY: `ptr .. ptr + cap` is one allocation, `2 MiB`-aligned; the advice changes only how
    // its pages are backed.
    unsafe { libc::madvise(ptr.as_ptr().cast(), cap, libc::MADV_HUGEPAGE) };
}

#[cfg(not(target_os = "linux"))]
fn advise_huge(_ptr: NonNull<u8>, _cap: usize) {}

/// The bytes the pool holds in free blocks.
pub fn retained_bytes() -> usize {
    POOL.lock().unwrap_or_else(|e| e.into_inner()).retained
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

    #[test]
    fn a_reused_block_is_filled_anew() {
        let n = (1 << 22) / 8;
        drop(fill(n, u64::MAX, 1 << 12, |_, _| {}));
        let b = map(n, 1 << 12, |i| i as u64);
        assert!(b.iter().enumerate().all(|(i, &v)| v == i as u64));
        assert!(retained_bytes() <= retain_limit());
    }
}
