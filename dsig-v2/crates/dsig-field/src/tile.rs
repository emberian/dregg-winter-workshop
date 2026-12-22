//! Several passes over memory as one: a chain of kernels runs on one cache-sized tile at a time.
//!
//! A pass that reads a large table, transforms it and writes it, followed by another pass that
//! reads it back, moves the table through memory twice. When both passes can be cut into the same
//! tiles (each tile's output depends only on that tile's input), [`run`] takes the tiles
//! `0..tiles` across the workers ([`crate::par`]) and runs every [`Kernel`] of the chain on one
//! tile before the next tile, in a scratch of the worker's own that stays in cache: the
//! intermediate values never reach memory. A fused pass is then a list of kernels, each the body of
//! one of the passes it replaces, not a new loop.
//!
//! A kernel declares what it reads and writes outside the scratch per tile ([`Footprint`]); [`run`]
//! records that traffic ([`crate::traffic`]), and [`describe`] gives the chain as data (name and
//! footprint per kernel) for a device queue to dispatch the same steps. Kernels write the buffers
//! outside the scratch through [`Out`], whose ranges the tiles must keep disjoint.

use crate::par;

/// Bytes a kernel reads and writes outside the scratch, per tile.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Footprint {
    pub read: usize,
    pub written: usize,
}

/// One step of a chain: `run(tile, scratch)` after the steps before it, on the same tile and scratch.
pub trait Kernel<S>: Sync {
    fn name(&self) -> &'static str;
    fn footprint(&self) -> Footprint;
    fn run(&self, tile: usize, scratch: &mut S);
}

/// A [`Kernel`] from a closure.
pub struct Step<F> {
    name: &'static str,
    footprint: Footprint,
    f: F,
}

/// The kernel `f` with its name and per-tile traffic outside the scratch.
pub fn step<S, F: Fn(usize, &mut S) + Sync>(name: &'static str, read: usize, written: usize, f: F) -> Step<F> {
    Step { name, footprint: Footprint { read, written }, f }
}

impl<S, F: Fn(usize, &mut S) + Sync> Kernel<S> for Step<F> {
    fn name(&self) -> &'static str {
        self.name
    }
    fn footprint(&self) -> Footprint {
        self.footprint
    }
    fn run(&self, tile: usize, scratch: &mut S) {
        (self.f)(tile, scratch)
    }
}

/// Copy `src` to `dst` past the caches, for a table that is written once and read by a later pass:
/// the lines are not first read from memory to be overwritten, nor do they push the tile's scratch
/// out. On `x86_64` with both 16-byte aligned; elsewhere a plain copy. Another thread may read `dst`
/// only after the writer's [`stream_fence`].
#[inline]
pub fn stream_copy<T: Copy>(dst: &mut [T], src: &[T]) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    {
        use core::arch::x86_64::{__m128i, _mm_loadu_si128, _mm_stream_si128};
        let bytes = core::mem::size_of_val(src);
        if (dst.as_ptr() as usize).is_multiple_of(16) && bytes.is_multiple_of(16) {
            let (d, s) = (dst.as_mut_ptr().cast::<__m128i>(), src.as_ptr().cast::<__m128i>());
            for i in 0..bytes / 16 {
                // SAFETY: SSE2 is part of `x86_64`; both slices hold `bytes` bytes, `d` is aligned.
                unsafe { _mm_stream_si128(d.add(i), _mm_loadu_si128(s.add(i))) };
            }
            return;
        }
    }
    dst.copy_from_slice(src);
}

/// Order this thread's [`stream_copy`] writes before what it writes next (the end of its task).
#[inline]
pub fn stream_fence() {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: SSE is part of `x86_64`.
    unsafe {
        core::arch::x86_64::_mm_sfence()
    };
}

/// Ask for the cache line at `src`, any address.
#[inline(always)]
pub fn prefetch<T>(src: *const T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: a prefetch does not access memory architecturally, whatever the address.
    unsafe {
        core::arch::x86_64::_mm_prefetch::<{ core::arch::x86_64::_MM_HINT_T0 }>(src.cast())
    };
    #[cfg(not(target_arch = "x86_64"))]
    let _ = src;
}

/// Run `chain` on the tiles `0..tiles`: each worker (one per `min_tiles` tiles at most) makes one
/// `scratch()` and runs every kernel in order on each tile it takes. Workers take contiguous runs
/// of tiles, about a quarter of an even share each, from one counter, so a worker on a slower core
/// (an efficiency core, or one shared with another process) takes fewer runs instead of holding up
/// the pass. A tile's output depends only on the tile, so the result does not depend on who ran it.
#[track_caller]
pub fn run<S>(tiles: usize, min_tiles: usize, scratch: impl Fn() -> S + Sync, chain: &[&dyn Kernel<S>]) {
    let workers = par::threads().min(tiles.div_ceil(min_tiles.max(1))).max(1);
    let run_len = tiles.div_ceil(4 * workers).max(1);
    let next = core::sync::atomic::AtomicUsize::new(0);
    par::for_each_worker(workers, |_| {
        let mut s = None;
        loop {
            let first = next.fetch_add(run_len, core::sync::atomic::Ordering::Relaxed);
            if first >= tiles {
                break;
            }
            let s = s.get_or_insert_with(&scratch);
            for tile in first..(first + run_len).min(tiles) {
                for k in chain {
                    k.run(tile, s);
                }
            }
        }
    });
    let total = chain.iter().fold(Footprint::default(), |a, k| {
        let f = k.footprint();
        Footprint { read: a.read + f.read, written: a.written + f.written }
    });
    crate::traffic::stream(total.read * tiles, total.written * tiles);
}

/// The chain as data: each kernel's name and footprint, in order.
pub fn describe<S>(chain: &[&dyn Kernel<S>]) -> alloc::vec::Vec<(&'static str, Footprint)> {
    chain.iter().map(|k| (k.name(), k.footprint())).collect()
}

/// A buffer the tiles of a chain read and write in place, each tile only its own ranges.
pub struct Out<'a, T>(*mut T, usize, core::marker::PhantomData<&'a mut [T]>);

// SAFETY: the tiles access disjoint ranges ([`Out::range`]'s contract).
unsafe impl<T: Send> Sync for Out<'_, T> {}
// SAFETY: as above.
unsafe impl<T: Send> Send for Out<'_, T> {}

impl<'a, T> Out<'a, T> {
    pub fn new(data: &'a mut [T]) -> Self {
        Self(data.as_mut_ptr(), data.len(), core::marker::PhantomData)
    }

    pub fn len(&self) -> usize {
        self.1
    }

    pub fn is_empty(&self) -> bool {
        self.1 == 0
    }

    /// The values `off .. off + len`.
    ///
    /// # Safety
    /// No other tile reads or writes any of these values while the returned slice lives.
    #[allow(clippy::mut_from_ref)]
    pub unsafe fn range(&self, off: usize, len: usize) -> &mut [T] {
        assert!(off <= self.1 && len <= self.1 - off, "a range inside the buffer");
        // SAFETY: inside the buffer, which outlives `'a`; exclusive by the caller's contract.
        unsafe { core::slice::from_raw_parts_mut(self.0.add(off), len) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two passes (add the index, then reverse each block of 64) fused per block equal the two
    /// passes one after the other, and the traffic is recorded once per tile and kernel.
    #[test]
    fn a_chain_is_its_passes_in_order() {
        let n = 1usize << 16;
        let src: alloc::vec::Vec<u64> = (0..n as u64).map(|i| i.wrapping_mul(0x9E3779B97F4A7C15)).collect();
        let mut two_passes = src.clone();
        two_passes.iter_mut().enumerate().for_each(|(i, v)| *v ^= i as u64);
        two_passes.chunks_exact_mut(64).for_each(|c| c.reverse());

        let mut fused = alloc::vec![0u64; n];
        let out = Out::new(&mut fused);
        let load = step("load and add", 512, 0, |t: usize, s: &mut [u64; 64]| {
            for (k, v) in s.iter_mut().enumerate() {
                *v = src[64 * t + k] ^ (64 * t + k) as u64;
            }
        });
        let store = step("reverse and store", 0, 512, |t: usize, s: &mut [u64; 64]| {
            // SAFETY: tile `t` alone writes block `t`.
            let dst = unsafe { out.range(64 * t, 64) };
            for (d, v) in dst.iter_mut().zip(s.iter().rev()) {
                *d = *v;
            }
        });
        let names: alloc::vec::Vec<&str> = describe::<[u64; 64]>(&[&load, &store]).iter().map(|d| d.0).collect();
        assert_eq!(names, ["load and add", "reverse and store"]);
        let before = crate::traffic::snapshot();
        run(n / 64, 4, || [0u64; 64], &[&load, &store]);
        let moved = crate::traffic::snapshot().since(before);
        assert_eq!(fused, two_passes);
        assert!(moved.read >= (n * 8) as u64 && moved.written >= (n * 8) as u64);
    }
}
