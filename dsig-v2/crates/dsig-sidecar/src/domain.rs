//! Folding domains: the evaluation sets of the committed codewords and their two-to-one folding
//! maps, in contiguous folding-fiber order, with the DIF transform that encodes a coefficient
//! vector and the fiber fold the verifier checks.
//!
//! Position `i` of a domain of size `2^m` is paired at layer 0 with `i ^ 1`; the pair maps to
//! position `i >> 1` of the next layer's domain. Layer `s` twiddles `tw0[s][b]`, `tw1[s][b]` are the
//! values of the layer-`s` coordinate at the two members of pair `b`, and a codeword is
//!
//! ```text
//!     c(i) = c_lo(i >> 1) + tw(i) * c_hi(i >> 1)
//! ```
//!
//! with `c_lo`, `c_hi` the encodings of the coefficient halves selected by the lowest coefficient
//! bit (`tw(i) = tw0` for even `i`, `tw1` for odd `i`). Two kinds exist:
//!
//! * symmetric (`tw1 = -tw0`): the circle-group domain over `F_{p_256}` ([`crate::circle`]), with
//!   the hand-scheduled butterflies of [`Scalar::butterfly_block`];
//! * general: the elliptic-curve FFT tree ([`crate::ecfft`]) over any large prime, where the two
//!   members of a pair are the `x`-coordinates of two curve points with the same image under a
//!   2-isogeny. Every layer's code is then a generalized Reed–Solomon code on the layer's
//!   `x`-coordinates (ECFFT part II, Appendix B), so the folding analysis is the Reed–Solomon one.

use core::mem::MaybeUninit;
use std::sync::Arc;

use dsig_field::arena::{self, Buf};
use dsig_field::par;

use crate::field::{PrimeField, Scalar};
use crate::slices;

/// A folding domain of size `2^log_size` over the base field `B`.
#[derive(Clone, Debug)]
pub struct FoldDomain<B: PrimeField> {
    pub log_size: usize,
    /// `tw0[s]` has length `2^(log_size - 1 - s)`: the layer-`s` coordinate of each pair's first member.
    pub tw0: Vec<Coords<B>>,
    /// `tw1[s]`: the second members' coordinates; `None` for symmetric domains (`tw1 = -tw0`).
    pub tw1: Option<Vec<Coords<B>>>,
}

/// One layer's coordinates, a prefix of a table that domains of several sizes share
/// ([`FoldDomain::smaller`]).
#[derive(Clone, Debug)]
pub struct Coords<B> {
    table: Arc<Vec<B>>,
    len: usize,
}

impl<B> From<Vec<B>> for Coords<B> {
    fn from(table: Vec<B>) -> Self {
        Self { len: table.len(), table: Arc::new(table) }
    }
}

impl<B> core::ops::Deref for Coords<B> {
    type Target = [B];
    #[inline]
    fn deref(&self) -> &[B] {
        &self.table[..self.len]
    }
}

impl<B: PrimeField + Scalar<Base = B>> FoldDomain<B> {
    /// A symmetric domain from its first-member twiddles.
    pub fn symmetric(log_size: usize, tw0: Vec<Vec<B>>) -> Self {
        assert!(tw0.iter().flatten().all(|w| !PrimeField::is_zero(*w)), "pair members must differ");
        Self { log_size, tw0: tw0.into_iter().map(Coords::from).collect(), tw1: None }
    }

    /// A general domain from both members' twiddles (every pair's members distinct).
    pub fn general(log_size: usize, tw0: Vec<Vec<B>>, tw1: Vec<Vec<B>>) -> Self {
        assert!(
            tw0.iter().zip(&tw1).all(|(a, b)| {
                par::fold_range(a.len().min(b.len()), 1 << 12, || true, |ok, i| ok & (a[i] != b[i]), |x, y| x & y)
            }),
            "pair members must differ"
        );
        let coords = |t: Vec<Vec<B>>| t.into_iter().map(Coords::from).collect();
        Self { log_size, tw0: coords(tw0), tw1: Some(coords(tw1)) }
    }

    /// The domain of size `2^m` inside this one: the first `2^m` points of the domain folded until
    /// one coset of the twiddled layers has that size. For the domains of one elliptic-curve FFT
    /// tree ([`crate::ecfft::ecfft_domain`]) it is the tree's own domain of size `2^m`: its walk
    /// down to order `2^m` is these folds, and its points come in the same bit-reversed order.
    pub fn smaller(&self, m: usize) -> Option<Self> {
        let skip = self.fold_depth().checked_sub(m)?;
        if m == 0 {
            return None;
        }
        let part = |t: &Vec<Coords<B>>| -> Vec<Coords<B>> {
            t[skip..].iter().enumerate().map(|(s, c)| Coords { table: c.table.clone(), len: 1 << (m - 1 - s) }).collect()
        };
        Some(Self { log_size: m, tw0: part(&self.tw0), tw1: self.tw1.as_ref().map(part) })
    }

    #[inline]
    pub fn size(&self) -> usize {
        1usize << self.log_size
    }

    /// Layers that carry twiddles: codewords of up to `2^fold_depth` coefficients encode and fold
    /// (`log_size` for the circle; the tree's order for an elliptic-curve domain of more cosets).
    #[inline]
    pub fn fold_depth(&self) -> usize {
        self.tw0.len()
    }

    /// The twiddle at layer `s` for position `pos` of the layer-`s` domain.
    #[inline(always)]
    pub fn twiddle(&self, s: usize, pos: usize) -> B {
        let b = pos >> 1;
        match &self.tw1 {
            None => {
                let t = self.tw0[s][b];
                if pos & 1 == 1 { -t } else { t }
            }
            Some(tw1) => {
                if pos & 1 == 1 { tw1[s][b] } else { self.tw0[s][b] }
            }
        }
    }

    /// Evaluate a base-field coefficient vector (`len <= 2^log_size`) on the domain.
    pub fn fft_base(&self, coeffs: &[B]) -> Buf<B> {
        self.encode::<B>(coeffs, 0)
    }

    /// Evaluate on the `fold_skip`-times folded domain (size `2^(log_size - fold_skip)`).
    pub fn fft_folded_scalar<S: Scalar<Base = B>>(&self, coeffs: &[S], fold_skip: usize) -> Buf<S> {
        self.encode::<S>(coeffs, fold_skip)
    }

    /// The transform of `coeffs` on the `min_layer`-times folded domain. The top butterfly layers,
    /// whose high halves are zero, only copy the coefficients: the buffer starts as `2^live`-long
    /// repetitions of them, and `live` layers remain.
    fn encode<S: Scalar<Base = B>>(&self, coeffs: &[S], min_layer: usize) -> Buf<S> {
        assert!(min_layer < self.log_size);
        let n = 1usize << (self.log_size - min_layer);
        assert!(coeffs.len() <= n);
        let live = coeffs.len().next_power_of_two().trailing_zeros() as usize;
        #[cfg(target_arch = "x86_64")]
        if let Some(buf) = self.encode_lanes(coeffs, min_layer, live) {
            return buf;
        }
        let mut buf = arena::fill_aligned(n, S::ZERO, 1usize << live, 1, |_, part| {
            for block in part.chunks_exact_mut(1usize << live) {
                block[..coeffs.len()].copy_from_slice(coeffs);
            }
        });
        self.fft_layers::<S>(&mut buf, min_layer, live);
        buf
    }

    /// [`Self::encode`] by the eight-lane kernels ([`crate::lanes`]) on a general domain, `None`
    /// without them or for a code too short for a group of eight in every pass.
    ///
    /// Three layers a pass over the buffer (the first pass, of the `live mod 3` or three top layers,
    /// reads the coefficients and writes every repetition), down to tiles of `2^TILE` base slots,
    /// whose remaining layers run in cache.
    #[cfg(target_arch = "x86_64")]
    fn encode_lanes<S: Scalar<Base = B>>(&self, coeffs: &[S], min_layer: usize, live: usize) -> Option<Buf<S>> {
        use crate::lanes::W;
        /// Base slots of a tile, `log2`: 128 KiB, in every core's second-level cache.
        const TILE: usize = 12;
        /// Columns per task of a pass over the buffer.
        const COLUMNS: usize = 1 << 10;
        #[derive(Clone, Copy)]
        struct Ptr(*mut W);
        // SAFETY: the tasks of one pass write disjoint columns or tiles.
        unsafe impl Send for Ptr {}
        unsafe impl Sync for Ptr {}
        impl Ptr {
            fn get(self) -> *mut W {
                self.0
            }
        }

        let (k, tw1) = (slices::lanes::<S>()?, self.tw1.as_ref()?);
        let (slots, slot_log) = (S::BASE_SLOTS, S::BASE_SLOTS.trailing_zeros() as usize);
        if live < 7 || coeffs.len() != 1usize << live {
            return None;
        }
        let n = 1usize << (self.log_size - min_layer);
        // The twiddles of the radix step on layers `lo .. lo + r` for block `b`.
        let twiddles = |lo: usize, r: usize, b: usize| -> [[W; 2]; 7] {
            let mut out = [[[0u64; 4]; 2]; 7];
            let mut at = 0;
            for s in (0..r).rev() {
                let blocks = 1usize << (r - 1 - s);
                for j in 0..blocks {
                    let pair = [self.tw0[min_layer + lo + s][b * blocks + j], tw1[min_layer + lo + s][b * blocks + j]];
                    // SAFETY: the kernels exist, so a base element is four words.
                    out[at + j] = pair.map(|t| unsafe { (&raw const t).cast::<W>().read() });
                }
                at += blocks;
            }
            out
        };
        // SAFETY: the first pass writes every entry before any is read.
        let mut buf: Buf<S> = unsafe { arena::uninit(n) };
        let (src, dst) = (Ptr(coeffs.as_ptr().cast::<W>().cast_mut()), Ptr(buf.as_mut_ptr().cast::<W>()));
        let tile = (TILE - slot_log).min(live - 1);
        let mut top = live;
        while top > tile {
            let r = match top - tile {
                d if d % 3 == 0 => 3,
                d => d % 3,
            };
            let lo = top - r;
            // Base slots of a row, and blocks of `2^r` rows.
            let (h, blocks) = (slots << lo, n >> top);
            let step = COLUMNS.min(h);
            let (cols, first) = (h / step, top == live);
            par::for_each_worker(blocks * cols, |t| {
                let (b, i0) = (t / cols, (t % cols) * step);
                // SAFETY: block `b` lies in the buffer and task `t` alone has its columns
                // `i0 .. i0 + step` (a multiple of eight: `h >= 2^tile >= 64`); in the first pass each
                // block is read from the coefficients.
                unsafe {
                    let to = dst.get().add(b * (h << r));
                    let from = if first { src.get().cast_const() } else { to.cast_const() };
                    (k.upper[r - 1])(from, to, h, i0, i0 + step, &twiddles(lo, r, b)[..(1 << r) - 1]);
                }
            });
            top = lo;
        }
        let len = 1usize << tile;
        // SAFETY (of the twiddle reads below): layer `s < 3` has `n / 2^(s + 1)` pairs.
        let low: [[Ptr; 2]; 3] = core::array::from_fn(|s| {
            [Ptr(self.tw0[min_layer + s].as_ptr().cast::<W>().cast_mut()), Ptr(tw1[min_layer + s].as_ptr().cast::<W>().cast_mut())]
        });
        par::for_each_aligned_chunk_mut(&mut buf, len, 1, |off, part| {
            for (j, block) in part.chunks_exact_mut(len).enumerate() {
                let t = off / len + j;
                let p = block.as_mut_ptr().cast::<W>();
                let mut top = tile;
                while top > 3 {
                    let r = if top % 3 == 0 { 3 } else { top % 3 };
                    let lo = top - r;
                    let h = slots << lo;
                    for b in 0..len >> top {
                        // SAFETY: block `b` of the tile; `h >= 8`.
                        unsafe {
                            let at = p.add(b * (h << r));
                            (k.upper[r - 1])(at, at, h, 0, h, &twiddles(lo, r, (t << (tile - top)) + b)[..(1 << r) - 1]);
                        }
                    }
                    top = lo;
                }
                let groups = len / 8;
                // SAFETY: the tile's groups, a multiple of eight of them; their twiddles start at
                // group `t groups` of the layer.
                unsafe {
                    let tw = low.map(|[a, b]| [a.get().cast_const(), b.get().cast_const()]);
                    let tw = core::array::from_fn(|s| tw[s].map(|w| w.add((t * groups) << (2 - s))));
                    (k.bottom)(p, slots, 0, groups, &tw);
                }
            }
        });
        Some(buf)
    }

    /// One DIF butterfly over a block at `layer`: `(lo + tw0 hi, lo + tw1 hi)`.
    #[inline(always)]
    fn butterfly<S: Scalar<Base = B>>(&self, layer: usize, blk: usize, lo: &mut [S], hi: &mut [S]) {
        let t0 = self.tw0[layer][blk];
        match &self.tw1 {
            None => S::butterfly_block(lo, hi, t0),
            Some(tw1) => {
                let t1 = tw1[layer][blk];
                for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                    let u = *l;
                    let v = *h;
                    *l = u + v.mul_base(t0);
                    *h = u + v.mul_base(t1);
                }
            }
        }
    }

    /// L1-tiled DIF transform running `live_layers` layers (`min_layer + live_layers - 1` down to
    /// `min_layer`) in place on `buf`.
    fn fft_layers<S: Scalar<Base = B>>(&self, buf: &mut [S], min_layer: usize, live_layers: usize) {
        let n = buf.len();
        debug_assert_eq!(n, 1usize << (self.log_size - min_layer));
        debug_assert!(live_layers <= self.log_size - min_layer);
        if live_layers == 0 {
            return;
        }
        // About 32 KiB L1 tiles.
        let max_tile_log = (15usize.saturating_sub(S::BYTES.next_power_of_two().trailing_zeros() as usize)).max(6);
        let tile_layers = live_layers.min(max_tile_log);

        for layer in (min_layer + tile_layers..min_layer + live_layers).rev() {
            let half = 1usize << (layer - min_layer);
            let block_len = half * 2;
            if self.tw0[layer].len() >= 8 && n >= 16384 {
                par::for_each_aligned_chunk_mut(buf, block_len, 2, |off, part| {
                    let start_blk = off / block_len;
                    for (local_idx, block) in part.chunks_exact_mut(block_len).enumerate() {
                        let (lo, hi) = block.split_at_mut(half);
                        self.butterfly(layer, start_blk + local_idx, lo, hi);
                    }
                });
            } else {
                for (block_idx, block) in buf.chunks_exact_mut(block_len).enumerate() {
                    let (lo, hi) = block.split_at_mut(half);
                    self.butterfly(layer, block_idx, lo, hi);
                }
            }
        }

        let tile_len = 1usize << tile_layers;
        let num_tiles = n / tile_len;
        let tws: Vec<&[B]> = (0..tile_layers).map(|s| &self.tw0[min_layer + s][..]).collect();
        let run_tile = |tile: &mut [S], tile_idx: usize| match &self.tw1 {
            None => S::fft_tile(tile, &tws, tile_idx),
            Some(_) => {
                for s in (0..tile_layers).rev() {
                    let half = 1usize << s;
                    let sub_blocks = 1usize << (tile_layers - 1 - s);
                    for (local, block) in tile.chunks_exact_mut(2 * half).enumerate() {
                        let (lo, hi) = block.split_at_mut(half);
                        self.butterfly(min_layer + s, tile_idx * sub_blocks + local, lo, hi);
                    }
                }
            }
        };
        if num_tiles >= 8 && n >= 8192 {
            let min_tiles = (num_tiles / 64).clamp(1, 8);
            par::for_each_aligned_chunk_mut(buf, tile_len, min_tiles, |off, part| {
                let start_tile = off / tile_len;
                for (local, tile) in part.chunks_exact_mut(tile_len).enumerate() {
                    run_tile(tile, start_tile + local);
                }
            });
        } else {
            for (tile_idx, tile) in buf.chunks_exact_mut(tile_len).enumerate() {
                run_tile(tile, tile_idx);
            }
        }
    }

}

/// The twiddles of the pairs a verifier reads: `(x(2b), x(2b + 1), (x(2b) - x(2b + 1))^-1)` of
/// pair `b` at layer `s`. A whole [`FoldDomain`] has them all; [`PathTwiddles`] has only those on
/// the queried paths, computed without building the domain.
pub trait PairTwiddles<B: PrimeField + Scalar<Base = B>> {
    fn log_size(&self) -> usize;
    fn pair(&self, s: usize, b: usize) -> (B, B, B);

    /// The coordinate at layer `s`, position `pos`.
    #[inline]
    fn twiddle_at(&self, s: usize, pos: usize) -> B {
        let (t0, t1, _) = self.pair(s, pos >> 1);
        if pos & 1 == 1 { t1 } else { t0 }
    }

    /// Split one pair `(v0, v1)` at layer `s`, pair index `b`, into its `(lo, hi)` coefficients:
    /// `hi = (v0 - v1) / (t0 - t1)`, `lo = v0 - hi t0`.
    #[inline(always)]
    fn split_pair<S: Scalar<Base = B>>(&self, s: usize, b: usize, v0: S, v1: S) -> (S, S) {
        let (t0, _, inv) = self.pair(s, b);
        let hi = (v0 - v1).mul_base(inv);
        (v0 - hi.mul_base(t0), hi)
    }

    /// Fold the `2^steps`-point base-field fiber at `fiber_idx` by `challenges[0..steps]`
    /// (`(1 - r) lo + r hi` per layer), returning the folded value.
    fn fold_fiber<S: Scalar<Base = B>>(&self, fiber_idx: usize, fiber: &[B], challenges: &[S]) -> S {
        let steps = challenges.len();
        assert_eq!(fiber.len(), 1usize << steps);
        assert!(steps < self.log_size());
        let pairs0 = 1usize << (steps - 1);
        let mut cur: Vec<S> = Vec::with_capacity(pairs0);
        let r0 = challenges[0];
        for t in 0..pairs0 {
            let (lo, hi) = self.split_pair::<B>(0, fiber_idx * pairs0 + t, fiber[2 * t], fiber[2 * t + 1]);
            cur.push(S::from_base(lo) + r0.mul_base(hi - lo));
        }
        for (s, &rs) in challenges.iter().enumerate().skip(1) {
            let pairs = 1usize << (steps - 1 - s);
            for t in 0..pairs {
                let (lo, hi) = self.split_pair(s, fiber_idx * pairs + t, cur[2 * t], cur[2 * t + 1]);
                cur[t] = lo + rs * (hi - lo);
            }
            cur.truncate(pairs);
        }
        cur[0]
    }

    /// Fold the `2^steps`-point fiber at `fiber_idx` of the `layer`-times folded domain by
    /// `challenges[0..steps]` (layers `layer .. layer + steps`), returning the value of the folded
    /// codeword at position `fiber_idx` of the `(layer + steps)`-times folded domain.
    fn fold_fiber_at<S: Scalar<Base = B>>(&self, layer: usize, fiber_idx: usize, fiber: &[S], challenges: &[S]) -> S {
        let steps = challenges.len();
        assert!(steps >= 1 && fiber.len() == 1usize << steps);
        assert!(layer + steps <= self.log_size());
        let mut cur = fiber.to_vec();
        for (s, &rs) in challenges.iter().enumerate() {
            let pairs = 1usize << (steps - 1 - s);
            for t in 0..pairs {
                let (lo, hi) = self.split_pair(layer + s, fiber_idx * pairs + t, cur[2 * t], cur[2 * t + 1]);
                cur[t] = lo + rs * (hi - lo);
            }
            cur.truncate(pairs);
        }
        cur[0]
    }

    /// Evaluate `coeffs` at the single position `idx` of the `fold_skip`-times folded domain.
    fn eval_folded_at<S: Scalar<Base = B>>(&self, coeffs: &[S], fold_skip: usize, idx: usize) -> S {
        assert!(fold_skip < self.log_size());
        let vars = self.log_size() - fold_skip;
        assert!(coeffs.len() <= 1usize << vars && idx < 1usize << vars);
        if coeffs.is_empty() {
            return S::ZERO;
        }
        let live = coeffs.len().next_power_of_two().trailing_zeros() as usize;
        let mut cur = coeffs.to_vec();
        cur.resize(1usize << live, S::ZERO);
        for v in 0..live {
            let z = self.twiddle_at(fold_skip + v, idx >> v);
            let half = cur.len() / 2;
            for i in 0..half {
                cur[i] = cur[2 * i] + cur[2 * i + 1].mul_base(z);
            }
            cur.truncate(half);
        }
        cur[0]
    }

    /// Evaluate `coeffs` at all `sorted_indices` (ascending, unique) of the folded domain through a
    /// pruned top-down DIF tree (equal to [`Self::eval_folded_at`] at every index).
    fn eval_folded_batch<S: Scalar<Base = B>>(&self, coeffs: &[S], fold_skip: usize, sorted_indices: &[usize]) -> Vec<S> {
        assert!(fold_skip < self.log_size());
        let vars = self.log_size() - fold_skip;
        assert!(coeffs.len() <= 1usize << vars);
        if sorted_indices.is_empty() {
            return Vec::new();
        }
        if coeffs.is_empty() {
            return vec![S::ZERO; sorted_indices.len()];
        }
        let live = coeffs.len().next_power_of_two().trailing_zeros() as usize;
        let block_len = 1usize << live;
        let mut out = vec![S::ZERO; sorted_indices.len()];
        if live == 0 {
            out.fill(coeffs[0]);
            return out;
        }
        let mut scratch = vec![S::ZERO; block_len];
        let mut pos = 0usize;
        while pos < sorted_indices.len() {
            let top_blk = sorted_indices[pos] >> live;
            let mut end = pos + 1;
            while end < sorted_indices.len() && (sorted_indices[end] >> live) == top_blk {
                end += 1;
            }
            scratch[..coeffs.len()].copy_from_slice(coeffs);
            if coeffs.len() < block_len {
                scratch[coeffs.len()..block_len].fill(S::ZERO);
            }
            self.eval_pruned_dif(fold_skip, live - 1, top_blk, &mut scratch[..block_len], &sorted_indices[pos..end], &mut out[pos..end]);
            pos = end;
        }
        out
    }

    /// One level `v` of the pruned DIF tree over block `blk` of layer `fold_skip + v`.
    fn eval_pruned_dif<S: Scalar<Base = B>>(
        &self,
        fold_skip: usize,
        v: usize,
        blk: usize,
        buf: &mut [S],
        indices: &[usize],
        out: &mut [S],
    ) {
        let half = 1usize << v;
        debug_assert_eq!(buf.len(), 2 * half);
        let layer = fold_skip + v;
        let (t0, t1, _) = self.pair(layer, blk);
        let bit = 1usize << v;
        let mid = indices.partition_point(|&idx| (idx & bit) == 0);
        let (lo, hi) = buf.split_at_mut(half);

        if v == 0 {
            if mid > 0 {
                out[0] = lo[0] + hi[0].mul_base(t0);
            }
            if mid < indices.len() {
                out[mid] = lo[0] + hi[0].mul_base(t1);
            }
            return;
        }

        if mid > 0 && mid < indices.len() {
            for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                let u = *l;
                let w = *h;
                *l = u + w.mul_base(t0);
                *h = u + w.mul_base(t1);
            }
            self.eval_pruned_dif(fold_skip, v - 1, blk * 2, lo, &indices[..mid], &mut out[..mid]);
            self.eval_pruned_dif(fold_skip, v - 1, blk * 2 + 1, hi, &indices[mid..], &mut out[mid..]);
        } else if mid == indices.len() {
            for j in 0..half {
                lo[j] += hi[j].mul_base(t0);
            }
            self.eval_pruned_dif(fold_skip, v - 1, blk * 2, lo, indices, out);
        } else {
            for j in 0..half {
                lo[j] += hi[j].mul_base(t1);
            }
            self.eval_pruned_dif(fold_skip, v - 1, blk * 2 + 1, lo, indices, out);
        }
    }
}

impl<B: PrimeField + Scalar<Base = B>> PairTwiddles<B> for FoldDomain<B> {
    #[inline]
    fn log_size(&self) -> usize {
        self.log_size
    }
    /// The members and the inverse of their difference (computed here: the prover's encoder never
    /// needs it, and a verifier reads few pairs).
    #[inline]
    fn pair(&self, s: usize, b: usize) -> (B, B, B) {
        let t0 = self.tw0[s][b];
        let t1 = match &self.tw1 {
            None => -t0,
            Some(tw1) => tw1[s][b],
        };
        (t0, t1, PrimeField::inverse(t0 - t1))
    }
}

/// The pairs on a verifier's query paths, keyed by `(layer, pair)`.
#[derive(Clone, Debug, Default)]
pub struct PathTwiddles<B: PrimeField> {
    pub log_size: usize,
    pub pairs: std::collections::HashMap<(usize, usize), (B, B, B)>,
}

impl<B: PrimeField + Scalar<Base = B>> PairTwiddles<B> for PathTwiddles<B> {
    #[inline]
    fn log_size(&self) -> usize {
        self.log_size
    }
    #[inline]
    fn pair(&self, s: usize, b: usize) -> (B, B, B) {
        *self.pairs.get(&(s, b)).unwrap_or_else(|| panic!("pair {b} of layer {s} is not on a query path"))
    }
}

impl<B: PrimeField + Scalar<Base = B>> PathTwiddles<B> {
    /// The pairs `needs` read from a whole domain.
    pub fn from_domain(dom: &FoldDomain<B>, needs: &[(usize, usize)]) -> Self {
        Self { log_size: dom.log_size, pairs: needs.iter().map(|&(s, b)| ((s, b), dom.pair(s, b))).collect() }
    }
}

/// Fold a natural-order base coefficient vector along the lowest `challenges.len()` variables
/// (`(1 - r) c[2i] + r c[2i+1]`, in lockstep with [`FoldDomain::fold_fiber`]).
pub fn fold_coeffs_base<S: Scalar>(coeffs: &[S::Base], challenges: &[S]) -> Vec<S> {
    if challenges.is_empty() {
        return coeffs.iter().copied().map(S::from_base).collect();
    }
    let r0 = challenges[0];
    let mut cur = fold_base(coeffs, r0);
    for &r in &challenges[1..] {
        fold_scalar_in_place(&mut cur, r);
    }
    cur
}

/// Fill `buf` with `n` entries by `f(offset, chunk)` on the worker pool, chunks of at least `min`
/// starting at multiples of `align`: into its memory when its capacity holds them (so a buffer
/// reused across rounds touches no fresh pages), else into a new buffer first touched by the
/// workers.
///
/// # Safety
/// `f` writes every entry of its chunk.
pub unsafe fn fill_chunks<T: Copy + Send>(buf: &mut Vec<T>, n: usize, align: usize, min: usize, f: impl Fn(usize, &mut [MaybeUninit<T>]) + Sync) {
    buf.clear();
    if buf.capacity() < n {
        *buf = Vec::with_capacity(n);
        par::advise_huge(buf.as_mut_ptr(), n);
    }
    par::for_each_aligned_chunk_mut(&mut buf.spare_capacity_mut()[..n], align, min.div_ceil(align), f);
    // SAFETY: the chunks tile `0..n` and `f` wrote each whole.
    unsafe { buf.set_len(n) };
}

/// The base-field table `v` folded by one variable (lowest bit) into scalars.
pub fn fold_base<S: Scalar>(v: &[S::Base], r: S) -> Vec<S> {
    let mut out = Vec::new();
    // SAFETY: `slices::fold_base` writes its whole output.
    unsafe {
        fill_chunks(&mut out, v.len() / 2, 8, PAR_MIN_PAIRS, |off, part| {
            slices::fold_base(&v[2 * off..2 * (off + part.len())], r, part);
        });
    }
    out
}

/// The table `v` folded by one variable (lowest bit) into a new one.
pub fn fold_scalars<S: Scalar>(v: &[S], r: S) -> Vec<S> {
    let mut out = Vec::new();
    // SAFETY: `slices::fold` writes its whole output.
    unsafe {
        fill_chunks(&mut out, v.len() / 2, 8, PAR_MIN_PAIRS, |off, part| {
            slices::fold(&v[2 * off..2 * (off + part.len())], r, part);
        });
    }
    out
}

/// The three sums of [`slices::sums`] over two whole tables, by the worker pool.
pub fn pair_sums<S: Scalar>(f: &[S], v: &[S]) -> [S; 3] {
    chunk_sums(f.len() / 2, |a, b| slices::sums(&f[2 * a..2 * b], &v[2 * a..2 * b]))
}

/// [`pair_sums`] with a base-field `v`.
pub fn pair_sums_base<S: Scalar>(f: &[S], v: &[S::Base]) -> [S; 3] {
    chunk_sums(f.len() / 2, |a, b| slices::sums_base(&f[2 * a..2 * b], &v[2 * a..2 * b]))
}

/// `Σ f(a, b)` over ranges `a .. b` that tile `0 .. pairs`.
fn chunk_sums<S: Scalar>(pairs: usize, f: impl Fn(usize, usize) -> [S; 3] + Sync) -> [S; 3] {
    const CHUNK: usize = 1024;
    par::fold_range(
        pairs.div_ceil(CHUNK),
        PAR_MIN_PAIRS / CHUNK,
        || [S::ZERO; 3],
        |acc, k| slices::add3(acc, f(k * CHUNK, ((k + 1) * CHUNK).min(pairs))),
        slices::add3,
    )
}

/// Fold a table by one variable (lowest bit) in place: `out[i] = (1 - r) v[2i] + r v[2i+1]`. A
/// table of at least `2 PAR_MIN_PAIRS` pairs is folded by the worker pool into a new buffer (the
/// same entries), which replaces it.
#[inline]
pub fn fold_scalar_in_place<S: Scalar>(v: &mut Vec<S>, r: S) {
    fold_scalar_swap(v, r, &mut Vec::new());
}

/// [`fold_scalar_in_place`] through a second buffer: a table of at least `2 PAR_MIN_PAIRS`
/// pairs is folded by the worker pool into `spare`'s memory ([`fill_chunks`]), and the two are
/// swapped, `spare` then holding the table before the fold. Smaller tables fold in place.
pub fn fold_scalar_swap<S: Scalar>(v: &mut Vec<S>, r: S, spare: &mut Vec<S>) {
    let half = v.len() / 2;
    if half >= 2 * PAR_MIN_PAIRS && par::threads() > 1 {
        let src = &v[..];
        // SAFETY: `slices::fold` writes its whole output.
        unsafe { fill_chunks(spare, half, 8, PAR_MIN_PAIRS, |off, part| slices::fold(&src[2 * off..2 * (off + part.len())], r, part)) };
        core::mem::swap(v, spare);
        return;
    }
    slices::fold_in_place(v, r);
}

/// Smallest per-worker share of a sumcheck/fold sweep worth dispatching to the pool.
pub const PAR_MIN_PAIRS: usize = 2048;

/// Multilinear equality table `eq(point, ·)` (LSB-first: index bit `k` pairs with `point[k]`).
pub fn eq_table<S: Scalar>(point: &[S]) -> Vec<S> {
    eq_table_scaled(point, S::ONE)
}

/// `scale * eq(point, ·)`, one multiplication per entry. A layer of at least `PAR_MIN_PAIRS`
/// pairs is split across the worker pool (each pair `(l, h)` is computed as on one thread), and
/// the table is first touched by the workers.
pub fn eq_table_scaled<S: Scalar>(point: &[S], scale: S) -> Vec<S> {
    let mut t = par::fill_vec(1usize << point.len(), S::ZERO, 1 << 14, |_, _| {});
    t[0] = scale;
    for (k, &r) in point.iter().enumerate() {
        if (1usize << k) >= PAR_MIN_PAIRS {
            par::for_each_block_pair_mut(&mut t[..2usize << k], 2usize << k, PAR_MIN_PAIRS, |_, lo, hi| {
                slices::eq_split(lo, hi, r);
            });
        } else {
            let (lo, hi) = t[..2usize << k].split_at_mut(1usize << k);
            slices::eq_split(lo, hi, r);
        }
    }
    t
}

/// `eq(a, b)` in `O(a.len())`.
pub fn eq_eval<S: Scalar>(a: &[S], b: &[S]) -> S {
    assert_eq!(a.len(), b.len());
    let mut acc = S::ONE;
    for (&x, &y) in a.iter().zip(b.iter()) {
        let xy = x * y;
        acc *= S::ONE - x - y + xy.double();
    }
    acc
}

/// Evaluate a multilinear base-field table at `point` (LSB-first).
pub fn mle_eval_base<S: Scalar>(vals: &[S::Base], point: &[S]) -> S {
    assert_eq!(vals.len(), 1usize << point.len());
    if point.is_empty() {
        return S::from_base(vals[0]);
    }
    fold_coeffs_base(vals, point)[0]
}

/// Evaluate a multilinear scalar table at `point` (LSB-first).
pub fn mle_eval_scalar<S: Scalar>(vals: &[S], point: &[S]) -> S {
    assert_eq!(vals.len(), 1usize << point.len());
    if point.is_empty() {
        return vals[0];
    }
    let r0 = point[0];
    let mut cur: Vec<S> = vals.chunks_exact(2).map(|p| p[0] + r0 * (p[1] - p[0])).collect();
    for &r in &point[1..] {
        fold_scalar_in_place(&mut cur, r);
    }
    cur[0]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp256::Fp256Ext2;
    use dsig_field::rng::XofRng;

    #[test]
    fn eq_table_scaled_matches_product_formula() {
        let mut rng = XofRng::from_seed([0x31; 32]);
        let point: Vec<Fp256Ext2> = (0..5).map(|_| <Fp256Ext2 as Scalar>::sample_rng(&mut rng)).collect();
        let scale = <Fp256Ext2 as Scalar>::sample_rng(&mut rng);
        let tbl = eq_table_scaled(&point, scale);
        for (idx, &got) in tbl.iter().enumerate() {
            let mut want = scale;
            for (k, &r) in point.iter().enumerate() {
                want *= if (idx >> k) & 1 == 1 { r } else { Fp256Ext2::ONE - r };
            }
            assert_eq!(got, want, "idx {idx}");
        }
    }
}
