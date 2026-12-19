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

use dsig_field::par;

use crate::field::{PrimeField, Scalar};

/// A folding domain of size `2^log_size` over the base field `B`.
#[derive(Clone, Debug)]
pub struct FoldDomain<B: PrimeField> {
    pub log_size: usize,
    /// `tw0[s]` has length `2^(log_size - 1 - s)`: the layer-`s` coordinate of each pair's first member.
    pub tw0: Vec<Vec<B>>,
    /// `tw1[s]`: the second members' coordinates; `None` for symmetric domains (`tw1 = -tw0`).
    pub tw1: Option<Vec<Vec<B>>>,
}

impl<B: PrimeField + Scalar<Base = B>> FoldDomain<B> {
    /// A symmetric domain from its first-member twiddles.
    pub fn symmetric(log_size: usize, tw0: Vec<Vec<B>>) -> Self {
        assert!(tw0.iter().flatten().all(|w| !PrimeField::is_zero(*w)), "pair members must differ");
        Self { log_size, tw0, tw1: None }
    }

    /// A general domain from both members' twiddles (every pair's members distinct).
    pub fn general(log_size: usize, tw0: Vec<Vec<B>>, tw1: Vec<Vec<B>>) -> Self {
        assert!(
            tw0.iter().zip(&tw1).all(|(a, b)| a.iter().zip(b).all(|(x, y)| x != y)),
            "pair members must differ"
        );
        Self { log_size, tw0, tw1: Some(tw1) }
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
    pub fn fft_base(&self, coeffs: &[B]) -> Vec<B> {
        let n = self.size();
        assert!(coeffs.len() <= n);
        let mut buf = vec![<B as PrimeField>::ZERO; n];
        let live_layers = replicate_low_degree(&mut buf, coeffs, self.log_size);
        self.fft_layers::<B>(&mut buf, 0, live_layers);
        buf
    }

    /// Evaluate on the `fold_skip`-times folded domain (size `2^(log_size - fold_skip)`).
    pub fn fft_folded_scalar<S: Scalar<Base = B>>(&self, coeffs: &[S], fold_skip: usize) -> Vec<S> {
        assert!(fold_skip < self.log_size);
        let n = 1usize << (self.log_size - fold_skip);
        assert!(coeffs.len() <= n);
        let mut buf = vec![S::ZERO; n];
        let live_layers = replicate_low_degree(&mut buf, coeffs, self.log_size - fold_skip);
        self.fft_layers::<S>(&mut buf, fold_skip, live_layers);
        buf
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
        let tws: Vec<&[B]> = (0..tile_layers).map(|s| self.tw0[min_layer + s].as_slice()).collect();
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

/// Load `coeffs` into the `2^vars`-element DIF buffer with every butterfly layer whose high half is
/// identically zero already applied, returning how many bottom layers remain.
fn replicate_low_degree<T: Copy>(buf: &mut [T], coeffs: &[T], vars: usize) -> usize {
    debug_assert_eq!(buf.len(), 1usize << vars);
    let live = coeffs.len().next_power_of_two().trailing_zeros() as usize;
    let block = 1usize << live;
    buf[..coeffs.len()].copy_from_slice(coeffs);
    let (first, rest) = buf.split_at_mut(block);
    for dst in rest.chunks_exact_mut(block) {
        dst.copy_from_slice(first);
    }
    live
}

/// Fold a natural-order base coefficient vector along the lowest `challenges.len()` variables
/// (`(1 - r) c[2i] + r c[2i+1]`, in lockstep with [`FoldDomain::fold_fiber`]).
pub fn fold_coeffs_base<S: Scalar>(coeffs: &[S::Base], challenges: &[S]) -> Vec<S> {
    if challenges.is_empty() {
        return coeffs.iter().copied().map(S::from_base).collect();
    }
    let r0 = challenges[0];
    let mut cur: Vec<S> =
        coeffs.chunks_exact(2).map(|p| S::from_base(p[0]) + r0.mul_base(p[1] - p[0])).collect();
    for &r in &challenges[1..] {
        fold_scalar_in_place(&mut cur, r);
    }
    cur
}

/// Fold a table by one variable (lowest bit) in place: `out[i] = (1 - r) v[2i] + r v[2i+1]`. A
/// table of at least `2 PAR_MIN_PAIRS` pairs is folded by the worker pool into a new buffer
/// ([`fold_scalar_step`], the same entries), which replaces it.
#[inline]
pub fn fold_scalar_in_place<S: Scalar>(v: &mut Vec<S>, r: S) {
    fold_scalar_swap(v, r, &mut Vec::new());
}

/// Make `buf` the `n` entries `f(0), .., f(n - 1)`, written by the worker pool into its memory
/// when its capacity holds them (so a buffer reused across rounds touches no fresh pages), else
/// into a new buffer first touched by the workers.
pub fn fill_scalars<S: Scalar>(buf: &mut Vec<S>, n: usize, f: impl Fn(usize) -> S + Sync) {
    if buf.capacity() < n {
        *buf = par::map_range(n, PAR_MIN_PAIRS, f);
        return;
    }
    buf.clear();
    par::for_each_chunk_mut(&mut buf.spare_capacity_mut()[..n], PAR_MIN_PAIRS, |off, part| {
        for (k, slot) in part.iter_mut().enumerate() {
            slot.write(f(off + k));
        }
    });
    // SAFETY: the chunks tile `0..n`, and each entry was written above.
    unsafe { buf.set_len(n) };
}

/// Zero `buf` to `n` entries ([`fill_scalars`]).
pub fn zeroed_scalars<S: Scalar>(buf: &mut Vec<S>, n: usize) {
    fill_scalars(buf, n, |_| S::ZERO);
}

/// [`fold_scalar_in_place`] through a second buffer: a table of at least `2 PAR_MIN_PAIRS`
/// pairs is folded by the worker pool into `spare`'s memory ([`fill_scalars`]), and the two are
/// swapped, `spare` then holding the table before the fold. Smaller tables fold in place. The
/// entries are those of [`fold_scalar_step`].
pub fn fold_scalar_swap<S: Scalar>(v: &mut Vec<S>, r: S, spare: &mut Vec<S>) {
    let half = v.len() / 2;
    if half >= 2 * PAR_MIN_PAIRS && par::threads() > 1 {
        let src = &v[..];
        fill_scalars(spare, half, |i| {
            let (a, b) = (src[2 * i], src[2 * i + 1]);
            a + r * (b - a)
        });
        core::mem::swap(v, spare);
        return;
    }
    for i in 0..half {
        let a = v[2 * i];
        let b = v[2 * i + 1];
        v[i] = a + r * (b - a);
    }
    v.truncate(half);
}

/// Fold a table by one variable (lowest bit): `out[i] = (1 - r) v[2i] + r v[2i+1]`.
pub fn fold_scalar_step<S: Scalar>(v: &[S], r: S) -> Vec<S> {
    let half = v.len() / 2;
    if half < PAR_MIN_PAIRS {
        let mut out = Vec::with_capacity(half);
        for i in 0..half {
            let a = v[2 * i];
            let b = v[2 * i + 1];
            out.push(a + r * (b - a));
        }
        return out;
    }
    par::map_range(half, PAR_MIN_PAIRS, |i| {
        let a = v[2 * i];
        let b = v[2 * i + 1];
        a + r * (b - a)
    })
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
    let split = |l: &mut S, h: &mut S, r: S| {
        let prod = *l * r;
        *h = prod;
        *l -= prod;
    };
    for (k, &r) in point.iter().enumerate() {
        if (1usize << k) >= PAR_MIN_PAIRS {
            par::for_each_block_pair_mut(&mut t[..2usize << k], 2usize << k, PAR_MIN_PAIRS, |_, lo, hi| {
                for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                    split(l, h, r);
                }
            });
        } else {
            let (lo, hi) = t[..2usize << k].split_at_mut(1usize << k);
            for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                split(l, h, r);
            }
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
