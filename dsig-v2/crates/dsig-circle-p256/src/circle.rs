//! Circle group `C(F_{p_256}) = {(x, y) : x^2 + y^2 = 1}`, standard twin-coset domains,
//! DIF Circle-FFT (`Haböck-Levit-Papini ePrint 2024/278`), and exact lockstep Circle-BaseFold
//! fiber folding.

use std::sync::{Mutex, OnceLock};

use dsig_field::par;

use crate::fp256::{CircleScalar, Fp256};

/// Return a cached `&'static CircleDomain` for `log_size` (avoids recomputing twiddles on every proof).
pub fn cached_domain(log_size: usize) -> &'static CircleDomain {
    static CACHE: OnceLock<Mutex<Vec<(usize, &'static CircleDomain)>>> = OnceLock::new();
    let guard = CACHE.get_or_init(|| Mutex::new(Vec::new()));
    let mut list = guard.lock().unwrap();
    if let Some(&(_, dom)) = list.iter().find(|&&(k, _)| k == log_size) {
        return dom;
    }
    let leaked: &'static CircleDomain = Box::leak(Box::new(CircleDomain::new(log_size)));
    list.push((log_size, leaked));
    leaked
}

/// A point `(x, y)` on the unit circle `x^2 + y^2 = 1` over `F_{p_256}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CirclePoint {
    pub x: Fp256,
    pub y: Fp256,
}

impl CirclePoint {
    pub const IDENTITY: Self = Self { x: Fp256::ONE, y: Fp256::ZERO };
    pub const NEG_ONE: Self = Self { x: Fp256::ZERO.sub_const(Fp256::ONE), y: Fp256::ZERO };

    /// Pinned generator of the full `2^96`-order subgroup of `C(F_{p_256})`, derived from
    /// stereographic projection `t = 5` raised to `q_odd = (p_256 + 1) / 2^96`.
    pub const G96: Self = Self {
        x: Fp256::from_limbs([
            0x2c4e_7d2b_8214_7967,
            0x5d0d_4f3d_3d7f_b310,
            0xff17_ead5_d7db_fa99,
            0x95a4_c77a_6cb2_31fa,
        ]),
        y: Fp256::from_limbs([
            0xdcfb_c518_f81b_e13c,
            0x4052_5761_9768_a252,
            0x2af2_92a9_6930_9f17,
            0x75c3_99ab_6817_27ca,
        ]),
    };

    #[inline(always)]
    pub const fn is_on_circle(self) -> bool {
        let lhs = self.x.square().add_const(self.y.square());
        lhs.0[0] == Fp256::ONE.0[0]
            && lhs.0[1] == Fp256::ONE.0[1]
            && lhs.0[2] == Fp256::ONE.0[2]
            && lhs.0[3] == Fp256::ONE.0[3]
    }

    /// Group multiplication `(x1, y1) * (x2, y2) = (x1 x2 - y1 y2, x1 y2 + y1 x2)`.
    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        Self {
            x: self.x.mul_const(rhs.x).sub_const(self.y.mul_const(rhs.y)),
            y: self.x.mul_const(rhs.y).add_const(self.y.mul_const(rhs.x)),
        }
    }

    #[inline(always)]
    fn mul_fast(self, rhs: Self) -> Self {
        Self {
            x: self.x * rhs.x - self.y * rhs.y,
            y: self.x * rhs.y + self.y * rhs.x,
        }
    }

    /// Conjugate / inverse `J(x, y) = (x, -y)`.
    #[inline(always)]
    pub const fn conjugate(self) -> Self {
        Self { x: self.x, y: self.y.neg_const() }
    }

    /// Squaring map `pi(x, y) = (2 x^2 - 1, 2 x y)`.
    #[inline(always)]
    pub const fn square(self) -> Self {
        let x2 = self.x.square();
        Self {
            x: x2.double().sub_const(Fp256::ONE),
            y: self.x.mul_const(self.y).double(),
        }
    }

    /// Power `self^e`.
    pub fn pow_u64(self, mut e: u64) -> Self {
        let mut acc = Self::IDENTITY;
        let mut base = self;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul_fast(base);
            }
            base = base.square();
            e >>= 1;
        }
        acc
    }

    /// Generator `g_k` of exact order `2^k` (`1 <= k <= 96`).
    pub fn subgroup_gen(k: usize) -> Self {
        assert!((1..=96).contains(&k), "C(F_p256) 2-adicity is 96");
        let mut p = Self::G96;
        for _ in 0..(96 - k) {
            p = p.square();
        }
        p
    }
}

/// The `pi_x` halving coordinate map `x -> 2 x^2 - 1`.
#[inline(always)]
pub const fn pi_x(x: Fp256) -> Fp256 {
    x.square().double().sub_const(Fp256::ONE)
}

/// Standard twin-coset domain `D_m` of size `2^m` (`m >= 2`) ordered in exact contiguous
/// folding-fiber layout:
/// * `layer_twiddles[0]` (len `2^{m-1}`): `y`-coordinates of the first point of each `J`-pair;
/// * `layer_twiddles[s]` (`1 <= s <= m-1`, len `2^{m-1-s}`): `pi_x^{(s-1)}(x)` twiddles for
///   step `s`;
/// * `inv_2twiddles[s]` (same shape): `(2 * twiddle)^{-1}` precomputed via Montgomery batch inverse
///   for fast BaseFold folding and inverse Circle-FFT.
#[derive(Clone, Debug)]
pub struct CircleDomain {
    pub log_size: usize,
    /// `layer_twiddles[s]` has length `2^(log_size - 1 - s)` for `s = 0..log_size`.
    pub layer_twiddles: Vec<Vec<Fp256>>,
    /// `inv_2twiddles[s][i] = (2 * layer_twiddles[s][i])^{-1}` for `s = 0..log_size`.
    pub inv_2twiddles: Vec<Vec<Fp256>>,
}

impl CircleDomain {
    /// Construct the standard twin-coset domain `D_m` of size `2^m` (`2 <= m <= 24`).
    pub fn new(log_size: usize) -> Self {
        assert!((2..=24).contains(&log_size), "supported domain log_size in 2..=24");
        let mut exps: Vec<Vec<u64>> = Vec::with_capacity(log_size + 1);
        exps.push(Vec::new());
        exps.push(vec![1u64]);
        for level in 2..=log_size {
            let prev = &exps[level - 1];
            let sum = 1u64 << level;
            let mut cur = Vec::with_capacity(prev.len() * 2);
            for &e in prev {
                cur.push(e);
                cur.push(sum - e);
            }
            exps.push(cur);
        }

        let mut layer_twiddles: Vec<Vec<Fp256>> = vec![Vec::new(); log_size];

        for s in 1..log_size {
            let level = log_size - s;
            let g = CirclePoint::subgroup_gen(level + 2);
            let g_sq = g.square();
            let half_odd = 1usize << (level - 1);
            let mut odd_x = Vec::with_capacity(half_odd);
            let mut cur = g;
            for _ in 0..half_odd {
                odd_x.push(cur.x);
                cur = cur.mul_fast(g_sq);
            }
            let tw: Vec<Fp256> = exps[level]
                .iter()
                .map(|&e| odd_x[((e - 1) >> 1) as usize])
                .collect();
            layer_twiddles[s] = tw;
        }

        {
            let g = CirclePoint::subgroup_gen(log_size + 1);
            let g_sq = g.square();
            let half_odd = 1usize << (log_size - 1);
            let mut odd_y = Vec::with_capacity(half_odd);
            let mut cur = g;
            for _ in 0..half_odd {
                odd_y.push(cur.y);
                cur = cur.mul_fast(g_sq);
            }
            layer_twiddles[0] = exps[log_size]
                .iter()
                .map(|&e| odd_y[((e - 1) >> 1) as usize])
                .collect();
        }

        let mut inv_2twiddles = Vec::with_capacity(log_size);
        for tw in &layer_twiddles {
            let mut inv: Vec<Fp256> = tw.iter().map(|&w| w.double_fast()).collect();
            Fp256::batch_inverse(&mut inv);
            inv_2twiddles.push(inv);
        }

        Self { log_size, layer_twiddles, inv_2twiddles }
    }

    #[inline]
    pub fn size(&self) -> usize {
        1usize << self.log_size
    }

    /// Return the exact `(x, y)` coordinates of all `2^log_size` points in contiguous fiber order.
    pub fn points(&self) -> Vec<CirclePoint> {
        let g = CirclePoint::subgroup_gen(self.log_size + 1);
        let g_sq = g.square();
        let half_odd = 1usize << (self.log_size - 1);
        let mut odd_pts = Vec::with_capacity(half_odd);
        let mut cur = g;
        for _ in 0..half_odd {
            odd_pts.push(cur);
            cur = cur.mul_fast(g_sq);
        }
        let mut exps = vec![1u64];
        for level in 2..=self.log_size {
            let sum = 1u64 << level;
            let mut next = Vec::with_capacity(exps.len() * 2);
            for &e in &exps {
                next.push(e);
                next.push(sum - e);
            }
            exps = next;
        }
        let mut pts = Vec::with_capacity(self.size());
        for &e in &exps {
            let p = odd_pts[((e - 1) >> 1) as usize];
            pts.push(p);
            pts.push(p.conjugate());
        }
        pts
    }

    /// Evaluate a base-field circle polynomial `coeffs[0..deg]` (`deg <= 2^log_size`) on `D_m`
    /// in natural basis order `b_k(x, y) = y^{k_0} x^{k_1} pi_x(x)^{k_2} ...`, landing in
    /// contiguous folding-fiber order.
    pub fn fft_base(&self, coeffs: &[Fp256]) -> Vec<Fp256> {
        let n = self.size();
        assert!(coeffs.len() <= n);
        let mut buf = vec![Fp256::ZERO; n];
        let live_layers = replicate_low_degree(&mut buf, coeffs, self.log_size);
        self.fft_layers::<Fp256>(&mut buf, 0, live_layers);
        buf
    }

    /// Evaluate a polynomial on the `fold_skip`-times folded domain `D^{(fold_skip)}` (of size
    /// `2^(log_size - fold_skip)`) using the top `log_size - fold_skip` butterfly layers.
    pub fn fft_folded_scalar<S: CircleScalar>(&self, coeffs: &[S], fold_skip: usize) -> Vec<S> {
        assert!(fold_skip < self.log_size);
        let n = 1usize << (self.log_size - fold_skip);
        assert!(coeffs.len() <= n);
        let mut buf = vec![S::ZERO; n];
        let live_layers = replicate_low_degree(&mut buf, coeffs, self.log_size - fold_skip);
        self.fft_layers::<S>(&mut buf, fold_skip, live_layers);
        buf
    }

    /// Evaluate `coeffs` at the single point `idx` of the `fold_skip`-times folded domain.
    pub fn eval_folded_at<S: CircleScalar>(&self, coeffs: &[S], fold_skip: usize, idx: usize) -> S {
        assert!(fold_skip < self.log_size);
        let vars = self.log_size - fold_skip;
        assert!(coeffs.len() <= 1usize << vars && idx < 1usize << vars);
        if coeffs.is_empty() {
            return S::ZERO;
        }
        let live = coeffs.len().next_power_of_two().trailing_zeros() as usize;
        let mut cur = coeffs.to_vec();
        cur.resize(1usize << live, S::ZERO);
        for v in 0..live {
            let tw = self.layer_twiddles[fold_skip + v][idx >> (v + 1)];
            let z = if (idx >> v) & 1 == 1 { -tw } else { tw };
            let half = cur.len() / 2;
            for i in 0..half {
                cur[i] = cur[2 * i] + cur[2 * i + 1].mul_base(z);
            }
            cur.truncate(half);
        }
        cur[0]
    }

    /// Evaluate `coeffs` at all `sorted_indices` (ascending unique) of `D^{(fold_skip)}` via a
    /// pruned top-down DIF tree, sharing butterflies across queries that fall in the same coset
    /// subtrees and using a single scratch buffer (bit-identical to `eval_folded_at`).
    pub fn eval_folded_batch<S: CircleScalar>(
        &self,
        coeffs: &[S],
        fold_skip: usize,
        sorted_indices: &[usize],
    ) -> Vec<S> {
        assert!(fold_skip < self.log_size);
        let vars = self.log_size - fold_skip;
        let dom_len = 1usize << vars;
        assert!(coeffs.len() <= dom_len);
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

        // One flat scratch buffer of length `block_len` reused across all top blocks.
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
            self.eval_pruned_dif(
                fold_skip,
                live - 1,
                top_blk,
                &mut scratch[..block_len],
                &sorted_indices[pos..end],
                &mut out[pos..end],
            );
            pos = end;
        }
        out
    }

    fn eval_pruned_dif<S: CircleScalar>(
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
        let tw = self.layer_twiddles[fold_skip + v][blk];
        let bit = 1usize << v;
        let mid = indices.partition_point(|&idx| (idx & bit) == 0);
        let (lo, hi) = buf.split_at_mut(half);

        if v == 0 {
            let u = lo[0];
            let t = hi[0].mul_base(tw);
            if mid > 0 {
                out[0] = u + t;
            }
            if mid < indices.len() {
                out[mid] = u - t;
            }
            return;
        }

        if mid > 0 && mid < indices.len() {
            S::butterfly_block(lo, hi, tw);
            self.eval_pruned_dif(fold_skip, v - 1, blk * 2, lo, &indices[..mid], &mut out[..mid]);
            self.eval_pruned_dif(fold_skip, v - 1, blk * 2 + 1, hi, &indices[mid..], &mut out[mid..]);
        } else if mid == indices.len() {
            for j in 0..half {
                lo[j] += hi[j].mul_base(tw);
            }
            self.eval_pruned_dif(fold_skip, v - 1, blk * 2, lo, indices, out);
        } else {
            for j in 0..half {
                lo[j] -= hi[j].mul_base(tw);
            }
            self.eval_pruned_dif(fold_skip, v - 1, blk * 2 + 1, lo, indices, out);
        }
    }

    /// L1-cache-tiled DIF Circle-FFT running `live_layers` layers (`min_layer + live_layers - 1`
    /// down to `min_layer`) in place on `buf`.
    ///
    /// Layers above the L1 tile size run one layer at a time (only 2–3 layers for our `log_deg <= 13`
    /// proofs); all bottom `<= tile_log` layers fuse into a SINGLE parallel pass over L1-resident
    /// tiles (`32 KiB` per tile), eliminating ~10 full RAM round-trips and thread-pool barriers.
    fn fft_layers<S: CircleScalar>(&self, buf: &mut [S], min_layer: usize, live_layers: usize) {
        let n = buf.len();
        debug_assert_eq!(n, 1usize << (self.log_size - min_layer));
        debug_assert!(live_layers <= self.log_size - min_layer);
        if live_layers == 0 {
            return;
        }

        // Target ~32 KiB L1 tiles: 1024 Fp256 (32 B) or 512 Fp256Ext2 (64 B).
        let max_tile_log = if S::BYTES <= 32 { 10usize } else { 9usize };
        let tile_layers = live_layers.min(max_tile_log);

        // 1. Top layers above the L1 tile size (usually 0..3 layers).
        for layer in (min_layer + tile_layers..min_layer + live_layers).rev() {
            let half = 1usize << (layer - min_layer);
            let block_len = half * 2;
            let twiddles = &self.layer_twiddles[layer];
            debug_assert_eq!(twiddles.len() * block_len, n);
            if twiddles.len() >= 8 && n >= 16384 {
                par::for_each_aligned_chunk_mut(buf, block_len, 2, |off, part| {
                    let start_blk = off / block_len;
                    for (local_idx, block) in part.chunks_exact_mut(block_len).enumerate() {
                        let tw = twiddles[start_blk + local_idx];
                        let (lo, hi) = block.split_at_mut(half);
                        S::butterfly_block(lo, hi, tw);
                    }
                });
            } else {
                for (block_idx, block) in buf.chunks_exact_mut(block_len).enumerate() {
                    let tw = twiddles[block_idx];
                    let (lo, hi) = block.split_at_mut(half);
                    S::butterfly_block(lo, hi, tw);
                }
            }
        }

        // 2. Bottom `tile_layers` fused into ONE parallel pass over L1-resident tiles.
        let tile_len = 1usize << tile_layers;
        let tw_slices: Vec<&[Fp256]> = (0..tile_layers)
            .map(|s| self.layer_twiddles[min_layer + s].as_slice())
            .collect();
        let num_tiles = n / tile_len;
        if num_tiles >= 8 && n >= 8192 {
            // At least 4 tiles per worker task to amortize thread-pool wakeup.
            let min_tiles = (num_tiles / 64).clamp(1, 8);
            par::for_each_aligned_chunk_mut(buf, tile_len, min_tiles, |off, part| {
                let start_tile = off / tile_len;
                for (local, tile) in part.chunks_exact_mut(tile_len).enumerate() {
                    S::fft_tile(tile, &tw_slices, start_tile + local);
                }
            });
        } else {
            for (tile_idx, tile) in buf.chunks_exact_mut(tile_len).enumerate() {
                S::fft_tile(tile, &tw_slices, tile_idx);
            }
        }
    }

    /// Fold a single contiguous `2^steps`-point base-field fiber at `fiber_idx` by challenges
    /// `challenges[0..steps]` (`(1 - r_s) * even + r_s * odd`), returning the single folded scalar.
    pub fn fold_fiber<S: CircleScalar>(
        &self,
        fiber_idx: usize,
        fiber: &[Fp256],
        challenges: &[S],
    ) -> S {
        let steps = challenges.len();
        assert_eq!(fiber.len(), 1usize << steps);
        assert!(steps < self.log_size);

        let r0 = challenges[0];
        let pairs0 = 1usize << (steps - 1);
        let base_off0 = fiber_idx * pairs0;
        let inv0 = &self.inv_2twiddles[0];

        // Stack fast path for all production `fold0 <= 4` (`pairs0 <= 8`).
        if pairs0 <= 16 {
            let mut cur = [S::ZERO; 16];
            for t in 0..pairs0 {
                let v0 = fiber[2 * t];
                let v1 = fiber[2 * t + 1];
                let even = (v0 + v1) * Fp256::INV2;
                let odd = (v0 - v1) * inv0[base_off0 + t];
                let diff = odd - even;
                cur[t] = S::from_base(even) + r0.mul_base(diff);
            }
            for s in 1..steps {
                let rs = challenges[s];
                let pairs = 1usize << (steps - 1 - s);
                let base_off = fiber_idx * pairs;
                let inv_s = &self.inv_2twiddles[s];
                for t in 0..pairs {
                    let v0 = cur[2 * t];
                    let v1 = cur[2 * t + 1];
                    let even = (v0 + v1).mul_base(Fp256::INV2);
                    let odd = (v0 - v1).mul_base(inv_s[base_off + t]);
                    cur[t] = even + rs * (odd - even);
                }
            }
            return cur[0];
        }

        let mut cur: Vec<S> = Vec::with_capacity(pairs0);
        for t in 0..pairs0 {
            let v0 = fiber[2 * t];
            let v1 = fiber[2 * t + 1];
            let even = (v0 + v1) * Fp256::INV2;
            let odd = (v0 - v1) * inv0[base_off0 + t];
            let diff = odd - even;
            cur.push(S::from_base(even) + r0.mul_base(diff));
        }
        for s in 1..steps {
            let rs = challenges[s];
            let pairs = 1usize << (steps - 1 - s);
            let base_off = fiber_idx * pairs;
            let inv_s = &self.inv_2twiddles[s];
            for t in 0..pairs {
                let v0 = cur[2 * t];
                let v1 = cur[2 * t + 1];
                let even = (v0 + v1).mul_base(Fp256::INV2);
                let odd = (v0 - v1).mul_base(inv_s[base_off + t]);
                cur[t] = even + rs * (odd - even);
            }
            cur.truncate(pairs);
        }
        cur[0]
    }
}

/// Load `coeffs` into the `2^vars`-element DIF buffer `buf` with every butterfly layer whose high
/// half is identically zero already applied, returning how many bottom layers remain.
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

/// Fold a natural-order coefficient vector `c[0..2^n]` along the lowest `challenges.len()`
/// variables using `(1 - r) * c[2i] + r * c[2i+1]` (exact lockstep with `CircleDomain::fold_fiber`
/// and multilinear evaluation `mle_eval`).
pub fn fold_coeffs_base<S: CircleScalar>(coeffs: &[Fp256], challenges: &[S]) -> Vec<S> {
    if challenges.is_empty() {
        return coeffs.iter().copied().map(S::from_base).collect();
    }
    let r0 = challenges[0];
    let mut cur: Vec<S> = coeffs
        .chunks_exact(2)
        .map(|p| S::from_base(p[0]) + r0.mul_base(p[1] - p[0]))
        .collect();
    for &r in &challenges[1..] {
        fold_scalar_in_place(&mut cur, r);
    }
    cur
}

/// Fold a scalar-field table `v[0..2^n]` by a single variable `r` (lowest bit) in place,
/// truncating `v` to half length (`out[i] = (1 - r) * v[2i] + r * v[2i+1]`).
#[inline]
pub fn fold_scalar_in_place<S: CircleScalar>(v: &mut Vec<S>, r: S) {
    let half = v.len() / 2;
    for i in 0..half {
        let a = v[2 * i];
        let b = v[2 * i + 1];
        v[i] = a + r * (b - a);
    }
    v.truncate(half);
}

/// Fold a scalar-field table `v[0..2^n]` by a single variable `r` (lowest bit):
/// `out[i] = (1 - r) * v[2i] + r * v[2i+1]`.
pub fn fold_scalar_step<S: CircleScalar>(v: &[S], r: S) -> Vec<S> {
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

/// Smallest per-worker share of a sumcheck/fold sweep worth dispatching to the pool
/// (tuned to avoid cross-CCX barrier contention on high-core-count CPUs).
pub const PAR_MIN_PAIRS: usize = 2048;

/// Multilinear equality table `eq(point, ·)` of length `2^(point.len())` (LSB-first: index `idx`
/// uses bit `k` with `point[k]`, matching `fold_scalar_step` and `mle_eval_scalar`).
pub fn eq_table<S: CircleScalar>(point: &[S]) -> Vec<S> {
    eq_table_scaled(point, S::ONE)
}

/// `scale * eq(point, ·)`, built in place with one multiplication per entry
/// (`v * (1 - r) = v - v * r`).
pub fn eq_table_scaled<S: CircleScalar>(point: &[S], scale: S) -> Vec<S> {
    let mut t = vec![S::ZERO; 1usize << point.len()];
    t[0] = scale;
    for (k, &r) in point.iter().enumerate() {
        let (lo, hi) = t[..2usize << k].split_at_mut(1usize << k);
        for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
            let prod = *l * r;
            *h = prod;
            *l -= prod;
        }
    }
    t
}

/// Evaluate `eq(a, b)` in `O(a.len())`.
pub fn eq_eval<S: CircleScalar>(a: &[S], b: &[S]) -> S {
    assert_eq!(a.len(), b.len());
    let mut acc = S::ONE;
    for (&x, &y) in a.iter().zip(b.iter()) {
        // x*y + (1-x)*(1-y) = 1 - x - y + 2*x*y
        let xy = x * y;
        let term = S::ONE - x - y + xy.double();
        acc *= term;
    }
    acc
}

/// Evaluate a multilinear base-field table `vals[0..2^n]` at `point[0..n]` (LSB-first).
pub fn mle_eval_base<S: CircleScalar>(vals: &[Fp256], point: &[S]) -> S {
    assert_eq!(vals.len(), 1usize << point.len());
    if point.is_empty() {
        return S::from_base(vals[0]);
    }
    let folded = fold_coeffs_base(vals, point);
    folded[0]
}

/// Evaluate a multilinear scalar table `vals[0..2^n]` at `point[0..n]` (LSB-first).
pub fn mle_eval_scalar<S: CircleScalar>(vals: &[S], point: &[S]) -> S {
    assert_eq!(vals.len(), 1usize << point.len());
    if point.is_empty() {
        return vals[0];
    }
    let mut cur = Vec::with_capacity(vals.len() / 2);
    let r0 = point[0];
    for p in vals.chunks_exact(2) {
        cur.push(p[0] + r0 * (p[1] - p[0]));
    }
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

    /// Direct reference evaluation of `sum_k coeffs[k] * b_k(x, y)` at `(x, y)`.
    fn eval_direct(coeffs: &[Fp256], pt: CirclePoint, log_n: usize) -> Fp256 {
        let mut coords = Vec::with_capacity(log_n);
        coords.push(pt.y);
        if log_n >= 2 {
            let mut x = pt.x;
            coords.push(x);
            for _ in 2..log_n {
                x = pi_x(x);
                coords.push(x);
            }
        }
        let mut sum = Fp256::ZERO;
        for (k, &c) in coeffs.iter().enumerate() {
            let mut basis = Fp256::ONE;
            for j in 0..log_n {
                if (k >> j) & 1 == 1 {
                    basis *= coords[j];
                }
            }
            sum += c * basis;
        }
        sum
    }

    #[test]
    fn g96_has_exact_order_2_pow_96() {
        assert!(CirclePoint::G96.is_on_circle());
        let mut p = CirclePoint::G96;
        for _ in 0..95 {
            p = p.square();
            assert!(p.is_on_circle());
        }
        assert_eq!(p, CirclePoint::NEG_ONE);
        assert_eq!(p.square(), CirclePoint::IDENTITY);
    }

    #[test]
    fn circle_fft_matches_direct_evaluation_and_folding_lockstep() {
        let mut rng = XofRng::from_seed([0x17; 32]);
        for log_n in [4usize, 6] {
            let log_m = log_n + 3; // rate 1/8
            let dom = CircleDomain::new(log_m);
            let pts = dom.points();
            assert_eq!(pts.len(), dom.size());
            for &p in &pts {
                assert!(p.is_on_circle());
            }

            let coeffs: Vec<Fp256> = (0..(1 << log_n)).map(|_| Fp256::sample_rng(&mut rng)).collect();
            let evals = dom.fft_base(&coeffs);

            for (i, &pt) in pts.iter().enumerate() {
                assert_eq!(evals[i], eval_direct(&coeffs, pt, log_n), "mismatch at idx {i}");
            }

            let f0 = 3usize;
            let ch_base: Vec<Fp256> = (0..f0).map(|_| Fp256::sample_rng(&mut rng)).collect();
            let folded_c_base = fold_coeffs_base(&coeffs, &ch_base);
            let folded_eval_base = dom.fft_folded_scalar(&folded_c_base, f0);
            for (fib_idx, fiber) in evals.chunks_exact(1 << f0).enumerate() {
                let got = dom.fold_fiber(fib_idx, fiber, &ch_base);
                assert_eq!(got, folded_eval_base[fib_idx], "Fp256 fold mismatch at fiber {fib_idx}");
            }

            let ch_ext: Vec<Fp256Ext2> = (0..f0).map(|_| Fp256Ext2::sample_rng(&mut rng)).collect();
            let folded_c_ext = fold_coeffs_base(&coeffs, &ch_ext);
            let folded_eval_ext = dom.fft_folded_scalar(&folded_c_ext, f0);
            for (fib_idx, fiber) in evals.chunks_exact(1 << f0).enumerate() {
                let got = dom.fold_fiber(fib_idx, fiber, &ch_ext);
                assert_eq!(got, folded_eval_ext[fib_idx], "Fp256Ext2 fold mismatch at fiber {fib_idx}");
            }

            let all_idx: Vec<usize> = (0..folded_eval_base.len()).collect();
            let odd_idx: Vec<usize> = (0..folded_eval_base.len()).filter(|i| i % 3 == 1).collect();
            assert_eq!(dom.eval_folded_batch(&folded_c_base, f0, &all_idx), folded_eval_base);
            assert_eq!(dom.eval_folded_batch(&folded_c_ext, f0, &all_idx), folded_eval_ext);
            for (k, &idx) in odd_idx.iter().enumerate() {
                assert_eq!(dom.eval_folded_batch(&folded_c_base, f0, &odd_idx)[k], folded_eval_base[idx]);
                assert_eq!(dom.eval_folded_batch(&folded_c_ext, f0, &odd_idx)[k], folded_eval_ext[idx]);
            }
            for (idx, &want) in folded_eval_base.iter().enumerate() {
                assert_eq!(dom.eval_folded_at(&folded_c_base, f0, idx), want, "Fp256 point eval at {idx}");
            }
            for (idx, &want) in folded_eval_ext.iter().enumerate() {
                assert_eq!(dom.eval_folded_at(&folded_c_ext, f0, idx), want, "Fp256Ext2 point eval at {idx}");
            }
        }
    }

    #[test]
    fn low_degree_replication_matches_direct_evaluation_for_partial_blocks() {
        let mut rng = XofRng::from_seed([0x29; 32]);
        let dom = CircleDomain::new(7);
        let pts = dom.points();
        for len in [0usize, 1, 3, 5, 16, 33, 64, 127, 128] {
            let coeffs: Vec<Fp256> = (0..len).map(|_| Fp256::sample_rng(&mut rng)).collect();
            let evals = dom.fft_base(&coeffs);
            for (i, &pt) in pts.iter().enumerate() {
                assert_eq!(evals[i], eval_direct(&coeffs, pt, 7), "len {len}, idx {i}");
            }
            let folded = dom.fft_folded_scalar(&coeffs[..len.min(32)], 2);
            let all_idx: Vec<usize> = (0..folded.len()).collect();
            assert_eq!(dom.eval_folded_batch(&coeffs[..len.min(32)], 2, &all_idx), folded);
            for (idx, &want) in folded.iter().enumerate() {
                assert_eq!(dom.eval_folded_at(&coeffs[..len.min(32)], 2, idx), want, "len {len}, folded idx {idx}");
            }
        }
    }

    #[test]
    fn eq_table_scaled_matches_product_formula() {
        let mut rng = XofRng::from_seed([0x31; 32]);
        let point: Vec<Fp256Ext2> = (0..5).map(|_| Fp256Ext2::sample_rng(&mut rng)).collect();
        let scale = Fp256Ext2::sample_rng(&mut rng);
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
