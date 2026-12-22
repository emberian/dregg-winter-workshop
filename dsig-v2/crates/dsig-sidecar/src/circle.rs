//! Circle group `C(F_{p_256}) = {(x, y) : x^2 + y^2 = 1}` and its standard twin-coset domains
//! (Haböck–Levit–Papini, ePrint 2024/278): the symmetric [`FoldDomain`] of `F_{p_256}`, available
//! because `2^96` divides `p_256 + 1`.

use std::sync::{Mutex, OnceLock};

use crate::domain::FoldDomain;
use crate::fp256::Fp256;

/// The cached circle domain of size `2^log_size` (`2 <= log_size <= 24`).
pub fn cached_domain(log_size: usize) -> &'static FoldDomain<Fp256> {
    static CACHE: OnceLock<Mutex<Vec<(usize, &'static FoldDomain<Fp256>)>>> = OnceLock::new();
    let guard = CACHE.get_or_init(|| Mutex::new(Vec::new()));
    let mut list = guard.lock().unwrap();
    if let Some(&(_, dom)) = list.iter().find(|&&(k, _)| k == log_size) {
        return dom;
    }
    let leaked: &'static FoldDomain<Fp256> = Box::leak(Box::new(circle_domain(log_size)));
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

/// Odd exponents `e` of the standard twin-coset `D_level` in contiguous fiber order.
fn twin_coset_exponents(log_size: usize) -> Vec<Vec<u64>> {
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
    exps
}

/// The standard twin-coset domain `D_m` of size `2^m` (`2 <= m <= 24`) in contiguous folding-fiber
/// order: layer 0 twiddles are the `y`-coordinates of the first point of each `J`-pair, layer
/// `s >= 1` twiddles the `pi_x^{(s-1)}(x)` coordinates; pairs are `(P, J(P))`, so `tw1 = -tw0`.
pub fn circle_domain(log_size: usize) -> FoldDomain<Fp256> {
    assert!((2..=24).contains(&log_size), "supported domain log_size in 2..=24");
    let exps = twin_coset_exponents(log_size);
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
        layer_twiddles[s] = exps[level].iter().map(|&e| odd_x[((e - 1) >> 1) as usize]).collect();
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
        layer_twiddles[0] = exps[log_size].iter().map(|&e| odd_y[((e - 1) >> 1) as usize]).collect();
    }
    FoldDomain::symmetric(log_size, layer_twiddles)
}

/// All `2^log_size` points of `D_m` in contiguous fiber order.
pub fn circle_points(log_size: usize) -> Vec<CirclePoint> {
    let g = CirclePoint::subgroup_gen(log_size + 1);
    let g_sq = g.square();
    let half_odd = 1usize << (log_size - 1);
    let mut odd_pts = Vec::with_capacity(half_odd);
    let mut cur = g;
    for _ in 0..half_odd {
        odd_pts.push(cur);
        cur = cur.mul_fast(g_sq);
    }
    let exps = twin_coset_exponents(log_size);
    let mut pts = Vec::with_capacity(1usize << log_size);
    for &e in &exps[log_size] {
        let p = odd_pts[((e - 1) >> 1) as usize];
        pts.push(p);
        pts.push(p.conjugate());
    }
    pts
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::{PairTwiddles, fold_coeffs_base};
    use crate::field::Scalar;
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
            let dom = circle_domain(log_m);
            let pts = circle_points(log_m);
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

            let ch_ext: Vec<Fp256Ext2> = (0..f0).map(|_| <Fp256Ext2 as Scalar>::sample_rng(&mut rng)).collect();
            let folded_c_ext = fold_coeffs_base(&coeffs, &ch_ext);
            let folded_eval_ext = dom.fft_folded_scalar(&folded_c_ext, f0);
            for (fib_idx, fiber) in evals.chunks_exact(1 << f0).enumerate() {
                let got = dom.fold_fiber(fib_idx, fiber, &ch_ext);
                assert_eq!(got, folded_eval_ext[fib_idx], "Fp256Ext2 fold mismatch at fiber {fib_idx}");
            }

            let all_idx: Vec<usize> = (0..folded_eval_base.len()).collect();
            let odd_idx: Vec<usize> = (0..folded_eval_base.len()).filter(|i| i % 3 == 1).collect();
            assert_eq!(dom.eval_folded_batch(&folded_c_base, f0, &all_idx), folded_eval_base[..]);
            assert_eq!(dom.eval_folded_batch(&folded_c_ext, f0, &all_idx), folded_eval_ext[..]);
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
        let dom = circle_domain(7);
        let pts = circle_points(7);
        for len in [0usize, 1, 3, 5, 16, 33, 64, 127, 128] {
            let coeffs: Vec<Fp256> = (0..len).map(|_| Fp256::sample_rng(&mut rng)).collect();
            let evals = dom.fft_base(&coeffs);
            for (i, &pt) in pts.iter().enumerate() {
                assert_eq!(evals[i], eval_direct(&coeffs, pt, 7), "len {len}, idx {i}");
            }
            let folded = dom.fft_folded_scalar(&coeffs[..len.min(32)], 2);
            let all_idx: Vec<usize> = (0..folded.len()).collect();
            assert_eq!(dom.eval_folded_batch(&coeffs[..len.min(32)], 2, &all_idx), folded[..]);
            for (idx, &want) in folded.iter().enumerate() {
                assert_eq!(dom.eval_folded_at(&coeffs[..len.min(32)], 2, idx), want, "len {len}, folded idx {idx}");
            }
        }
    }
}
