// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Named LPN parameter profiles: `n1` as a first-class parameter.
//!
//! `n1` trades the public hint `L^T W` (`4 n1 N` bytes per weight, linear in `n1`) against the noise weight `t`
//! needed for the dual bound (about `1 / n1`) and so the custodian cost `(n1 + t) / K`. Every profile sizes `t`
//! for the same dual bound ([`super::DUAL_BITS`]), so the profiles differ in cost and hint size, not in the dual
//! distinguisher's advantage. Prange iterations ([`super::LpnParams::prange_log2`]) grow as `n1` falls.

use super::LpnParams;

/// The `n1` choices of the delegation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LpnProfile {
    /// `n1 = 1024`, the dimension before profiles existed.
    Legacy1024,
    /// `n1 = 512`: lowest custodian cost at `K = 5120` among the profiles of this table, hint halved.
    Standard128,
    /// `n1 = 256`: trunk hint under 3.8 GiB for the 64-layer Bonsai-27B trunk, at `0.385` of a `K`-deep product
    /// per row of custodian work at `K = 5120` (`0.368` at `K = 17408`). `n1 = 384` was computed and not chosen:
    /// its trunk hint (`5.58 GiB`) misses the 3.8 GiB target and its Prange margin is `2.3` bits lower.
    Everyday80,
}

impl Default for LpnProfile {
    fn default() -> Self {
        LpnProfile::Everyday80
    }
}

impl LpnProfile {
    pub const ALL: [LpnProfile; 3] = [LpnProfile::Legacy1024, LpnProfile::Standard128, LpnProfile::Everyday80];

    pub const fn n1(self) -> usize {
        match self {
            LpnProfile::Legacy1024 => 1024,
            LpnProfile::Standard128 => 512,
            LpnProfile::Everyday80 => 256,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            LpnProfile::Legacy1024 => "Legacy1024",
            LpnProfile::Standard128 => "Standard128",
            LpnProfile::Everyday80 => "Everyday80",
        }
    }

    pub fn params(self, k: usize) -> LpnParams {
        LpnParams::for_profile(self, k)
    }

    pub fn report(self, k: usize) -> ProfileReport {
        ProfileReport::new(self.n1(), self.params(k))
    }
}

/// Derived figures of one `(profile, K)`.
#[derive(Clone, Copy, Debug)]
pub struct ProfileReport {
    pub n1: usize,
    pub k: usize,
    pub dual_floor: usize,
    pub t: usize,
    /// `(n1 + t) / K`.
    pub custodian_cost: f64,
    /// `-log2` of the dual distinguisher's advantage at the floor.
    pub dual_bits: f64,
    /// `log2` of the expected Prange iterations.
    pub prange_bits: f64,
    /// [`Self::prange_bits`] plus one `n1 K` elimination per iteration.
    pub prange_gauss_bits: f64,
}

impl ProfileReport {
    pub fn new(n1: usize, p: LpnParams) -> Self {
        assert_eq!(n1, p.n1);
        Self {
            n1,
            k: p.k,
            dual_floor: p.dual_floor(),
            t: p.t,
            custodian_cost: p.correction_ratio(),
            dual_bits: -p.dual_log2(),
            prange_bits: p.prange_log2(),
            prange_gauss_bits: p.prange_gauss_log2(),
        }
    }
}

/// `(K, N)` of every trunk matrix of the 64-layer `Ternary-Bonsai-2.5-27B` (400 matrices, no `lm_head`): 48
/// Gated-DeltaNet layers (`i % 4 != 3`) of `qkv 5120x10240, z 5120x6144, out 6144x5120, gate/up 5120x17408,
/// down 17408x5120`, and 16 GQA full-attention layers of `q 5120x12288, k/v 5120x1024, o 6144x5120, gate/up
/// 5120x17408, down 17408x5120`.
pub fn bonsai27b_64l_trunk_shapes() -> Vec<(usize, usize)> {
    let mut v = Vec::with_capacity(400);
    for layer in 0..64 {
        if layer % 4 != 3 {
            v.extend([(5120, 10240), (5120, 6144), (6144, 5120), (5120, 17408), (5120, 17408), (17408, 5120)]);
        } else {
            v.extend([(5120, 12288), (5120, 1024), (5120, 1024), (6144, 5120), (5120, 17408), (5120, 17408), (17408, 5120)]);
        }
    }
    v
}

/// Total public hint bytes `sum 4 n1 N` over `shapes = [(K, N)]`.
pub fn trunk_hint_bytes(n1: usize, shapes: &[(usize, usize)]) -> u64 {
    shapes.iter().map(|&(_, n)| 4 * n1 as u64 * n as u64).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    const GIB: f64 = (1u64 << 30) as f64;

    #[test]
    fn trunk_shape_list_matches_inventory() {
        let s = bonsai27b_64l_trunk_shapes();
        assert_eq!(s.len(), 400);
        assert_eq!(s.iter().map(|&(_, n)| n as u64).sum::<u64>(), 3_899_392);
        assert_eq!(s.iter().map(|&(k, _)| k as u64).sum::<u64>(), 2_899_968);
        assert_eq!(s.iter().filter(|&&(k, _)| k == 17408).count(), 64);
    }

    /// Trunk hint bytes are `4 n1 sum N`, pinned to the inventory (`7.44 GiB` at `n1 = 512`, `3.72 GiB` at 256).
    #[test]
    fn trunk_hint_bytes_pinned() {
        let s = bonsai27b_64l_trunk_shapes();
        let at = |n1| trunk_hint_bytes(n1, &s);
        assert_eq!(at(512), 4 * 512 * 3_899_392);
        assert_eq!(at(256) * 2, at(512));
        assert_eq!(at(1024), 2 * at(512));
        assert!((at(512) as f64 / GIB - 7.44).abs() < 0.005, "{}", at(512) as f64 / GIB);
        assert!((at(256) as f64 / GIB - 3.72).abs() < 0.005, "{}", at(256) as f64 / GIB);
        assert!((at(1024) as f64 / GIB - 14.88).abs() < 0.01);
        assert!(at(LpnProfile::Everyday80.n1()) as f64 / GIB < 3.8);
        assert_eq!(LpnProfile::default(), LpnProfile::Everyday80);
    }

    /// The scout table's `(K, n1, m*, t, cost, Prange bits)` rows, reproduced from the repo's own formulas.
    #[test]
    fn reproduces_scout_table() {
        // (K, n1, m*, t, (n1 + t) / K, Prange iterations log2, Prange + elimination log2)
        let rows = [
            (5120, 1024, 913, 437, 0.285, 147.9, 170.2),
            (5120, 512, 442, 903, 0.276, 151.9, 0.0),
            (5120, 384, 328, 1191, 0.308, 153.3, 174.3),
            (5120, 256, 215, 1716, 0.385, 155.6, 0.0),
            (17408, 1024, 864, 1681, 0.155, 154.9, 179.0),
            (17408, 512, 420, 3321, 0.220, 159.0, 0.0),
            (17408, 256, 205, 6156, 0.368, 162.7, 0.0),
        ];
        for (k, n1, m, t, cost, prange, gauss) in rows {
            let p = LpnParams::for_profile_n1(n1, k);
            let r = ProfileReport::new(n1, p);
            assert_eq!((r.dual_floor, r.t), (m, t), "K={k} n1={n1}");
            assert!((r.custodian_cost - cost).abs() < 0.0006, "K={k} n1={n1} cost {}", r.custodian_cost);
            assert!((r.prange_bits - prange).abs() < 0.06, "K={k} n1={n1} prange {}", r.prange_bits);
            assert!(r.dual_bits >= 130.0 && r.dual_bits < 130.15, "K={k} n1={n1} dual {}", r.dual_bits);
            if gauss > 0.0 {
                assert!((r.prange_gauss_bits - gauss).abs() < 0.2, "K={k} n1={n1} gauss {}", r.prange_gauss_bits);
            }
        }
    }

    /// Each profile's `t` is least for the bound, and the profiles order as the table says: smaller `n1` has a
    /// smaller hint, larger `t` and more Prange iterations.
    #[test]
    fn profiles_are_pareto_ordered() {
        for k in [5120usize, 17408] {
            let rs: Vec<ProfileReport> = LpnProfile::ALL.iter().map(|p| p.report(k)).collect();
            for r in &rs {
                let p = LpnParams { k, n1: r.n1, t: r.t };
                assert!(p.miss_log2(r.dual_floor) <= -super::super::DUAL_BITS);
                assert!(LpnParams { t: r.t - 1, ..p }.miss_log2(r.dual_floor) > -super::super::DUAL_BITS);
            }
            assert!(rs[0].t < rs[1].t && rs[1].t < rs[2].t);
            assert!(rs[0].prange_bits < rs[1].prange_bits && rs[1].prange_bits < rs[2].prange_bits);
        }
    }
}
