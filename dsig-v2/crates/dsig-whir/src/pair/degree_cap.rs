//! A merge into a degree-`2D - 1` oracle allows both projections to have `D`
//! coefficients. Batch the smaller projection's forbidden coefficients as claims
//! of zero, immediately after the ordinary shift claims in powers of `gamma`.

use super::{Ext5, RoundSpec};
use crate::domain::zeta;

/// Linear functional on the evaluations of one stacked multilinear polynomial.
pub(super) struct DegreeCap {
    branch: usize,
    first: usize,
    gamma: Ext5,
    scale: Ext5,
    // If a later merge stacks this oracle on the left, retain the coordinates
    // already bound and select branch zero at that later merge.
    before_merge: Option<Vec<Ext5>>,
}

impl DegreeCap {
    pub(super) fn new(left: RoundSpec, right: RoundSpec, gamma: Ext5, ordinary: usize) -> Option<Self> {
        let (a, b) = (left.folded_dim(), right.folded_dim());
        (a != b).then(|| Self {
            branch: usize::from(a > b),
            first: a.min(b),
            gamma,
            scale: gamma.pow((ordinary + 1) as u64),
            before_merge: None,
        })
    }

    /// Transpose of the Boolean Möbius transform: a coefficient weight pair
    /// (u, v) acts on the two evaluations through (u - v, v).
    pub(super) fn add_weights(&self, w: &mut [Ext5]) {
        let mut weights = vec![Ext5::ZERO; w.len() / 2];
        let mut power = self.scale;
        for v in &mut weights[self.first..] {
            *v = power;
            power *= self.gamma;
        }
        let mut stride = 1;
        while stride < weights.len() {
            for pair in weights.chunks_exact_mut(2 * stride) {
                let (lo, hi) = pair.split_at_mut(stride);
                for (a, b) in lo.iter_mut().zip(hi) {
                    *a -= *b;
                }
            }
            stride *= 2;
        }
        for (pair, weight) in w.chunks_exact_mut(2).zip(weights) {
            pair[self.branch] += weight;
        }
    }

    pub(super) fn stack_on_left(&mut self, prefix: &[Ext5]) {
        self.before_merge = Some(prefix.to_vec());
    }

    /// Evaluate the multilinear weight for coefficients i >= first in O(vars).
    /// At one coordinate x, the coefficient-zero functional has weight 1-x,
    /// and the coefficient-one functional (the finite difference) has 2x-1.
    fn weight(&self, point: &[Ext5]) -> Ext5 {
        let select = if self.branch == 0 { Ext5::ONE - point[0] } else { point[0] };
        let mut all = Ext5::ONE;
        let mut suffix = Ext5::ONE;
        let mut step = self.gamma;
        let mut jump = self.gamma;
        for (j, &x) in point[1..].iter().enumerate() {
            let zero = Ext5::ONE - x;
            let one = x - zero;
            // For M=2^j, jump = gamma^(M - first mod M). In the upper
            // half of a suffix that starts in the lower half, all lows occur.
            if (self.first >> j) & 1 == 0 {
                suffix = zero * suffix + one * jump * all;
                jump *= step;
            } else {
                suffix = one * suffix;
            }
            all *= zero + one * step;
            step = step.square();
        }
        self.scale * select * suffix
    }

    pub(super) fn final_sum(&self, r: &[Ext5], final_cells: &[Ext5]) -> Ext5 {
        let (mut point, select) = match &self.before_merge {
            Some(prefix) => {
                let mut point = prefix.clone();
                point.extend_from_slice(&r[1..]);
                (point, Ext5::ONE - r[0])
            }
            None => (r.to_vec(), Ext5::ONE),
        };
        let head = point.len();
        point.resize(head + final_cells.len().ilog2() as usize, Ext5::ZERO);
        let mut sum = Ext5::ZERO;
        for (i, &value) in final_cells.iter().enumerate() {
            for (j, x) in point[head..].iter_mut().enumerate() {
                *x = Ext5::from_u64(((i >> j) & 1) as u64);
            }
            sum += self.weight(&point) * value;
        }
        select * sum
    }
}

pub(super) fn final_cap_sum(caps: &[DegreeCap], r: &[Ext5], poly: &[Ext5], vars: usize) -> Ext5 {
    if caps.is_empty() {
        return Ext5::ZERO;
    }
    let mut cells = poly.to_vec();
    cells.resize(1 << vars, Ext5::ZERO);
    zeta(&mut cells);
    caps.iter().map(|cap| cap.final_sum(r, &cells)).sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::poly::mle_eval;
    use dsig_field::rng::XofRng;

    #[test]
    fn ordinary_claims_and_padding_use_consecutive_disjoint_powers() {
        let template = crate::schedule::Schedule::shipped(12, false).unwrap().rounds[0];
        let round = |dim| RoundSpec { dim, fold_vars: 0, ..template };
        let gamma = Ext5::from_u64(2);
        for (left, right) in [(3, 8), (8, 3)] {
            for ordinary in [1, 4, 9] {
                let cap = DegreeCap::new(round(left), round(right), gamma, ordinary).unwrap();
                let mut w = [Ext5::ZERO; 16];
                cap.add_weights(&mut w);
                let mut weights = crate::sumcheck::powers_from_one(gamma, ordinary);
                for i in 3..8 {
                    // Evaluate the batching functional on one forbidden monomial.
                    weights.push((0..8).filter(|x| x & i == i).map(|x| w[2 * x + cap.branch]).sum());
                }
                for (i, &weight) in weights.iter().enumerate() {
                    assert_eq!(weight, gamma.pow((i + 1) as u64));
                    assert!(!weights[..i].contains(&weight));
                }
                let last_error = Ext5::from_u64(7);
                assert_ne!(weights[ordinary - 1] * last_error - weights[ordinary] * last_error, Ext5::ZERO);
            }
        }
    }

    #[test]
    fn both_projection_caps_match_the_monomial_tail() {
        let mut rng = XofRng::from_seed([97; 32]);
        for first in 1..16 {
            for branch in [0, 1] {
                let cap = DegreeCap { branch, first, gamma: rng.ext5(), scale: rng.ext5(), before_merge: None };
                let mut w = vec![Ext5::ZERO; 32];
                cap.add_weights(&mut w);
                let pt: Vec<_> = (0..5).map(|_| rng.ext5()).collect();
                assert_eq!(mle_eval(&w, &pt), cap.weight(&pt));
                // Test every monomial on each half, including the first
                // coefficient above the allowed degree and the last legal one.
                for half in [0, 1] {
                    for i in 0..16 {
                        let v: Ext5 = (0..16).filter(|x| x & i == i).map(|x| w[2 * x + half]).sum();
                        let want = if half == branch && i >= first {
                            cap.scale * cap.gamma.pow((i - first) as u64)
                        } else {
                            Ext5::ZERO
                        };
                        assert_eq!(v, want);
                    }
                }
            }
        }
    }
}
