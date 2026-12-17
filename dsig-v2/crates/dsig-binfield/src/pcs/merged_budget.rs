//! Wire budget for the variable part of a merged opening.

use super::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinPcsError, BinPcsParams, OpeningEncoding};

/// Maximum number of sibling digests for exactly `distinct` opened leaves
/// of a binary tree. This can decrease near full occupancy. Draws with
/// replacement need a maximum over distinct counts.
pub fn merged_sibling_max(height: usize, distinct: usize) -> Option<usize> {
    if distinct == 0 {
        return None;
    }
    let spread = distinct.checked_next_power_of_two()?;
    let k = spread.ilog2() as usize;
    (spread - distinct).checked_add(distinct.checked_mul(height.checked_sub(k)?)?)
}

impl BinPcsParams {
    /// Maximum combined bytes of the fiber and sibling arrays in a merged
    /// opening. The enclosing codec supplies counts, fixed fields and any
    /// separately transported canopies. Reject canopy paths and invalid
    /// schedules rather than applying the merged accounting to them.
    pub fn merged_payload_bound(&self) -> Result<usize, BinPcsError> {
        if self.encoding != OpeningEncoding::Merged
            || self.queries == 0
            || self.word_vars.checked_add(6) != Some(self.bit_vars)
        {
            return Err(BinPcsError::Shape);
        }
        Self::check_schedule(
            self.bit_vars,
            self.log_inv_rate,
            &self.fold_schedule,
            self.final_vars,
        )?;
        let heights = self.stage_leaf_bits();
        let cap = self.queries.min(
            1usize
                .checked_shl(heights[0] as u32)
                .ok_or(BinPcsError::Size)?,
        );

        // A stage at height h opens the depth-h prefixes of the same
        // stage-zero indices. With a[d] occupied prefixes, sibling count
        // telescopes to 2 + sum(a[1..h]) - a[h] (exclusive upper limit).
        // For fixed q=a[h0], increasing any shallower a[d] cannot reduce
        // total bytes. Even at another stage boundary the -1 digest is
        // offset by +1 from the deeper tree, and a new extension fiber
        // supplies >=2 symbols at a cost of <=1 elision at the next stage.
        // Spreading q leaves therefore attains the maximum simultaneously
        // at every depth, with a[d]=min(q,2^d). The resulting size is
        // affine between powers of two. Check each breakpoint and cap.
        let mut best = 0;
        let mut q = cap;
        loop {
            let mut previous = 0;
            let mut bytes = 0usize;
            for (i, (&h, &fold)) in heights.iter().zip(&self.fold_schedule).enumerate() {
                let count = q.min(1usize << h);
                let siblings = merged_sibling_max(h, count).ok_or(BinPcsError::Size)?;
                let symbols = count
                    .checked_mul(1usize << fold)
                    .and_then(|n| n.checked_sub(previous))
                    .ok_or(BinPcsError::Size)?;
                let width = if i == 0 { 8 } else { BIN_EXT_BYTES };
                bytes = bytes
                    .checked_add(symbols.checked_mul(width).ok_or(BinPcsError::Size)?)
                    .and_then(|n| n.checked_add(siblings.checked_mul(BIN_DIGEST_BYTES)?))
                    .ok_or(BinPcsError::Size)?;
                previous = count;
            }
            best = best.max(bytes);
            if q == 1 {
                return Ok(best);
            }
            q = 1 << (q - 1).ilog2();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcs::{BinTarget, OpenedCounts};

    #[test]
    fn sibling_bound_is_sharp_for_each_distinct_count() {
        assert_eq!(merged_sibling_max(3, 0), None);
        assert_eq!(merged_sibling_max(3, 9), None);
        for h in 0..=4 {
            let leaves = 1usize << h;
            let mut best = vec![0; leaves + 1];
            for mut set in 1usize..(1 << leaves) {
                let q = set.count_ones() as usize;
                let mut siblings = 0;
                for level in 0..h {
                    let mut next = 0;
                    for i in 0..(leaves >> (level + 1)) {
                        let count = ((set >> (2 * i)) & 3).count_ones();
                        siblings += usize::from(count == 1);
                        next |= usize::from(count != 0) << i;
                    }
                    set = next;
                }
                best[q] = best[q].max(siblings);
            }
            for (q, &n) in best.iter().enumerate().skip(1) {
                assert_eq!(merged_sibling_max(h, q), Some(n));
            }
        }
    }

    #[test]
    fn payment_budget_matches_spread_queries() {
        let p = BinPcsParams::new_with_schedule(28, 3, vec![6, 4], 12, BinTarget::Classical128, 20)
            .unwrap();
        assert_eq!(p.queries, 116);
        let spread: Vec<_> = (0..116usize)
            .map(|i| i.reverse_bits() >> (usize::BITS - 19))
            .collect();
        let counts = OpenedCounts::of_queries(&p, &spread);
        assert_eq!(
            counts,
            [
                OpenedCounts {
                    fibers: 116,
                    siblings: 1404
                },
                OpenedCounts {
                    fibers: 116,
                    siblings: 940
                },
            ]
        );
        let bound = p.merged_payload_bound().unwrap();
        assert_eq!(bound, 241_504);
        // The wire's fiber and sibling arrays at folds `[6, 4]` (`Dsig.Cost.Opening.bytesWith`):
        // `2^6` base symbols of 8 bytes a stage-0 fiber, `2^4` extension symbols of 40 bytes a
        // stage-1 fiber less one a stage-0 fiber, 48 bytes a sibling.
        let payload = |sampled: &[usize]| {
            let c = OpenedCounts::of_queries(&p, sampled);
            c[0].fibers * 64 * 8 + (c[1].fibers * 16 - c[0].fibers) * BIN_EXT_BYTES + (c[0].siblings + c[1].siblings) * BIN_DIGEST_BYTES
        };
        assert_eq!(payload(&spread), bound);
        for sampled in [vec![0; 116], (0..116).collect(), [0, 1, 15, 16].repeat(29)] {
            assert!(payload(&sampled) <= bound);
        }
        assert_eq!(
            p.with_encoding(OpeningEncoding::CanopyPaths)
                .merged_payload_bound(),
            Err(BinPcsError::Shape)
        );
    }

    #[test]
    fn repeated_draws_can_cost_more_than_distinct_draws() {
        // A narrow first fiber is cheaper than the elided symbol and
        // digest it displaces. Compare against every feasible count pair.
        let mut p =
            BinPcsParams::new_with_schedule(14, 1, vec![1, 1], 6, BinTarget::Classical128, 0)
                .unwrap();
        p.queries = 256;
        let mut best = (0, 0);
        for q0 in 1usize..=256 {
            for q1 in q0.div_ceil(2)..=q0.min(128) {
                let bytes = 16 * q0
                    + 40 * (2 * q1 - q0)
                    + 48 * (merged_sibling_max(8, q0).unwrap()
                        + merged_sibling_max(7, q1).unwrap());
                best = best.max((bytes, q0));
            }
        }
        assert!(best.1 < p.queries);
        assert_eq!(p.merged_payload_bound(), Ok(best.0));
    }
}
