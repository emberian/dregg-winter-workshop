// SPDX-License-Identifier: AGPL-3.0-or-later
//! Interpreter for Dsig.Crypto.UniformCoinChecks.program. The emitted bytes
//! select the rank comparisons, the table-order exclusions and their order.
//! Only a single hidden batch uses this program. Ordinary (possibly multi-claim)
//! openings still have the separate general_position contract.

use super::*;

const PROGRAM: &[u8; 20] = include_bytes!("../artifacts/uniform_coin.bin");

impl UniformPlan {
    /// Mirrors UniformCoinProgram.run on a validated plan and its table point.
    /// The three rank inputs are lazy so a failed pencil needs no family.
    fn accepts<E: ChallengeField>(&self, point: &[E], mut rank: impl FnMut(u8) -> usize) -> bool {
        PROGRAM.as_chunks::<4>().0.iter().all(|&[op, a, b, c]| {
            let offset = usize::from(a);
            match op {
                0..=2 => {
                    let target = E::WORDS * offset + E::WORDS * usize::from(b) * self.f0();
                    rank(op) == target.saturating_sub(E::WORDS * usize::from(c))
                }
                3 => {
                    let end = offset + self.row_bits();
                    let range = match b {
                        0 => offset + self.pad_bits..end,
                        1 => end + self.uniform_rows.trailing_zeros() as usize..point.len(),
                        _ => return false,
                    };
                    let forbidden = if c == 0 { E::ZERO } else { E::ONE };
                    point.get(range).is_some_and(|xs| !xs.contains(&forbidden))
                }
                _ => false,
            }
        })
    }

    /// The point is in table order. The family reads code-order coordinates,
    /// word-claim indices and weights, and verifier coins. No claim value enters.
    pub(super) fn hidden_checks<E: ChallengeField>(
        &self,
        point: &[E],
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        coins: &OpeningCoins<E>,
    ) -> bool {
        let mut trace = PhaseTrace::start();
        let weights = self.uniform_row_weights(claims, words, coins);
        self.accepts(point, |op| match op {
            0 => Self::pencil_flat(&weights, 1).eliminate(weights.len()).len(),
            1 => {
                let shape = self.check_shape_at(E::WORDS, claims.len(), coins.queries.len());
                let family = shape.and_then(|s| self.family_from_weights(claims, words, coins, weights.clone(), s));
                // An empty family has no pivots.
                family.map_or(0, |f| f.projected_rank(&mut trace))
            }
            2 => self.pad_matrix_rank(point, &coins.queries),
            _ => unreachable!(),
        })
    }
}

impl<E: ChallengeField> Family<E> {
    /// Rank of gpMatrix transposed. A nonsingular square prefix certifies the
    /// entire rank. On a singular prefix keep the same projection and use all
    /// members, including the ones outside the prefix.
    fn projected_rank(&self, trace: &mut PhaseTrace) -> usize {
        let rows = self.members.len();
        let cols = self.unit_stride - E::WORDS;
        trace.lap(format_args!("general position: family of {rows} members"));
        if rows > cols && self.view_rank(cols, true, trace) == cols {
            return cols;
        }
        self.view_rank(rows, true, trace)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcs_plan::{common_rows::*, everyday_rows::*, hiding_rows::HIDING_ROWS, shaped_rows::*};
    use dsig_field::rng::SplitMix64;
    use super::super::tests::{eliminate_scalar_ref, rand_e as element};

    // Table coordinates are distinct from the rotated claim passed to family().
    // Draw only public inputs, even for tables too large to commit in a test.
    fn sample<E: ChallengeField>(plan: &UniformPlan, rng: &mut SplitMix64) -> (Vec<E>, WordClaim<E>, OpeningCoins<E>) {
        let point = (0..plan.params.bit_vars).map(|_| element(rng)).collect();
        let terms = (0..8).map(|i| (plan.code_index((1 << plan.pad_bits) + i), element(rng))).collect();
        let words = WordClaim { terms, value: E::ZERO };
        let mask = (1usize << (plan.row_bits() + plan.params.log_inv_rate)) - 1;
        let mut queries = std::collections::BTreeSet::new();
        while queries.len() < plan.params.queries {
            queries.insert(rng.next_u64() as usize & mask);
        }
        let coins = OpeningCoins {
            eta: element(rng),
            ring_alpha: element(rng),
            folds: (0..plan.params.total_folds()).map(|_| (element(rng), element(rng))).collect(),
            queries: queries.into_iter().collect(),
        };
        (point, words, coins)
    }

    fn compare<E: ChallengeField>(plan: &UniformPlan, z: &[E], words: &WordClaim<E>, coins: &OpeningCoins<E>) -> bool {
        let claims = [(plan.code_point(z), E::ZERO)];
        let top = 6 + plan.row_bits() + plan.uniform_rows.trailing_zeros() as usize;
        let before = plan.general_position(&claims, Some(words), coins)
            && !z[top..].contains(&E::ZERO)
            && plan.pad_row_rank(z, &coins.queries) == E::BITS;
        let after = plan.hidden_checks(z, &claims, Some(words), coins);
        assert_eq!(after, before, "{}-bit field, {:?}", E::BITS, plan.params);
        after
    }

    fn check_row<E: ChallengeField>(plan: &UniformPlan, rng: &mut SplitMix64) {
        // from_params already established the public one-claim shape at
        // five words. The family uses the actual challenge width.
        assert!(plan.check_shape_at(E::WORDS, 1, plan.params.queries).is_some());
        let (z, words, coins) = sample::<E>(plan, rng);
        let good = compare(plan, &z, &words, &coins);
        if (1 << plan.pad_bits) - plan.params.queries > E::WORDS {
            assert!(good, "{:?}", plan.params);
        }
        // A deficient pencil must short-circuit before building a family.
        let mut bad = coins;
        bad.folds.iter_mut().for_each(|(_, b)| *b = E::ZERO);
        assert!(!compare(plan, &z, &words, &bad));
    }

    #[test]
    fn agrees_with_previous_decision_on_all_shipped_hiding_rows() {
        let mut rng = SplitMix64::new(0x51_7a_91);
        let mut count = 0;
        for row in [
            HIDING_ROWS, EVERYDAY_HIDING_CHAIN_ROWS, EVERYDAY_HIDING_OFFCHAIN_ROWS,
            COMMON_HIDING_CHAIN_ROWS, COMMON_HIDING_OFFCHAIN_ROWS, SMALL_TABLE_ROWS, PAYMENT_ROWS, MICRO_ROWS,
        ].into_iter().flatten() {
            let plan = UniformPlan::from_params(BinPcsParams::from_row(row).unwrap(), MIN_UNIFORM_ROWS_128).unwrap();
            check_row::<BinExt>(&plan, &mut rng);
            if row.target.field_bits() == 192 {
                check_row::<BinExt192>(&plan, &mut rng);
            }
            count += 1;
        }
        println!("compared {count} shipped hiding rows including every supported field width");
    }

    // Independently build gpMatrix in Lean's orientation (members are
    // columns). Use neither the rank kernel nor its projection code.
    fn scalar_family_rank<E: ChallengeField>(plan: &UniformPlan, family: &Family<E>) -> usize {
        let cut = E::BITS + 4 * E::WORDS * (plan.f0() - 1);
        let mut rows = vec![vec![GF2_64::ZERO; family.members.len()]; cut + 3 * E::WORDS];
        for j in 0..family.members.len() {
            let view = family.view(j);
            for (i, row) in rows.iter_mut().enumerate() {
                row[j] = view[if i < cut { i } else { i + E::WORDS }];
            }
        }
        eliminate_scalar_ref(&mut rows, family.members.len()).len()
    }

    fn check_projection<E: ChallengeField>(plan: &UniformPlan) {
        let (z, words, coins) = sample::<E>(plan, &mut SplitMix64::new(0x70_5b));
        let claims = [(plan.code_point(&z), E::ZERO)];
        let mut family = plan.family(&claims, Some(&words), &coins).unwrap();
        let expected = scalar_family_rank(plan, &family);
        assert_eq!(expected, E::BITS + 4 * E::WORDS * plan.f0() - E::WORDS);
        assert_eq!(family.projected_rank(&mut PhaseTrace::start()), expected);
        // A duplicate makes the square prefix singular without losing any member.
        family.members.insert(0, family.members[0]);
        assert_eq!(family.projected_rank(&mut PhaseTrace::start()), expected);
        assert_eq!(family.view_rank(family.members.len(), false, &mut PhaseTrace::start()), expected);
        // Here the remaining members cannot recover the missing pivot.
        family.members.truncate(expected);
        let short = scalar_family_rank(plan, &family);
        assert!(short < expected);
        assert_eq!(family.projected_rank(&mut PhaseTrace::start()), short);
        assert_eq!(family.view_rank(family.members.len(), false, &mut PhaseTrace::start()), short);
    }

    #[test]
    fn projected_family_fallback_matches_scalar_elimination() {
        check_projection::<BinExt>(&UniformPlan::for_slab_128(19, BinTarget::Classical128).unwrap());
        let params = BinPcsParams::from_row(&COMMON_HIDING_CHAIN_ROWS[1]).unwrap();
        check_projection::<BinExt192>(&UniformPlan::from_params(params, MIN_UNIFORM_ROWS_128).unwrap());
    }

    #[test]
    fn square_pad_retries_and_refused_draws() {
        let mut rng = SplitMix64::new(0x5932);
        let plan = UniformPlan::for_slab_128(18, BinTarget::Classical128).unwrap();
        let mut seen = [false; 2];
        for _ in 0..32 {
            let (z, words, coins) = sample::<BinExt>(&plan, &mut rng);
            let ok = compare(&plan, &z, &words, &coins);
            assert_eq!(ok, plan.pad_matrix_rank(&z, &coins.queries) == 320);
            seen[ok as usize] = true;
            if seen == [true, true] {
                break;
            }
        }
        assert_eq!(seen, [true, true]);

        let plan = UniformPlan::for_slab_128(19, BinTarget::Classical128).unwrap();
        let (z, words, coins) = sample::<BinExt>(&plan, &mut rng);
        assert!(compare(&plan, &z, &words, &coins));
        let mut bad = z.clone();
        bad[6..6 + plan.row_bits()].fill(BinExt::ZERO);
        let bad_claims = [(plan.code_point(&bad), BinExt::ZERO)];
        assert!(plan.pencil_general_position(&bad_claims, Some(&words), &coins));
        assert!(!plan.general_position(&bad_claims, Some(&words), &coins));
        assert!(!compare(&plan, &bad, &words, &coins));
        for i in [0, 6 + plan.pad_bits, z.len() - 1] {
            let mut bad = z.clone();
            if i == 0 {
                bad[..6].fill(BinExt::ZERO);
            } else {
                bad[i] = if i == z.len() - 1 { BinExt::ZERO } else { BinExt::ONE };
            }
            assert!(!compare(&plan, &bad, &words, &coins));
        }
    }

    #[test]
    fn all_five_checks_and_exact_coordinate_ranges() {
        let plan = UniformPlan::for_slab_128(19, BinTarget::Classical128).unwrap();
        let point = vec![BinExt::Y; plan.params.bit_vars];
        for mask in 0usize..32 {
            let mut z = point.clone();
            let mut ranks = [10, 415, 320];
            for (i, rank) in ranks.iter_mut().enumerate() {
                *rank -= (mask >> i) & 1;
            }
            if mask & 8 != 0 {
                z[13] = BinExt::ONE;
            }
            if mask & 16 != 0 {
                z[18] = BinExt::ZERO;
            }
            let ok = plan.accepts(&z, |i| {
                // A failed pencil must avoid the family. A failed exclusion
                // must avoid the pad rank.
                assert!(i == 0 || mask & 1 == 0);
                assert!(i != 2 || mask & (2 | 8 | 16) == 0);
                ranks[i as usize]
            });
            assert_eq!(ok, mask == 0);
        }
        for i in 0..point.len() {
            for x in [BinExt::ONE, BinExt::ZERO] {
                let mut z = point.clone();
                z[i] = x;
                assert_eq!(plan.accepts(&z, |op| [10, 415, 320][op as usize]),
                    !(i == 13 && x == BinExt::ONE || i == 18 && x == BinExt::ZERO));
            }
        }
    }
}
