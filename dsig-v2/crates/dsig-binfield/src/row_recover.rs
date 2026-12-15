//! A known weighted sum in E determines five of the 32 K symbols in a sample.
//! Pick the first independent weights in row order, once for all sampled columns.

use crate::ext::{BinExt as E, dot_gf64};
use crate::gf64::GF2_64 as K;
use crate::pcs::uniform::eliminate;

pub(super) struct Codec {
    pivots: [usize; 5],
    sent: [usize; 27],
    decode: [E; 32],
}

impl Codec {
    pub(super) fn new(row_weights: &[E]) -> Option<Self> {
        if row_weights.len() != 32 {
            return None;
        }
        // Reduce [W | I] on W alone. For pivot matrix P, the result is
        // [P^-1 W | P^-1], so the target can vary from column to column.
        let mut rows: [Vec<K>; 5] = std::array::from_fn(|r| {
            let mut row = vec![K::ZERO; 32 + 5];
            for (x, w) in row.iter_mut().zip(row_weights) {
                *x = w.0[r];
            }
            row[32 + r] = K::ONE;
            row
        });
        let pivots: [usize; 5] = eliminate(&mut rows, 32).try_into().ok()?;
        let sent: [usize; 27] = (0..32)
            .filter(|i| !pivots.contains(i))
            .collect::<Vec<_>>()
            .try_into()
            .ok()?;
        // Pack the five output coordinates so one mixed-field dot product
        // computes P^-1 (W_sent * rest + target) in characteristic two.
        let decode = std::array::from_fn(|i| {
            let c = if i < sent.len() {
                sent[i]
            } else {
                32 + i - sent.len()
            };
            E(std::array::from_fn(|r| rows[r][c]))
        });
        Some(Self {
            pivots,
            sent,
            decode,
        })
    }

    pub(super) fn pack(&self, column: &[K; 32]) -> [K; 27] {
        self.sent.map(|i| column[i])
    }

    // Reuse the inverse-transformed weights across all columns. The last
    // five inputs are the limbs of the projection evaluated at this point.
    #[cfg(any(test, debug_assertions))]
    pub(super) fn prepare(&self, table: &mut [[E; 16]; 8]) {
        for (entries, weights) in table.iter_mut().zip(self.decode.chunks_exact(4)) {
            entries[0] = E::ZERO;
            for mask in 1usize..16 {
                entries[mask] =
                    entries[mask & (mask - 1)] ^ weights[mask.trailing_zeros() as usize];
            }
        }
    }

    #[cfg(any(test, debug_assertions))]
    pub(super) fn recover_table(&self, rest: &[K; 27], target: E, table: &[[E; 16]; 8]) -> [K; 32] {
        self.recover_with(rest, target, |input| {
            let mut acc = E::ZERO;
            for b in (0..64).rev() {
                acc = acc.mul_x();
                for (xs, entries) in input.chunks_exact(4).zip(table) {
                    let mut index = 0;
                    for (j, x) in xs.iter().enumerate() {
                        index |= (((x.0 >> b) & 1) as usize) << j;
                    }
                    acc ^= entries[index];
                }
            }
            acc
        })
    }

    pub(super) fn recover(&self, rest: &[K; 27], target: E) -> [K; 32] {
        self.recover_with(rest, target, |input| dot_gf64(&self.decode, input))
    }

    fn recover_with(
        &self,
        rest: &[K; 27],
        target: E,
        contract: impl FnOnce(&[K; 32]) -> E,
    ) -> [K; 32] {
        let mut input = [K::ZERO; 32];
        input[..27].copy_from_slice(rest);
        input[27..].copy_from_slice(&target.0);
        let omitted = contract(&input);
        let mut column = [K::ZERO; 32];
        for (i, &x) in self.sent.iter().zip(rest) {
            column[*i] = x;
        }
        for (i, x) in self.pivots.iter().zip(omitted.0) {
            column[*i] = x;
        }
        column
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::eq_table;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn rank_and_wire_order() {
        let mut weights = [E::ZERO; 32];
        let pivots = [1, 3, 10, 11, 31];
        for (r, &i) in pivots.iter().enumerate() {
            assert!(Codec::new(&weights).is_none());
            weights[i].0[4 - r] = K::X;
            weights[2] = weights[1];
        }
        assert!(Codec::new(&weights[..31]).is_none());
        assert!(Codec::new(&[weights.as_slice(), &[E::ONE]].concat()).is_none());
        let codec = Codec::new(&weights).unwrap();
        let column = std::array::from_fn(|i| K(i as u64 + 1));
        let rest = codec.pack(&column);
        let expected: Vec<_> = (0..32)
            .filter(|i| !pivots.contains(i))
            .map(|i| column[i])
            .collect();
        assert_eq!(rest.as_slice(), expected);
        assert_eq!(codec.recover(&rest, dot_gf64(&weights, &column)), column);
    }

    #[test]
    fn random_eq_weights_round_trip() {
        let mut rng = SplitMix64::new(0x5eed);
        for _ in 0..32 {
            let point = [(); 5].map(|_| E([(); 5].map(|_| K(rng.next_u64()))));
            let weights = eq_table(&point);
            let codec = Codec::new(&weights).unwrap();
            for _ in 0..8 {
                let column = [(); 32].map(|_| K(rng.next_u64()));
                let target = weights
                    .iter()
                    .zip(column)
                    .map(|(&w, x)| w.mul_gf64(x))
                    .sum();
                let rest = codec.pack(&column);
                assert_eq!(codec.recover(&rest, target), column);
                let changed = codec.recover(&rest, target ^ E::ONE);
                assert_eq!(codec.pack(&changed), rest);
                assert_eq!(dot_gf64(&weights, &changed), target ^ E::ONE);
            }
        }
    }
}
