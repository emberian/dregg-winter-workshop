//! Sufficient hiding check at fixed coins. The input weights are the opening's
//! actual row-major weights on *values*. The bank reads neither pads nor
//! uniform rows. Its claimed value must agree between the tables compared.
//! This concerns the linear messages only, excluding hashes and Fiat–Shamir.

use super::{COLS, DOMAIN, PAD, ROUNDS, ROWS, row_tree, table_index};
use crate::pcs::uniform::{FlatMatrix, eliminate};
use crate::{BinExt as E, GF2_64 as K, clmul, ext, poly};

const LANES: usize = 320;
pub(super) const OUTPUTS: usize = LANES + 10 * ROUNDS;

/// Image of a change confined to column j. Pack the 64 lanes into 320
/// K-words by transposing their bits. This makes the map K-linear.
pub(super) fn image(shift: &[K; ROWS], j: usize, right: &[E], w: &[E], r: &[E]) -> [K; OUTPUTS] {
    let mut out = [K::ZERO; OUTPUTS];
    for (i, &delta) in shift.iter().enumerate() {
        if delta == K::ZERO {
            continue;
        }
        for (limb, word) in right[i * COLS + j].0.into_iter().enumerate() {
            let mut bits = word.0;
            while bits != 0 {
                out[64 * limb + bits.trailing_zeros() as usize] ^= delta;
                bits &= bits - 1;
            }
        }
    }
    let mut f = shift.map(E::from_gf64);
    let mut g: [E; ROWS] = std::array::from_fn(|i| w[i * COLS + j]);
    let mut n = ROWS;
    for (&x, pair) in r.iter().zip(out[LANES..].chunks_exact_mut(10)) {
        let [c0, c2] = ext::pair_products_c02(&f[..n], &g[..n]);
        pair[..5].copy_from_slice(&c0.0);
        pair[5..].copy_from_slice(&c2.0);
        n /= 2;
        for i in 0..n {
            f[i] = f[2 * i] ^ x * (f[2 * i] ^ f[2 * i + 1]);
            g[i] = g[2 * i] ^ x * (g[2 * i] ^ g[2 * i + 1]);
        }
    }
    debug_assert_eq!(f[0], E::ZERO);
    out
}

pub(super) fn is_uniform_row(i: usize) -> bool {
    table_index(i, 0) >= 48 * 256
}

// Shared by the prover-side rank test and the constructive shift solver.
pub(super) struct Kernels {
    pub(super) samples: Vec<usize>,
    pub(super) eval: Vec<Vec<K>>,
    pub(super) pivots: Vec<usize>,
    pub(super) fold: Vec<Vec<K>>,
    pub(super) shifts: Vec<[K; ROWS]>,
    pub(super) free: Vec<usize>,
}

impl Kernels {
    pub(super) fn new(indices: &[usize], r: &[E]) -> Option<Self> {
        if r.len() != ROUNDS || indices.len() > PAD || indices.iter().any(|&i| i >= DOMAIN) {
            return None;
        }
        // Restore the sampled values row by row using the leading pads.
        // Retain 128 free columns in addition to the sample pivots for the
        // joint test. A witness on this subspace suffices.
        let mut eval: Vec<_> = indices.iter().map(|&i| row_tree::weights(i)).collect();
        let samples = eliminate(&mut eval, PAD);
        if samples.len() != indices.len() {
            return None;
        }
        let free = (0..COLS)
            .filter(|j| !(PAD..super::PAD_END).contains(j) && !samples.contains(j))
            .take(128)
            .collect();

        // Once samples agree, the difference in Y vanishes on those samples.
        // A full-rank row map lifts each coefficient in that vanishing space
        // to a correction on the eight uniform rows. Keep the row operations
        // on all 32 weights to use on data differences in the solver.
        let uniform: Vec<_> = (0..ROWS).filter(|&i| is_uniform_row(i)).collect();
        let eq = poly::eq_table(r);
        let mut fold: Vec<Vec<_>> = (0..5)
            .map(|k| {
                let weights = eq.iter().map(|x| x.0[k]);
                uniform.iter().map(|&i| eq[i].0[k]).chain(weights).collect()
            })
            .collect();
        let mut pivots = eliminate(&mut fold, uniform.len());
        if pivots.len() != 5 {
            return None;
        }
        for p in &mut pivots {
            *p = uniform[*p];
        }
        for row in &mut fold {
            row.drain(..uniform.len());
        }
        let shifts = uniform
            .iter()
            .filter(|i| !pivots.contains(i))
            .map(|&free| {
                let mut shift = [K::ZERO; ROWS];
                shift[free] = K::ONE;
                for (&p, row) in pivots.iter().zip(&fold) {
                    shift[p] = row[free];
                }
                shift
            })
            .collect();
        Some(Self {
            samples,
            eval,
            pivots,
            fold,
            shifts,
            free,
        })
    }

    pub(super) fn width(&self) -> usize {
        1 + *self.free.last().expect("128 free directions")
    }

    // Tensor the two kernels to preserve both samples and Y. In each
    // reduced matrix a free variable sets its own coordinate to 1 and the
    // pivot coordinates to its column (minus equals plus in characteristic 2).
    pub(super) fn changes(&self, right: &[E], w: &[E], r: &[E]) -> Option<FlatMatrix> {
        if right.len() != ROWS * COLS || w.len() != right.len() {
            return None;
        }
        let width = self.width();
        let mut changes = FlatMatrix::zeros(self.shifts.len() * self.free.len(), OUTPUTS);
        let mut rows = changes.data.chunks_exact_mut(OUTPUTS);
        for shift in &self.shifts {
            let units: Vec<_> = (0..width).map(|j| image(shift, j, right, w, r)).collect();
            for &j in &self.free {
                let dst = rows.next().expect("one row per kernel pair");
                dst.copy_from_slice(&units[j]);
                for (&p, row) in self.samples.iter().zip(&self.eval) {
                    clmul::gf64_mul_add_slice(dst, &units[p], row[j]);
                }
            }
        }
        Some(changes)
    }
}

pub(super) fn check(right: &[E], w: &[E], r: &[E], indices: &[usize]) -> bool {
    // One E relation fixes the final scalar from Y. Its last c0 has unit
    // coefficient. Spanning all remaining coordinates restores the lanes
    // (hence also the bit claim) and every round message jointly.
    Kernels::new(indices, r)
        .and_then(|kernels| kernels.changes(right, w, r))
        .is_some_and(|mut changes| changes.forward_rank(OUTPUTS) == OUTPUTS - 5)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcs::{PhiLut, powers_alpha};
    use dsig_field::rng::SplitMix64;

    #[test]
    fn rank_on_values_and_failures_of_each_map() {
        let mut rng = SplitMix64::new(23);
        let mut draw = || E([(); 5].map(|_| K(rng.next_u64())));
        let r = [(); ROUNDS].map(|_| draw());
        let t = poly::eq_table(&[(); 14].map(|_| draw()));
        let phi = PhiLut::new(&powers_alpha(draw()));
        let right: Vec<_> = (0..ROWS * COLS)
            .map(|i| t[table_index(i / COLS, i % COLS)])
            .collect();
        let mut w: Vec<_> = right.iter().map(|&x| phi.apply(x)).collect();
        // Include a nonzero word term on a data word. It enters the later
        // rounds through the folds even for a shift confined to uniform rows.
        w[super::super::PAD_END] ^= draw();
        let samples: Vec<_> = (0..58).map(|i| i * 4507).collect();
        assert!(check(&right, &w, &r, &samples));
        assert!(!check(&right, &w, &r, &[17, 17]));
        let mut deficient = r;
        deficient[0] = E::ZERO; // just four uniform rows survive
        assert!(!check(&right, &w, &deficient, &samples));
        let boolean = vec![E::ONE; ROWS * COLS];
        assert!(!check(&boolean, &boolean, &r, &samples));
    }
}
