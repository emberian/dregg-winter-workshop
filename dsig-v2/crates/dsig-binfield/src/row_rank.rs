//! Sufficient hiding check at fixed coins. The input weights are the opening's
//! actual row-major weights on *values*. The bank reads neither pads nor
//! uniform rows. Its claimed value must agree between the tables compared.
//! This concerns the linear messages only, excluding hashes and Fiat–Shamir.

use super::{COLS, DOMAIN, PAD, PAD_END, ROUNDS, ROWS, row_tree, table_index};
use crate::pcs::uniform::{FlatMatrix, eliminate};
use crate::{BinExt as E, GF2_64 as K, clmul, ext, poly};

const LANES: usize = 320;
const FREE: usize = 128;
const _: () = assert!(FREE >= PAD && PAD_END + FREE <= COLS);
pub(super) const OUTPUTS: usize = LANES + 10 * ROUNDS;

/// Image of a change confined to column j. Pack the 64 lanes into 320
/// K-words by transposing their bits. This makes the map K-linear.
pub(super) fn image(shift: &[K; ROWS], j: usize, right: &[E], w: &[E], r: &[E]) -> [K; OUTPUTS] {
    let (out, folded) = image_and_fold(shift, j, right, w, r);
    debug_assert_eq!(folded, E::ZERO);
    out
}

// In the hybrid experiment the separate basis rows absorb this final fold.
fn image_and_fold(shift: &[K; ROWS], j: usize, right: &[E], w: &[E], r: &[E]) -> ([K; OUTPUTS], E) {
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
    (out, f[0])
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
        Self::build(indices, r, true)
    }

    fn build(indices: &[usize], r: &[E], full_rows: bool) -> Option<Self> {
        if r.len() != ROUNDS || indices.len() > PAD || indices.iter().any(|&i| i >= DOMAIN) {
            return None;
        }
        // Restore the sampled values row by row using the leading pads.
        // Retain 128 free columns in addition to the sample pivots for the
        // joint test. A witness on this subspace suffices.
        // Only the shift solver needs the entire reduced evaluation matrix.
        // Pivots depend on the first PAD entries alone. The joint rank uses
        // q pivots and FREE other entries, skipping the fixed zero interval.
        let width = if full_rows {
            COLS
        } else {
            indices.len() + FREE + (PAD_END - PAD)
        };
        let mut eval: Vec<_> = indices
            .iter()
            .map(|&i| {
                let mut row = row_tree::weights(i);
                row.truncate(width);
                row
            })
            .collect();
        let samples = eliminate(&mut eval, PAD);
        if samples.len() != indices.len() {
            return None;
        }
        let free = (0..width)
            .filter(|j| !(PAD..PAD_END).contains(j) && !samples.contains(j))
            .take(FREE)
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
        let mut changes = FlatMatrix::zeros(self.shifts.len() * self.free.len(), OUTPUTS);
        let mut rows = changes.data.chunks_exact_mut(OUTPUTS);
        for shift in &self.shifts {
            // Only the pivot images recur. Compute free images directly
            // into their output rows, never evaluating fixed zero columns.
            let units: Vec<_> = self
                .samples
                .iter()
                .map(|&j| image(shift, j, right, w, r))
                .collect();
            for &j in &self.free {
                let dst = rows.next().expect("one row per kernel pair");
                dst.copy_from_slice(&image(shift, j, right, w, r));
                for (unit, row) in units.iter().zip(&self.eval) {
                    clmul::gf64_mul_add_slice(dst, unit, row[j]);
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
    Kernels::build(indices, r, false)
        .and_then(|kernels| kernels.changes(right, w, r))
        .is_some_and(|mut changes| changes.forward_rank(OUTPUTS) == OUTPUTS - 5)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcs::{PhiLut, powers_alpha};
    use dsig_field::rng::SplitMix64;

    fn fixture(seed: u64) -> ([E; ROUNDS], Vec<E>, Vec<E>) {
        let mut rng = SplitMix64::new(seed);
        let mut draw = || E([(); 5].map(|_| K(rng.next_u64())));
        let r = [(); ROUNDS].map(|_| draw());
        let t = poly::eq_table(&[(); 14].map(|_| draw()));
        let phi = PhiLut::new(&powers_alpha(draw()));
        let right: Vec<_> = (0..ROWS * COLS)
            .map(|i| t[table_index(i / COLS, i % COLS)])
            .collect();
        let mut w: Vec<_> = right.iter().map(|&x| phi.apply(x)).collect();
        // Synthetic slot weights, with the 578-slot Quarter bank's
        // actual front allocation and five correlated limbs per slot.
        let mut positions = (0..48 * 256).filter(|i| i % 256 >= 64);
        for _ in 0..578 {
            let mut weight = draw();
            for _ in 0..5 {
                w[super::super::physical(positions.next().unwrap())] ^= weight;
                weight = weight.mul_y();
            }
        }
        (r, right, w)
    }

    #[test]
    fn hybrid_rank_after_basis_compensation() {
        for seed in [23, 24, 25] {
            for u in (0..ROWS).filter(|&i| is_uniform_row(i)) {
                // Only U and the original data rows enter the five quadratic rounds.
                let (r, mut right, mut w) = fixture(seed);
                for i in (0..ROWS).filter(|&i| is_uniform_row(i) && i != u) {
                    right[i * COLS..(i + 1) * COLS].fill(E::ZERO);
                    w[i * COLS..(i + 1) * COLS].fill(E::ZERO);
                }
                let samples: Vec<_> = (0..56).map(|i| i * 4507).collect();
                let mut eval: Vec<_> = samples.iter().map(|&i| row_tree::weights(i)).collect();
                let pivots = eliminate(&mut eval, PAD);
                assert_eq!(pivots.len(), samples.len());
                // Restore samples within each active row. The induced change of D
                // vanishes there, so the unique B correction also vanishes there.
                let mut directions = Vec::new();
                for i in std::iter::once(u).chain((0..ROWS).filter(|&i| !is_uniform_row(i))) {
                    let mut shift = [K::ZERO; ROWS];
                    shift[i] = K::ONE;
                    let unit = |j| image_and_fold(&shift, j, &right, &w, &r).0;
                    let units: Vec<_> = pivots.iter().copied().map(unit).collect();
                    let end = if i == u { COLS } else { PAD };
                    for j in (0..end).filter(|j| !(PAD..PAD_END).contains(j) && !pivots.contains(j))
                    {
                        let mut dst = unit(j);
                        for (src, row) in units.iter().zip(&eval) {
                            clmul::gf64_mul_add_slice(&mut dst, src, row[j]);
                        }
                        directions.push(dst);
                    }
                }
                let n = super::super::SENT - samples.len();
                let d = PAD - samples.len();
                assert_eq!(directions.len(), n + 24 * d);
                // Visit one free pad on every data row before taking the next.
                let rank = |include_u: bool, count: usize| {
                    let head = if include_u { n } else { 0 };
                    let mut m = FlatMatrix::zeros(head + count, OUTPUTS);
                    let chosen = directions[..head]
                        .iter()
                        .chain((0..count).map(|k| &directions[n + (k % 24) * d + k / 24]));
                    for (dst, src) in m.data.chunks_exact_mut(OUTPUTS).zip(chosen) {
                        dst.copy_from_slice(src);
                    }
                    m.forward_rank(OUTPUTS)
                };
                let ranks = [0, 24, 25, 29, 30, 48].map(|count| rank(true, count));
                // Fixing Y no longer fixes the fifth-round claim. T follows
                // from that claim and Y, so all 370 coordinates are relevant.
                assert_eq!(ranks, [340, 364, 365, 369, 370, 370], "seed={seed} u={u}");
                for include_u in [false, true] {
                    assert_eq!(
                        rank(include_u, 24 * d),
                        OUTPUTS,
                        "seed={seed} u={u} include_u={include_u}"
                    );
                }
            }
        }
    }

    /// Compare subspaces of exactly the same opening. Keep five pivot rows
    /// and vary how many other uniform rows can move after fixing Y. Explore
    /// all unsampled coefficients before concluding that rank is missing.
    #[test]
    fn rank_budget_after_fixing_samples_and_projection() {
        for seed in [23, 24, 25] {
            let (r, right, w) = fixture(seed);
            let samples: Vec<_> = (0..56).map(|i| i * 4507).collect();
            let mut kernels = Kernels::new(&samples, &r).unwrap();
            let all_free: Vec<_> = (0..COLS)
                .filter(|j| !(PAD..PAD_END).contains(j) && !kernels.samples.contains(j))
                .collect();
            kernels.free = all_free;
            let n = kernels.free.len();
            let rows = kernels.changes(&right, &w, &r).unwrap();
            let subrank = |first: usize, second: usize, extra: usize| {
                let mut m = FlatMatrix::zeros(n + extra, OUTPUTS);
                for (start, count, offset) in [(first * n, n, 0), (second * n, extra, n)] {
                    m.data[offset * OUTPUTS..(offset + count) * OUTPUTS]
                        .copy_from_slice(&rows.data[start * OUTPUTS..(start + count) * OUTPUTS]);
                }
                m.forward_rank(OUTPUTS)
            };
            // Also allow shifts acting only on the existing leading pads of
            // the data rows and on the five pivot rows. For this calculation
            // we have not yet imposed the earlier claim-batch messages.
            kernels.free.retain(|&j| j < PAD);
            kernels.shifts = (0..ROWS)
                .filter(|&i| !is_uniform_row(i))
                .map(|i| {
                    let mut v = [K::ZERO; ROWS];
                    v[i] = K::ONE;
                    for (&p, coeffs) in kernels.pivots.iter().zip(&kernels.fold) {
                        v[p] = coeffs[i];
                    }
                    v
                })
                .collect();
            let mut pads = kernels.changes(&right, &w, &r).unwrap();
            // Spend only one residual pad coordinate per data row first.
            // Preserve the others for potential earlier claim adjustments.
            for count in [5, 15, 24] {
                let mut joint = FlatMatrix::zeros(n + count, OUTPUTS);
                joint.data[..n * OUTPUTS].copy_from_slice(&rows.data[..n * OUTPUTS]);
                for i in 0..count {
                    let src = i * kernels.free.len() * OUTPUTS;
                    let dst = (n + i) * OUTPUTS;
                    joint.data[dst..dst + OUTPUTS].copy_from_slice(&pads.data[src..src + OUTPUTS]);
                }
                let rank = joint.forward_rank(OUTPUTS);
                assert_eq!(
                    rank,
                    (350 + count).min(OUTPUTS - 5),
                    "seed={seed} pads={count}"
                );
            }
            assert_eq!(pads.forward_rank(OUTPUTS), OUTPUTS - 5);
            for a in 0..3 {
                let b = (a + 1) % 3;
                let ranks = [0, 5, 15, n].map(|extra| subrank(a, b, extra));
                assert_eq!(ranks, [350, 355, 365, 365], "seed={seed} shift={a}");
            }
        }
    }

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
        w[PAD_END] ^= draw();
        let samples: Vec<_> = (0..58).map(|i| i * 4507).collect();
        for q in [56, 58] {
            let short = Kernels::build(&samples[..q], &r, false).unwrap();
            let full = Kernels::new(&samples[..q], &r).unwrap();
            assert_eq!(short.samples, full.samples);
            assert_eq!(short.free, full.free);
            for (a, b) in short.eval.iter().zip(&full.eval) {
                assert_eq!(a, &b[..full.width()]);
            }
            assert!(check(&right, &w, &r, &samples[..q]));
        }
        assert!(!check(&right, &w, &r, &[17, 17]));
        let mut deficient = r;
        deficient[0] = E::ZERO; // just four uniform rows survive
        assert!(!check(&right, &w, &deficient, &samples));
        let boolean = vec![E::ONE; ROWS * COLS];
        assert!(!check(&boolean, &boolean, &r, &samples));
    }
}
