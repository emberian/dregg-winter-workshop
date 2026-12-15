//! Construct the fixed-coin translation certified by the row rank test.
//! Used to replay a second witness through the earlier padded claim batch.
//! Nothing here changes the authenticated root or supplies a ZK simulator.

use super::row_rank::{Kernels, OUTPUTS, image, is_uniform_row};
use super::{COLS, PAD, ROWS, table_index};
use crate::clmul::gf64_mul_add_slice;
use crate::pcs::uniform::eliminate;
use crate::{BinExt as E, GF2_64 as K};

/// A right inverse for the linear messages, for one opening's public coins.
pub struct RowShiftSolver {
    kernels: Kernels,
    right: Vec<E>,
    w: Vec<E>,
    r: Vec<E>,
    pivots: Vec<usize>,
    basis: Vec<Vec<K>>,
}

impl RowShiftSolver {
    pub(super) fn new(right: &[E], w: &[E], r: &[E], indices: &[usize]) -> Option<Self> {
        let kernels = Kernels::new(indices, r)?;
        let changes = kernels.changes(right, w, r)?;
        // Track the combination of kernel pairs that realizes each pivot.
        let mut basis: Vec<_> = changes
            .data
            .chunks_exact(OUTPUTS)
            .enumerate()
            .map(|(i, row)| {
                let mut aug = vec![K::ZERO; OUTPUTS + changes.rows];
                aug[..OUTPUTS].copy_from_slice(row);
                aug[OUTPUTS + i] = K::ONE;
                aug
            })
            .collect();
        let pivots = eliminate(&mut basis, OUTPUTS);
        if pivots.len() != OUTPUTS - 5 {
            return None;
        }
        basis.truncate(pivots.len());
        Some(Self {
            kernels,
            right: right.to_vec(),
            w: w.to_vec(),
            r: r.to_vec(),
            pivots,
            basis,
        })
    }

    /// Return a change on reserved words only, in original table order.
    /// Added to the input, it zeros all samples, Y, packed lanes and rounds.
    /// The caller must preserve the separately claimed bank value.
    pub fn explain_shift(&self, delta_data: &[u64]) -> Option<Vec<u64>> {
        if delta_data.len() != ROWS * COLS {
            return None;
        }
        let mut table: Vec<K> = (0..ROWS * COLS)
            .map(|k| K(delta_data[table_index(k / COLS, k % COLS)]))
            .collect();
        self.clear_samples_and_y(&mut table);
        self.clear_messages(&mut table)?;
        let mut result = delta_data.to_vec();
        for (k, x) in table.into_iter().enumerate() {
            result[table_index(k / COLS, k % COLS)] ^= x.0;
        }
        Some(result)
    }

    fn clear_samples_and_y(&self, table: &mut [K]) {
        let ker = &self.kernels;
        for row in table.chunks_exact_mut(COLS) {
            if row.iter().all(|&x| x == K::ZERO) {
                continue;
            }
            for (&p, coeffs) in ker.samples.iter().zip(&ker.eval) {
                let delta = dot(row, coeffs);
                row[p] ^= delta;
            }
        }
        // Combine whole rows so all samples stay zero.
        for (&p, coeffs) in ker.pivots.iter().zip(&ker.fold) {
            let mut delta = [K::ZERO; COLS];
            for (row, &c) in table.chunks_exact(COLS).zip(coeffs) {
                gf64_mul_add_slice(&mut delta, row, c);
            }
            for (dst, x) in table[p * COLS..].iter_mut().zip(delta) {
                *dst ^= x;
            }
        }
    }

    fn clear_messages(&self, table: &mut [K]) -> Option<()> {
        let ker = &self.kernels;
        let mut residual = vec![K::ZERO; self.basis[0].len()];
        for j in 0..COLS {
            let column = std::array::from_fn(|i| table[i * COLS + j]);
            if column.iter().all(|&x| x == K::ZERO) {
                continue;
            }
            let values = image(&column, j, &self.right, &self.w, &self.r);
            for (dst, x) in residual.iter_mut().zip(values) {
                *dst ^= x;
            }
        }
        for (&p, row) in self.pivots.iter().zip(&self.basis) {
            let c = residual[p];
            gf64_mul_add_slice(&mut residual, row, c);
        }
        if residual[..OUTPUTS].iter().any(|&x| x != K::ZERO) {
            return None; // incompatible with the five final-claim constraints
        }
        // Expand the solution in exactly the pair order of Kernels::changes.
        let width = ker.width();
        let mut v = vec![K::ZERO; width];
        for (shift, weights) in ker
            .shifts
            .iter()
            .zip(residual[OUTPUTS..].chunks_exact(ker.free.len()))
        {
            v.fill(K::ZERO);
            for (&j, &c) in ker.free.iter().zip(weights) {
                v[j] = c;
            }
            for (&p, row) in ker.samples.iter().zip(&ker.eval) {
                v[p] = dot(&v, &row[..width]);
            }
            for (row, &c) in table.chunks_exact_mut(COLS).zip(shift) {
                gf64_mul_add_slice(&mut row[..width], &v, c);
            }
        }
        Some(())
    }

    /// Independent shifts that leave the opening's linear messages fixed.
    /// Each has a different free pad coordinate, with compensations on the
    /// sample pivots and wholly uniform rows. The earlier batch can see them.
    pub fn pad_kernel_shifts(&self, max_count: usize) -> Option<Vec<Vec<u64>>> {
        let mut out = Vec::new();
        let mut seed = vec![0; ROWS * COLS];
        for &j in self.kernels.free.iter().take_while(|&&j| j < PAD) {
            for i in (0..ROWS).filter(|&i| !is_uniform_row(i)) {
                if out.len() == max_count {
                    return Some(out);
                }
                let index = table_index(i, j);
                seed[index] = 1;
                let mut shift = self.explain_shift(&seed)?;
                shift[index] ^= 1;
                seed[index] = 0;
                out.push(shift);
            }
        }
        Some(out)
    }
}

fn dot(a: &[K], b: &[K]) -> K {
    a.iter().zip(b).fold(K::ZERO, |acc, (&x, &y)| acc ^ x * y)
}
