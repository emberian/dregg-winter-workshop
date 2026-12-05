//! Stacking equal-length columns into one committed polynomial.
//!
//! `c` columns of `2^row_vars` cells become one table of `2^(row_vars + col_vars)` cells,
//! `col_vars = ceil(log2 c)`, with the column index in the high variables: cell `(col, row)` is
//! at index `col * 2^row_vars + row`, and missing columns are zero. A claim on column `col` at
//! `point` is the claim on the stack at [`stacked_point`].

use dsig_field::{Ext5, Fp};

/// Variables of the column index for `columns` columns.
pub fn column_vars(columns: usize) -> usize {
    columns.next_power_of_two().trailing_zeros() as usize
}

/// The stacked table. Panics unless every column has the same power-of-two length.
pub fn stack_columns(columns: &[&[Fp]]) -> Vec<Fp> {
    assert!(!columns.is_empty());
    let rows = columns[0].len();
    assert!(rows.is_power_of_two() && columns.iter().all(|c| c.len() == rows), "columns of equal power-of-two length");
    let mut out = vec![Fp::ZERO; rows << column_vars(columns.len())];
    for (chunk, col) in out.chunks_exact_mut(rows).zip(columns) {
        chunk.copy_from_slice(col);
    }
    out
}

/// The point of the stack corresponding to `point` on column `col` of `columns`.
pub fn stacked_point(col: usize, columns: usize, point: &[Ext5]) -> Vec<Ext5> {
    assert!(col < columns);
    let mut out = point.to_vec();
    out.extend((0..column_vars(columns)).map(|i| Ext5::from_u64((col >> i) as u64 & 1)));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::poly::mle_eval_base;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn stacked_claims_are_column_claims() {
        let mut rng = SplitMix64::new(9);
        let cols: Vec<Vec<Fp>> = (0..3).map(|_| (0..16).map(|_| rng.fp()).collect()).collect();
        let refs: Vec<&[Fp]> = cols.iter().map(|c| c.as_slice()).collect();
        let stack = stack_columns(&refs);
        assert_eq!(stack.len(), 64);
        let z: Vec<Ext5> = (0..4).map(|_| rng.ext5()).collect();
        for (i, c) in cols.iter().enumerate() {
            assert_eq!(mle_eval_base(&stack, &stacked_point(i, 3, &z)), mle_eval_base(c, &z));
        }
        assert_eq!(mle_eval_base(&stack, &stacked_point(2, 4, &z)), mle_eval_base(&cols[2], &z));
    }
}
