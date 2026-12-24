//! Fold a column of packed trits, or of bits, by adding signed cyclic shifts of short
//! row challenges. The Fiat–Shamir draw and challenge rejection loop stay
//! in the caller. No CRT image of a leaf is needed.

use alloc::vec::Vec;
use dsig_field::par;

use crate::ring71::{
    CHAL71_L1, CHAL71_STD128_L1, DEG71, IDX71, Ring71Coeff, Ring71Ntt, centered_fp, crt_reduce,
    fp_from_small,
};

const MAX_ROWS: usize = 512; // OuterLab71Shape caps l_row at 9.
const _: () = assert!(CHAL71_L1 <= CHAL71_STD128_L1);
const _: () = assert!(MAX_ROWS * CHAL71_STD128_L1 as usize <= i16::MAX as usize);

pub(super) fn fold(
    c_rows: &[Ring71Ntt],
    pos: &[u64],
    neg: Option<&[u64]>,
    n_col: usize,
) -> Vec<Ring71Coeff> {
    assert!(c_rows.len() <= MAX_ROWS);
    assert_eq!(pos.len(), c_rows.len() * n_col);
    assert!(neg.is_none_or(|n| n.len() == pos.len()));

    // Undo one transform per challenge. Duplicate the 71 cyclic slots
    // (coefficient 70 is zero) so every rotation is a contiguous slice.
    let shifts: Vec<_> = c_rows
        .iter()
        .map(|c| {
            let short = crt_reduce(&c.0);
            assert!(short.norm_l1() <= CHAL71_STD128_L1 as u128);
            let mut slots = [0i16; 2 * IDX71];
            for (i, x) in short.0.iter().enumerate() {
                slots[i] = centered_fp(*x) as i16;
                slots[IDX71 + i] = slots[i];
            }
            slots
        })
        .collect();

    par::map_range(n_col, 16, |col| {
        // For each cyclic coefficient a row selects distinct entries of c
        // with signs in {-1,0,1}. Every partial sum is bounded by the sum
        // of the row l1 norms, at most 512 * 52 = 26624. The wrapping ops
        // permit vectorization under overflow checks without any wrap.
        let mut acc = [0i16; IDX71];
        for (row, slots) in shifts.iter().enumerate() {
            let idx = row * n_col + col;
            let mut p = pos[idx];
            let mut n = neg.map_or(0, |n| n[idx]);
            debug_assert_eq!(p & n, 0);
            while p != 0 {
                let start = IDX71 - p.trailing_zeros() as usize;
                p &= p - 1;
                let src = &slots[start..start + IDX71];
                for j in 0..IDX71 {
                    acc[j] = acc[j].wrapping_add(src[j]);
                }
            }
            while n != 0 {
                let start = IDX71 - n.trailing_zeros() as usize;
                n &= n - 1;
                let src = &slots[start..start + IDX71];
                for j in 0..IDX71 {
                    acc[j] = acc[j].wrapping_sub(src[j]);
                }
            }
        }
        // Reduction modulo Phi_71 can double the bound. Widen first.
        Ring71Coeff(core::array::from_fn(|i| {
            fp_from_small(i64::from(acc[i]) - i64::from(acc[DEG71]))
        }))
    })
}
