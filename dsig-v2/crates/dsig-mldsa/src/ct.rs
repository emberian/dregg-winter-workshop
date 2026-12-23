// SPDX-License-Identifier: AGPL-3.0-or-later
//! Branchless comparison and selection.

use core::hint::black_box;

/// Return all-ones `u64` mask (`u64::MAX`) if `choice`, else `0`.
#[inline]
pub const fn ct_mask_u64(choice: bool) -> u64 {
    (choice as u64).wrapping_neg()
}

/// Equality mask over `u64`: `u64::MAX` iff `a == b`, else `0`.
///
/// The difference and the resulting mask each pass through a `core::hint::black_box` value
/// barrier so the optimizer cannot rewrite the mask arithmetic into a data-dependent branch.
#[inline]
pub fn ct_eq_mask_u64(a: u64, b: u64) -> u64 {
    let diff = black_box(a ^ b);
    let nonzero_bit = (diff | diff.wrapping_neg()) >> 63;
    black_box(nonzero_bit.wrapping_sub(1))
}

/// Equality mask over byte slices: `u64::MAX` iff the slices have equal length and contents.
///
/// Slice lengths are public; only the contents are compared in constant time.
#[inline]
pub fn ct_eq_bytes_mask(a: &[u8], b: &[u8]) -> u64 {
    let len_mask = ct_eq_mask_u64(a.len() as u64, b.len() as u64);
    let mut acc = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc |= x ^ y;
    }
    ct_eq_mask_u64(black_box(acc) as u64, 0) & len_mask
}

/// Strict unsigned less-than mask over `u64`: `u64::MAX` iff `a < b`, else `0`.
#[inline]
pub const fn ct_lt_mask_u64(a: u64, b: u64) -> u64 {
    // Borrow-out of `a - b`, computed from the operands and the wrapped difference.
    let (a, b) = (black_box(a), black_box(b));
    let borrow = ((!a & b) | ((!a | b) & a.wrapping_sub(b))) >> 63;
    black_box(borrow.wrapping_neg())
}

/// Mask-driven selection: `if_true` when `mask == u64::MAX`, `if_false` when `mask == 0`.
#[inline]
pub const fn ct_select_mask_u64(mask: u64, if_true: u64, if_false: u64) -> u64 {
    let m = black_box(mask);
    black_box((if_true & m) | (if_false & !m))
}

/// Equality over `u64`, evaluated through [`ct_eq_mask_u64`].
#[inline]
pub fn ct_eq_u64(a: u64, b: u64) -> bool {
    ct_eq_mask_u64(a, b) & 1 == 1
}

/// Equality over byte slices, evaluated through [`ct_eq_bytes_mask`]. Returns `false` if lengths differ.
#[inline]
pub fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    ct_eq_bytes_mask(a, b) & 1 == 1
}

/// Branchless conditional selection: returns `if_true` when `choice` is `true`, else `if_false`.
#[inline]
pub const fn ct_select_u64(choice: bool, if_true: u64, if_false: u64) -> u64 {
    ct_select_mask_u64(ct_mask_u64(choice), if_true, if_false)
}

/// Branchless unsigned strict less-than `a < b` over `u64`.
#[inline]
pub const fn ct_lt_u64(a: u64, b: u64) -> bool {
    ct_lt_mask_u64(a, b) & 1 == 1
}
