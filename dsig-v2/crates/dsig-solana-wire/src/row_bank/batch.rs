//! Final padded claim batch for JSP2. The 64-piece ReservedLayout has
//! a compact transfer: two spans of 16 blocks, a 30-block span and
//! two exceptional blocks. Fold the misaligned spans with a borrow bit,
//! without generating the pieces or their logical and physical weights.

use crate::field::{Ext5 as F, SlabExt};
use crate::row_tree::suffix::tower_element;

#[inline]
fn draw(frames: &[u8], i: usize) -> F {
    tower_element(frames[64 * i..64 * i + 40].try_into().unwrap())
}

#[inline]
fn add(out: &mut [u8], slot: usize, v: F) {
    (F::read_le(out, 40 * slot) ^ v).write_le(out, 40 * slot);
}

/// Transfer j to j-1 on three bits. Return the weights with final
/// borrow absent and present, respectively. In characteristic two the
/// equal-bit transition has weight 1+x+y.
#[inline(never)]
fn decrement(x: &[F], y: &[F]) -> (F, F) {
    let mut clear = F::ZERO;
    let mut borrow = F::ONE;
    for i in 0..3 {
        let p = x[i] * y[i];
        clear ^= clear * (x[i] ^ y[i]) ^ borrow * (x[i] ^ p);
        borrow *= y[i] ^ p;
    }
    (clear, borrow)
}

/// Evaluate T(z,r) from the layout with 48 data rows of 256 words,
/// pad size 64 and 578 bank slots. Indices here are bit-table indices,
/// starting with the six in-word bits.
#[inline(never)]
fn transfer(frames: &[u8], start: usize, r: &[F; 20]) -> F {
    let z: [F; 19] = core::array::from_fn(|i| draw(frames, start + i));
    let one = F::ONE;
    let mut common = one;
    for i in 0..11 {
        common *= one ^ z[i] ^ r[i];
    }
    let eq11 = one ^ z[11] ^ r[11];
    let eq12 = one ^ z[12] ^ r[12];
    let h11 = r[18] * r[19];
    let h01 = h11 ^ r[18];
    let h10 = h11 ^ r[19];
    let h00 = one ^ r[18] ^ r[19] ^ h11;

    // Logical 4096+128*j and 128*j, j=0..15, occupy the upper half
    // of rows 15+j and 31+j. With a borrow, j=0 selects the prior
    // group of sixteen rows.
    let (a, b) = decrement(&z[13..], &r[14..]);
    let p = z[16] * r[17];
    let pos = a * (one ^ z[16] ^ r[17]) ^ b * (z[16] ^ p);
    let zero = b * (r[17] ^ p);
    let group = pos * (h10 ^ z[18] * (h10 ^ h01)) ^ zero * (h01 ^ z[18] * (h01 ^ h00));
    let mut upper = (one ^ z[17]) * group;

    // Logical 2048..2176 occupies the upper half of row 47.
    let second = z[17] * (one ^ z[18]);
    upper ^= second * zero * h10;

    // Logical 2048+128*j+64*k for j=1..15 and k=0,1 occupies
    // row 16+2*(j-1)+k at column 64. At the final bit, 0 and 1
    // of (j-1) select high prefixes 01 and 10. Drop the j=0 borrow.
    let (a, b) = decrement(&z[13..], &r[15..]);
    let lower = (a ^ (a ^ b) * z[16]) * h01 ^ (a * z[16]) * h10;
    let mut middle = second * lower * (one ^ z[12] ^ r[14]) * eq11;

    // Last 32 live words, 6144..6176, occupy row 46 at column 64.
    let mut tail = z[17] * z[18] * (one ^ z[11]) * (one ^ r[11]) * (one ^ z[12]);
    for &x in &z[13..17] {
        tail *= one ^ x;
    }
    tail *= h10 * (one ^ r[14]) * r[15] * r[16] * r[17];
    middle ^= tail;
    common * (upper * r[13] * eq11 * eq12 ^ middle * r[12] * (one ^ r[13]))
}

/// Add the lambda-weighted relation to the tower coefficient buffer.
/// Public return excludes all padded sends, charged by the common dot
/// product once. The chosen point r and proof.value are not supplied as
/// hints: the former comes from the tape and the latter from the proof.
#[inline(never)]
pub fn hidden(frames: &[u8], proof: &[u8], out: &mut [u8], scale: F) -> Option<F> {
    let frames = frames.get(..264 * 64)?;
    let out = out.get_mut(..578 * 40)?;
    let gamma = draw(frames, 242);
    let r: [F; 20] = core::array::from_fn(|i| draw(frames, 243 + i));
    let mut coeff = scale;
    // Transpose the recurrence c <- m0 + r*c + (r+r²)*m2.
    for i in (0..20).rev() {
        let next = coeff * r[i];
        add(out, 538 + 2 * i, coeff);
        add(out, 539 + 2 * i, next ^ next * r[i]);
        coeff = next;
    }
    for j in [95, 138, 519] {
        add(out, j, coeff);
        coeff *= gamma;
    }
    let weight = transfer(frames, 31, &r)
        ^ gamma * (transfer(frames, 59, &r) ^ gamma * transfer(frames, 222, &r));
    Some(scale * weight * tower_element(proof.get(23344..23384)?.try_into().ok()?))
}

#[test]
fn matches_direct_piece_sum() {
    // Independent piece enumeration from the placement of 6,176 words
    // around the 2,890 bank words. Block sizes are in words.
    use crate::field::eq_at_index_f;
    let mut seed = 315u64;
    let mut rand = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed
    };
    let frames: [u8; 64 * 19] = core::array::from_fn(|_| rand() as u8);
    let z: [F; 19] = core::array::from_fn(|i| draw(&frames, i));
    let r: [F; 20] = core::array::from_fn(|_| F(core::array::from_fn(|_| rand())));
    let mut sum = F::ZERO;
    let mut piece = |logical: usize, physical: usize, free: usize| {
        let n = 6 + free;
        let mut term =
            eq_at_index_f(&z[n..], logical >> free) * eq_at_index_f(&r[n..], physical >> free);
        for i in 0..n {
            term *= F::ONE ^ z[i] ^ r[i];
        }
        sum ^= term;
    };
    for i in 0..16 {
        piece(4096 + 128 * i, 3968 + 256 * i, 7);
        piece(128 * i, 8064 + 256 * i, 7);
    }
    piece(2048, 12160, 7);
    for i in 0..30 {
        piece(2176 + 64 * i, 4160 + 256 * i, 6);
    }
    piece(6144, 11840, 5);
    assert_eq!(sum, transfer(&frames, 0, &r));
}
