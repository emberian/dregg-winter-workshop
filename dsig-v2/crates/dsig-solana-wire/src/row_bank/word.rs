//! JSP2 WordAnd and fixed-public wiring factors from the replayed transcript.
//! The caller authenticates the fixed JSP2 circuit, 44-word statement and
//! DRGF1 frames. The sparse schedule is compiled from the same Lean book by
//! word/compile.py. Nothing in it is derived from a proof or a sample run.

use crate::field::{Ext5 as F, SlabExt, eq_at_index_f, eq_eval_f, prefix_eq_dot_f};
use crate::row_tree::suffix::tower_element;

pub const SCRATCH: usize = 784 * 40;
const CURSOR: usize = 5 * 40;
const PLAN: &[u8] = include_bytes!("word/jsp2.bin");

fn draws<const N: usize>(frames: &[u8], start: usize, stride: usize) -> [F; N] {
    core::array::from_fn(|j| {
        let pos = 64 * start + stride * j;
        tower_element(frames[pos..pos + 40].try_into().unwrap())
    })
}

#[inline(never)]
fn table(s: &mut [u8], offset: usize, r: &[F]) {
    F::ONE.write_le(s, offset * 40);
    for (k, x) in r.iter().enumerate() {
        let width = 1 << k;
        let pre = x.pre_mul();
        for i in offset..offset + width {
            let lo = F::read_le(s, i * 40);
            let hi = F::pre_mul_apply(&pre, lo);
            hi.write_le(s, (i + width) * 40);
            (lo ^ hi).write_le(s, i * 40);
        }
    }
}

#[inline(never)]
fn outer(frames: &[u8], s: &mut [u8]) {
    let tau = draws::<18>(frames, 0, 40);
    let r = draws::<18>(frames, 12, 64);
    let e = eq_eval_f(&tau[..6], &r[..6]) * prefix_eq_dot_f(&tau[6..], &r[6..], 2195);
    e.write_le(s, 0);
    draws::<1>(frames, 30, 64)[0].write_le(s, 6 * 40);
    F::ONE.write_le(s, 7 * 40);
}

// The wiring book has a single FixedWordSlice at bit 0 with stride 64.
// Contract over the low 6 bits, then over the 44 occupied words. The
// final 7 address bits must select zero, including all tiled padding.
#[inline(never)]
fn wiring(statement: &[u8], frames: &[u8], s: &mut [u8]) {
    let r = draws::<12>(frames, 51, 40);
    let p = draws::<19>(frames, 59, 64);
    let w = eq_eval_f(&r[..6], &p[..6])
        * prefix_eq_dot_f(&r[6..], &p[6..12], 44)
        * eq_at_index_f(&p[12..], 0);
    w.write_le(s, 4 * 40);
    table(s, 8, &r[..6]);
    table(s, 72, &r[6..]);
    let mut target = F::ZERO;
    for (i, v) in statement[89..441].chunks_exact(8).enumerate() {
        let mut bits = u64::from_le_bytes(v.try_into().unwrap());
        // All 64 bit weights XOR to one. Bound work for dense statements.
        let mut sum = F::ZERO;
        if bits.count_ones() > 32 {
            bits = !bits;
            sum = F::ONE;
        }
        while bits != 0 {
            sum ^= F::read_le(s, (8 + bits.trailing_zeros() as usize) * 40);
            bits &= bits - 1;
        }
        target ^= sum * F::read_le(s, (72 + i) * 40);
    }
    target.write_le(s, 3 * 40);
}

#[inline(never)]
fn setup(frames: &[u8], s: &mut [u8]) {
    let r = draws::<18>(frames, 12, 64);
    let rho = draws::<19>(frames, 31, 64);
    table(s, 8, &r[..6]);
    table(s, 72, &rho[..6]);
    table(s, 136, &r[6..12]);
    // Three-bit factors of the bit position for the byte permuters.
    table(s, 424, &r[..3]);
    table(s, 432, &rho[..3]);
    table(s, 440, &r[3..6]);
    table(s, 448, &rho[3..6]);
    // Row and word index partitions, from most to least significant.
    table(s, 200, &r[12..]);
    table(s, 264, &rho[12..]);
    table(s, 392, &r[6..9]);
    table(s, 400, &rho[6..9]);
    table(s, 408, &r[9..12]);
    table(s, 416, &rho[9..12]);
}

#[inline(always)]
fn index(at: &mut usize) -> usize {
    let i = u16::from_le_bytes([PLAN[*at], PLAN[*at + 1]]);
    *at += 2;
    i as usize
}

#[inline(always)]
fn sum(at: &mut usize, s: &[u8]) -> F {
    let mut x = F::ZERO;
    loop {
        let i = index(at);
        x ^= F::read_le(s, (i & 32767) * 40);
        if i >= 32768 {
            return x;
        }
    }
}

/// Run one bounded crank. Scratch starts zeroed and is exclusively owned
/// by this reduction until completion. The first five tower elements hold
/// e_eval, const_sum, w_rho, wiring target and wiring weight respectively.
#[inline(never)]
pub fn step(statement: &[u8], frames: &[u8], s: &mut [u8]) -> Option<bool> {
    if statement.len() != 509 || frames.len() < 78 * 64 || s.len() < SCRATCH {
        return None;
    }
    let phase = u32::from_le_bytes(s[CURSOR..CURSOR + 4].try_into().ok()?);
    let next;
    match phase {
        0 => {
            outer(frames, s);
            wiring(statement, frames, s);
            next = 1;
        }
        1 => {
            setup(frames, s);
            next = 2;
        }
        _ => {
            let mut at = phase as usize - 2;
            if at > PLAN.len() {
                return None;
            }
            let start = at;
            // Static program, including variable-length XOR lists. Meter
            // both the number of products and the operand bytes consumed.
            for n in 0..335 {
                if at == PLAN.len() || 3300 * n + 24 * (at - start) >= 1_200_000 {
                    break;
                }
                let slot = index(&mut at);
                let dst = (slot & 32767) * 40;
                let x = sum(&mut at, s);
                let y = sum(&mut at, s);
                let product = x * y;
                let result = if slot >= 32768 {
                    product
                } else {
                    F::read_le(s, dst) ^ product
                };
                result.write_le(s, dst);
            }
            next = 2 + at as u32;
        }
    }
    s[CURSOR..CURSOR + 4].copy_from_slice(&next.to_le_bytes());
    Some(next as usize == 2 + PLAN.len())
}

#[inline]
fn add(out: &mut [u8], i: usize, x: F) {
    (F::read_le(out, i * 40) ^ x).write_le(out, i * 40)
}

/// Pull a degree-2 round back from its terminal claim to the (c0,c2)
/// sends. Return the remaining weight on the initial claim.
#[inline(never)]
fn quadratic(frames: &[u8], out: &mut [u8], start: usize, base: usize, mut a: F) -> F {
    for j in (0..19).rev() {
        let r = draws::<1>(frames, start + j, 64)[0];
        add(out, base + 2 * j, a);
        let next = a * r;
        add(out, base + 2 * j + 1, next ^ (next * r));
        a = next;
    }
    a
}

/// Pull the cubic WordAnd sumcheck back to its three sends per round.
/// The polynomial-basis domain is 0,1,X,X+1. Blend interpolation over
/// (0,1) and (X,X+1) with t=(r²+r)/(X²+X), keeping X in the wire basis
/// until conversion. The remaining initial claim is identically zero.
#[inline(never)]
fn cubic(frames: &[u8], out: &mut [u8], mut a: F) {
    use crate::field::GF2_64;
    use crate::row_tree::suffix::tower_word;
    let x = F::from_gf64(GF2_64(tower_word(2)));
    let den = GF2_64(tower_word(6)).inverse();
    for j in (0..18).rev() {
        let r = draws::<1>(frames, 12 + j, 64)[0];
        let at = a * (r.square() ^ r).mul_gf64(den);
        let last = at * (r ^ x);
        add(out, j * 3, a ^ at);
        add(out, j * 3 + 1, at ^ last);
        add(out, j * 3 + 2, last);
        a = (a ^ at) * r;
    }
}

/// Add the four weighted zero checks to the mask bank. The caller handles
/// the product opening and the dot product with the actual padded sends.
#[inline(never)]
pub fn hidden(frames: &[u8], scratch: &[u8], out: &mut [u8], scales: [F; 4]) -> Option<F> {
    if frames.len() < 78 * 64 || scratch.len() < 200 || out.len() < 139 * 40 {
        return None;
    }
    let [outer, inner, total, final_check] = scales;
    cubic(frames, out, outer);
    let gate = outer * F::read_le(scratch, 0);
    add(out, 96, gate);
    add(out, 56, gate);
    let g = draws::<1>(frames, 30, 64)[0];
    let a = quadratic(frames, out, 31, 57, inner);
    add(out, 54, a);
    add(out, 55, a * g);
    add(out, 56, (a * g) * g);
    add(out, 95, inner * F::read_le(scratch, 80));
    let b = quadratic(frames, out, 59, 100, final_check);
    add(out, 99, total ^ b);
    add(out, 138, final_check * F::read_le(scratch, 160));
    Some((a * F::read_le(scratch, 40)) ^ (total * F::read_le(scratch, 120)))
}

#[cfg(test)]
#[path = "word/tests.rs"]
mod tests;
