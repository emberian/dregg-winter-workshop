//! JSP2 WordAnd and fixed-public wiring factors from the replayed transcript.
//! The caller authenticates the fixed JSP2 circuit, 44-word statement and
//! DRGF1 frames. The sparse schedule is compiled from the same Lean book by
//! the panzk Lean executable `jsp2-plan-emit` (`PanZk.Pool.Jsp2Plan`). Nothing in it is derived from a proof or a sample run.

use crate::field::{Ext5 as F, SlabExt, eq_at_index_f, eq_eval_f, prefix_eq_dot_f};
use crate::row_tree::suffix::tower_element;

/// One 40-byte field element per register the program names (`Jsp2Plan.serialize` numbers
/// them densely from 0).
pub const SCRATCH: usize = registers(PLAN) * 40;
const CURSOR: usize = 5 * 40;
const PLAN: &[u8] = include_bytes!("word/jsp2_sbf.bin");

const fn registers(plan: &[u8]) -> usize {
    let mut at = 0;
    let mut top = 0;
    while at + 1 < plan.len() {
        let r = (u16::from_le_bytes([plan[at], plan[at + 1]]) & 0x7fff) as usize;
        if r > top {
            top = r;
        }
        at += 2;
    }
    top + 1
}

fn draws<const N: usize>(frames: &[u8], start: usize, stride: usize) -> [F; N] {
    core::array::from_fn(|j| {
        let pos = 64 * start + stride * j;
        tower_element(frames[pos..pos + 40].try_into().unwrap())
    })
}

use crate::row_stage::expand_eq as table;

#[inline(never)]
fn seeded_table(s: &mut [u8], offset: usize, r: &[F], seed: F) {
    seed.write_le(s, offset * 40);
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
    for (i, v) in statement[crate::row_vault::PUBLIC].chunks_exact(8).enumerate() {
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
    table(s, 136, &r[6..12]);
    // Three-bit factors of the bit position for the byte permuters.
    table(s, 424, &r[..3]);
    table(s, 432, &rho[..3]);
    table(s, 440, &r[3..6]);
    table(s, 448, &rho[3..6]);
    // Row and word index partitions, from most to least significant.
    table(s, 200, &r[12..]);
    // No addressed word exceeds 3904. Fold the unused high bit into
    // the root of the 64 live entries before expanding the lower bits.
    seeded_table(s, 264, &rho[12..18], F::ONE ^ rho[18]);
    // Expand paired (row, word) selectors jointly. The low three
    // address bits are word bits in the physical register number.
    for (off, j) in [(72, 6), (328, 9)] {
        table(
            s,
            off,
            &[rho[j], rho[j + 1], rho[j + 2], r[j], r[j + 1], r[j + 2]],
        );
    }
}

// Compile register IDs to byte offsets and fix the crank boundaries
// once. Slots are multiples of 40, so their low bits carry flags. Bit 0
// assigns the destination or ends a source list. Bit 1 ends a crank.
const WORDS: usize = PLAN.len() / 2;
static CODE: [u16; WORDS] = {
    assert!(PLAN.len() % 2 == 0);
    let mut code = [0; WORDS];
    let mut at = 0;
    // The first page also expands the challenge tables.
    let mut budget = 840_000;
    let mut last = 0;
    while at < WORDS {
        let dst = at;
        let mut remaining = 2;
        while remaining > 0 {
            let x = u16::from_le_bytes([PLAN[2 * at], PLAN[2 * at + 1]]);
            let offset = (x & 0x7fff) as usize * 40;
            assert!(offset + 40 <= SCRATCH && offset <= u16::MAX as usize);
            code[at] = offset as u16 | (x >> 15);
            if at != dst && x >= 0x8000 {
                remaining -= 1;
            }
            at += 1;
        }
        // Estimate intrinsic product cost and operand loads separately.
        let price = 2600 + (at - dst) * 35;
        if budget + price > 1_480_000 {
            code[last] |= 2;
            budget = 0;
        }
        budget += price;
        last = dst;
    }
    code[last] |= 2;
    code
};

#[inline(always)]
fn sum(at: &mut usize, s: &[u8]) -> F {
    let mut i = CODE[*at];
    *at += 1;
    let mut x = F::read_le(s, (i & !1) as usize);
    while i & 1 == 0 {
        i = CODE[*at];
        *at += 1;
        x ^= F::read_le(s, (i & !1) as usize);
    }
    x
}

/// Run one bounded crank. Scratch starts zeroed and is exclusively owned
/// by this reduction until completion. The first five tower elements hold
/// e_eval, const_sum, w_rho, wiring target and wiring weight respectively.
#[inline(never)]
pub fn step(statement: &[u8], frames: &[u8], s: &mut [u8]) -> Option<bool> {
    if statement.len() != crate::row_stage::STATEMENT || frames.len() < 78 * 64 || s.len() < SCRATCH {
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
        _ => {
            if phase == 1 {
                setup(frames, s);
            }
            let mut at = phase as usize - 1;
            if at >= WORDS {
                return None;
            }
            loop {
                let slot = CODE[at];
                at += 1;
                let dst = (slot & !3) as usize;
                let product = sum(&mut at, s) * sum(&mut at, s);
                let value = if slot & 1 != 0 {
                    product
                } else {
                    F::read_le(s, dst) ^ product
                };
                value.write_le(s, dst);
                if slot & 2 != 0 {
                    break;
                }
            }
            next = 1 + at as u32;
        }
    }
    s[CURSOR..CURSOR + 4].copy_from_slice(&next.to_le_bytes());
    Some(next as usize == 1 + WORDS)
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
