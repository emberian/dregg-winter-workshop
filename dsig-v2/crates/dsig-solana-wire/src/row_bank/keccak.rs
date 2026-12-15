//! Public Keccak GKR factors for the six-round, four-segment JSP2 reduction.
//! The frame layout is fixed by the Quarter transcript. The frame bytes are
//! verifier outputs, never coefficients supplied by the proof.
//!
//! Like dsig_keccak_gkr::wiring we factor z from the 25 active lanes.
//! Here we also pull the three chi sides and beta back through pi once per
//! lane, sharing the result between the linear and round-constant claims.
use crate::field::{Ext5 as F, SlabExt, eq_at_index_f, fill_eq_table_f, prefix_eq_dot_f};
use crate::row_tree::suffix::tower_element;
use dsig_field::keccak::{RC, RHO};

const CURSOR: usize = 13 * 40;
const WORK: usize = CURSOR + 8;
pub const SCRATCH: usize = WORK + 40 * (64 + 25);

fn draw(frames: &[u8], i: usize) -> F {
    tower_element(frames[64 * i..64 * i + 40].try_into().unwrap())
}

#[inline(never)]
fn row(frames: &[u8], layer: usize) -> [F; 11] {
    if layer == 0 {
        return core::array::from_fn(|i| {
            let o = 78 * 64 + i * 40;
            tower_element(frames[o..o + 40].try_into().unwrap())
        });
    }
    let first = if layer == 7 {
        210
    } else {
        98 + 20 * (layer - 1)
    };
    core::array::from_fn(|i| draw(frames, first + i))
}

fn selectors(frames: &[u8], layer: usize) -> [F; 2] {
    if layer == 0 {
        return core::array::from_fn(|i| {
            let o = 78 * 64 + (17 + i) * 40;
            tower_element(frames[o..o + 40].try_into().unwrap())
        });
    }
    let first = 96 + 20 * (layer - 1);
    [draw(frames, first), draw(frames, first + 1)]
}

#[inline(never)]
fn project(j: &[F; 11], beta: F, out: &mut [u8]) {
    let mut w = [F::ZERO; 32];
    fill_eq_table_f(&j[6..], &mut w);
    let b = beta.pre_mul();
    for i in 0..25 {
        let (x, y) = (i % 5, i / 5);
        let base = 5 * ((2 * x + 3 * y) % 5);
        let t = w[base + (y + 4) % 5] ^ F::pre_mul_apply(&b, w[base + (y + 3) % 5]);
        (w[base + y] ^ F::pre_mul_apply(&b, t)).write_le(out, 40 * i);
    }
}

/// For offset t, sum_z eq(u,z) eq(j,z+t). At the next bit, the
/// even offset has no carry. An odd offset has a carry iff z is odd.
/// Descending order keeps the old neighbor in a register, including wrap.
#[inline(never)]
fn rotations(u: &[F; 11], j: &[F; 11], out: &mut [u8]) {
    let first = u[5] ^ j[5];
    (F::ONE ^ first).write_le(out, 0);
    first.write_le(out, 40);
    for k in (0..5).rev() {
        let n = 1usize << (5 - k);
        let carry = (u[k] * (F::ONE ^ j[k])).pre_mul();
        let xy = (u[k] ^ j[k]).pre_mul();
        let mut neighbor = F::read_le(out, 0);
        for i in (0..n).rev() {
            let v = F::read_le(out, i * 40);
            let mix = F::pre_mul_apply(&xy, v);
            (v ^ mix).write_le(out, 80 * i);
            (mix ^ F::pre_mul_apply(&carry, v ^ neighbor)).write_le(out, 80 * i + 40);
            neighbor = v;
        }
    }
}

#[inline(never)]
fn linear(u: &[F; 11], r: &[u8], projected: &[u8]) -> F {
    let mut w = [F::ZERO; 32];
    fill_eq_table_f(&u[6..], &mut w);
    let mut c = [F::ZERO; 5];
    for i in 0..25 {
        c[i % 5] ^= w[i];
    }
    let mut sum = F::ZERO;
    for i in 0..25 {
        let t = RHO[i] as usize;
        let lane = (w[i] ^ c[(i + 4) % 5]) * F::read_le(r, 40 * t)
            ^ c[(i + 1) % 5] * F::read_le(r, 40 * ((t + 1) % 64));
        sum ^= lane * F::read_le(projected, i * 40);
    }
    sum
}

#[inline(never)]
fn eq_z(j: &[F; 11], z: &mut [u8]) {
    F::ONE.write_le(z, 0);
    for k in 0..6 {
        let half = 1 << k;
        let pre = j[k].pre_mul();
        for i in 0..half {
            let v = F::read_le(z, 40 * i);
            let hi = F::pre_mul_apply(&pre, v);
            (v ^ hi).write_le(z, 40 * i);
            hi.write_le(z, 40 * (i + half));
        }
    }
}

/// Quarter keeps all instance variables directly (kappa=1). A single
/// round constant touches lane 0 before theta. Afterwards only columns
/// 1,4 and lane 0 can contribute. Mix the four quarters at the end.
#[inline(never)]
fn iota(layer: usize, sel: [F; 2], z: &[u8], projected: &[u8], high: F) -> F {
    let mut sums = [F::ZERO; 4];
    for &i in &[0usize, 1, 4, 6, 9, 11, 14, 16, 19, 21, 24] {
        let (t, p) = if layer == 0 {
            (0, high)
        } else {
            (
                RHO[i] as usize + usize::from(i % 5 == 4),
                F::read_le(projected, 40 * i),
            )
        };
        let pre = p.pre_mul();
        for (seg, sum) in sums.iter_mut().enumerate() {
            let mut mask = RC[6 * seg + 5 - layer];
            let mut lane = F::ZERO;
            while mask != 0 {
                let bit = mask.trailing_zeros() as usize;
                lane ^= F::read_le(z, 40 * ((bit + t) % 64));
                mask &= mask - 1;
            }
            *sum ^= F::pre_mul_apply(&pre, lane);
        }
        if layer == 0 {
            break;
        }
    }
    let [a, b, c, d] = sums;
    let [x, y] = sel;
    let lo = a ^ x * (a ^ b);
    let hi = c ^ x * (c ^ d);
    lo ^ y * (lo ^ hi)
}

/// Zero-initialize scratch once per proof. The first six tower elements
/// hold iota shifts, followed by six layer weights and the bottom weight.
#[inline(never)]
pub fn step(frames: &[u8], scratch: &mut [u8]) -> Option<bool> {
    if frames.len() < 264 * 64 || scratch.len() < SCRATCH {
        return None;
    }
    let layer = scratch[CURSOR] as usize;
    if layer >= 7 {
        return None;
    }
    let (output, work) = scratch.split_at_mut(WORK);
    let (z, projected) = work.split_at_mut(64 * 40);
    let j = row(frames, layer);
    let u = row(frames, layer + 1);
    let w = if layer == 0 {
        prefix_eq_dot_f(&j, &u, 1600)
    } else {
        project(&j, draw(frames, 109 + 20 * (layer - 1)), projected);
        rotations(&u, &j, z);
        linear(&u, z, projected)
    };
    w.write_le(output, (6 + layer) * 40);
    if layer < 6 {
        eq_z(&j, z);
        let high = if layer == 0 {
            eq_at_index_f(&j[6..], 0)
        } else {
            F::ZERO
        };
        let shift = iota(layer, selectors(frames, layer), z, projected, high);
        shift.write_le(output, layer * 40);
    }
    output[CURSOR] += 1;
    Some(layer == 6)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Transpose pi, rho and theta bit-by-bit. Only this reference ever
    /// allocates 2^11-entry arrays. It exercises all thirteen factors,
    /// including the first and last rows and all four segment selectors.
    #[test]
    fn quarter_matches_dense_wiring() {
        let mut seed = 19u64;
        let frames: [u8; 264 * 64] = core::array::from_fn(|_| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 56) as u8
        });
        let mut scratch = [0; SCRATCH];
        let mut weights = [F::ZERO; 2048];
        let mut e = [F::ZERO; 2048];
        let point = |offset| tower_element(frames[offset..offset + 40].try_into().unwrap());
        let top: [F; 19] = core::array::from_fn(|k| point(78 * 64 + k * 40));
        fill_eq_table_f(&top[..11], &mut weights);
        let mut segment = [top[17], top[18]];
        for l in 0..7 {
            assert_eq!(step(&frames, &mut scratch), Some(l == 6));
            let first = if l == 6 { 210 } else { 98 + 20 * l };
            let u: [F; 11] = core::array::from_fn(|k| point(64 * (first + k)));
            fill_eq_table_f(&u, &mut e);
            let expected = weights[..1600]
                .iter()
                .zip(e.iter())
                .fold(F::ZERO, |acc, (&x, &y)| acc ^ x * y);
            assert_eq!(F::read_le(&scratch, (6 + l) * 40), expected);
            if l == 6 {
                break;
            }
            let mut mix = [F::ZERO; 4];
            fill_eq_table_f(&segment, &mut mix);
            let mut shift = F::ZERO;
            for (q, coeff) in mix.iter().enumerate() {
                for (bit, weight) in weights[..64].iter().enumerate() {
                    if (RC[q * 6 + 5 - l] >> bit) & 1 == 1 {
                        shift ^= *coeff * *weight;
                    }
                }
            }
            assert_eq!(F::read_le(&scratch, l * 40), shift);
            segment = [point(64 * (first - 2)), point(64 * (first - 1))];
            let beta = point(64 * (first + 11));
            weights.fill(F::ZERO);
            for (pos, &v) in e[..1600].iter().enumerate() {
                let x = pos / 64 % 5;
                let y = pos / 320;
                for (k, side) in [v, beta * v, beta * (beta * v)].into_iter().enumerate() {
                    let lane = dsig_field::keccak::PI_SRC[(x + k) % 5 + 5 * y];
                    let z = (pos + 64 - RHO[lane] as usize) % 64;
                    weights[64 * lane + z] ^= side;
                    for t in 0..5 {
                        weights[64 * ((lane + 4) % 5 + 5 * t) + z] ^= side;
                        weights[64 * ((lane + 1) % 5 + 5 * t) + (z + 63) % 64] ^= side;
                    }
                }
            }
        }
        assert_eq!(step(&frames, &mut scratch), None);
    }
}
