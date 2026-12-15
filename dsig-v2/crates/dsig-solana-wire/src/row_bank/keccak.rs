//! Public Keccak GKR factors for the six-round, four-segment JSP2 reduction.
//! The frame layout is fixed by the Quarter transcript. The frame bytes are
//! verifier outputs, never coefficients supplied by the proof.
//!
//! Like dsig_keccak_gkr::wiring we factor z from the 25 active lanes.
//! Here we also pull the three chi sides and beta back through pi once per
//! lane, sharing the result between the linear and round-constant claims.
use crate::field::{Ext5 as F, SlabExt, eq_at_index_f};
use crate::row_tree::suffix::tower_element;
use dsig_field::keccak::{RC, RHO};

const CURSOR: usize = 13 * 40;
const WORK: usize = CURSOR + 8;
pub const SCRATCH: usize = WORK + 40 * (64 + 25 + 32);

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
fn project(cached: &[u8], beta: F, out: &mut [u8]) {
    let w = |i| F::read_le(cached, 40 * i);
    let b = beta.pre_mul();
    for i in 0..25 {
        let (x, y) = (i % 5, i / 5);
        let base = 5 * ((2 * x + 3 * y) % 5);
        let t = w(base + (y + 4) % 5) ^ F::pre_mul_apply(&b, w(base + (y + 3) % 5));
        (w(base + y) ^ F::pre_mul_apply(&b, t)).write_le(out, 40 * i);
    }
}

// Only the 40 shifts induced by rho and its theta successor occur.
// For each odd child include both parent positions, for each even one
// include only its direct parent. The masks are known before the proof.
const SHIFTS: [u64; 5] = {
    let mut m = [0u64; 5];
    let mut i = 0;
    while i < 25 {
        m[0] |= 1 << RHO[i] | 1 << ((RHO[i] + 1) % 64);
        i += 1;
    }
    let mut k = 1;
    while k < 5 {
        let n = 64 >> k;
        let mut j = 0;
        while j < n {
            if (m[k - 1] >> (2 * j)) & 3 != 0 {
                m[k] |= 1 << j;
            }
            if (m[k - 1] >> (2 * j)) & 2 != 0 {
                m[k] |= 1 << ((j + 1) % n);
            }
            j += 1;
        }
        k += 1;
    }
    m
};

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
            let live = (SHIFTS[k] >> (2 * i)) & 3;
            if live != 0 {
                let mix = F::pre_mul_apply(&xy, v);
                (v ^ mix).write_le(out, 80 * i);
                if live & 2 != 0 {
                    (mix ^ F::pre_mul_apply(&carry, v ^ neighbor)).write_le(out, 80 * i + 40);
                }
            }
            neighbor = v;
        }
    }
}

#[inline(never)]
fn linear(cached: &[u8], r: &[u8], projected: &[u8]) -> F {
    let w = |i| F::read_le(cached, 40 * i);
    let mut c = [F::ZERO; 5];
    for i in 0..25 {
        c[i % 5] ^= w(i);
    }
    let mut sum = F::ZERO;
    for i in 0..25 {
        let t = RHO[i] as usize;
        let lane = (w(i) ^ c[(i + 4) % 5]) * F::read_le(r, 40 * t)
            ^ c[(i + 1) % 5] * F::read_le(r, 40 * ((t + 1) % 64));
        sum ^= lane * F::read_le(projected, i * 40);
    }
    sum
}

fn expansion(j: &[F], z: &mut [u8]) { crate::row_stage::expand_eq(z, 0, j); }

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

// Each ordinary layer has four continuations: chi projection,
// rotations, theta evaluation and iota. Layer zero has just a prefix
// dot and an iota. The bottom has no iota.
#[inline(never)]
fn top(f: &[u8], scratch: &mut [u8]) {
    let (output, work) = scratch.split_at_mut(WORK);
    let (z, rest) = work.split_at_mut(64 * 40);
    let (projected, cache) = rest.split_at_mut(25 * 40);
    let j = row(f, 0);
    let u = row(f, 1);
    let w = {
        expansion(&u[6..], cache);
        // 1600 = 1024 + 512 + 64. Factor the complete 6 low bits,
        // then split the 25 lanes into blocks of 16, 8 and 1.
        let eq = |i: usize| F::ONE ^ u[i] ^ j[i];
        let mut common = eq(0);
        for i in 1..6 {
            common *= eq(i);
        }
        let mut lo = eq(6);
        let mut zero = (F::ONE ^ j[6]) * (F::ONE ^ u[6]);
        for i in 7..9 {
            lo *= eq(i);
            zero *= (F::ONE ^ j[i]) * (F::ONE ^ u[i]);
        }
        let a = j[9] * u[9];
        let b = j[10] * u[10];
        common * ((eq(10) ^ b) * eq(9) * lo ^ b * ((eq(9) ^ a) * lo ^ a * zero))
    };
    w.write_le(output, 6 * 40);
    expansion(&j[..6], z);
    iota(0, selectors(f, 0), z, projected, eq_at_index_f(&j[6..], 0)).write_le(output, 0);
}

#[inline(never)]
fn layer(f: &[u8], s: &mut [u8], l: usize, start: u8, end: u8) {
    let (output, work) = s.split_at_mut(WORK);
    let (z, rest) = work.split_at_mut(64 * 40);
    let (projected, cache) = rest.split_at_mut(25 * 40);
    let j = row(f, l);
    if start == 0 {
        project(cache, draw(f, 109 + 20 * (l - 1)), projected);
    }
    if start < 3 && end > 1 {
        let u = row(f, l + 1);
        if start < 2 {
            rotations(&u, &j, z);
        }
        if end > 2 {
            expansion(&u[6..], cache);
            linear(cache, z, projected).write_le(output, (6 + l) * 40);
        }
    }
    if end > 3 {
        expansion(&j[..6], z);
        iota(l, selectors(f, l), z, projected, F::ZERO).write_le(output, l * 40);
    }
}

/// Zero-initialize scratch once per proof. The first six tower elements
/// hold iota shifts, followed by six layer weights and the bottom weight.
/// The high-lane equality table for u is the next layer's j table.
pub fn step(f: &[u8], s: &mut [u8]) -> Option<bool> {
    let f = f.get(..264 * 64)?;
    let s = s.get_mut(..SCRATCH)?;
    match s[CURSOR] {
        0 => {
            top(f, s);
            layer(f, s, 1, 0, 4);
        }
        1 => {
            layer(f, s, 2, 0, 4);
            layer(f, s, 3, 0, 1);
        }
        2 => {
            layer(f, s, 3, 1, 4);
            layer(f, s, 4, 0, 2);
        }
        3 => {
            layer(f, s, 4, 2, 4);
            layer(f, s, 5, 0, 3);
        }
        4 => {
            layer(f, s, 5, 3, 4);
            layer(f, s, 6, 0, 3);
        }
        _ => return None,
    }
    s[CURSOR] += 1;
    Some(s[CURSOR] == 5)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::fill_eq_table_f;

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
        for chunk in 0..5 {
            assert_eq!(step(&frames, &mut scratch), Some(chunk == 4));
        }
        for l in 0..7 {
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
