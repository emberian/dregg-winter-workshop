//! Direct terminal scalar for the Quarter 32 × 456 row opening.
//! The verifier obtains every argument from the checked prefix, bind and
//! suffix transcripts. Never accept the returned scalar without comparing
//! it to the sumcheck final claim.
//!
//! Arithmetic is in the Solana tower except where we explicitly inspect
//! binary coefficients in the wire polynomial basis.

use crate::field::{Ext5 as E, SlabExt};
use crate::row_tree::suffix::{tower_word, wire_word};

// Scratch in 40-byte units. The first 256 cells hold a partial column equality
// table and are reused after transposition. The cursor is program-owned.
const SUM: usize = 368;
const MAP: usize = SUM + 320;
pub(crate) const MAP_OFFSET: usize = MAP * 40;
pub(crate) const MAP_BYTES: usize = 258 * 40;
const IMAGES: usize = MAP + 258;
const CURSOR: usize = (IMAGES + 160) * 40;
pub const SCRATCH: usize = CURSOR + 8;
const _: () = assert!(IMAGES * 40 == MAP_OFFSET + MAP_BYTES);
const ROW: usize = 0;
const STRIDES: usize = 320;
const CORRECTIONS: usize = ROW + 32;
const SEEDS: usize = 192;
const ACC: usize = SEEDS + 5;
const CARRIES: usize = ACC + 1;
const BANK: usize = CARRIES + 64;
const TEMP: usize = 333;
// The 32 permuted rows stay in TEMP for all five carry passes.
const _: () = {
    assert!(CORRECTIONS + 160 <= SEEDS);
    assert!(SEEDS + 5 <= STRIDES);
    assert!(BANK + 8 <= SUM);
    assert!(STRIDES + 5 <= TEMP);
    assert!(TEMP + 32 <= SUM);
};

#[inline(always)]
fn get(b: &[u8], i: usize) -> E {
    E::read_le(b, 40 * i)
}
#[inline(always)]
fn set(b: &mut [u8], i: usize, x: E) {
    x.write_le(b, 40 * i)
}
#[inline(always)]
fn add(b: &mut [u8], i: usize, x: E) {
    set(b, i, get(b, i) ^ x)
}

// Both representations use Y^5 = Y^2 + 1.
#[inline(always)]
fn mul_y(x: E) -> E {
    let [a, b, c, d, e] = x.0;
    E([e, a, b ^ e, c, d])
}

#[inline(always)]
fn permute_row(i: usize) -> usize {
    i ^ ((i & 3) << 3)
}

use crate::row_stage::expand_eq as expand;

// Every 4-bit index selects an XOR of these four terms. The zero
// entry is never overwritten and remains zero across calls.
#[inline(always)]
fn subsets(tab: &mut [E; 16], source: &[u8], offset: usize) {
    for k in 0..4 {
        let v = get(source, offset + k);
        let half = 1 << k;
        for i in 0..half {
            tab[i + half] = tab[i] ^ v;
        }
    }
}

// Fuse two independent four-bit gathers into one destination write.
#[inline(never)]
fn gather(b: &mut [u8], base: usize, tab: &[[E; 16]; 2], sel: [u64; 8]) {
    const M: u64 = 0x1111_1111_1111_1111;
    for k in 0..4 {
        let mix = |i: usize| {
            ((sel[i] >> k) & M)
                | (((sel[i + 1] >> k) & M) << 1)
                | (((sel[i + 2] >> k) & M) << 2)
                | (((sel[i + 3] >> k) & M) << 3)
        };
        let mut a = mix(0);
        let mut d = mix(4);
        for t in 0..16 {
            add(
                b,
                base + 4 * t + k,
                tab[0][(a & 15) as usize] ^ tab[1][(d & 15) as usize],
            );
            a >>= 4;
            d >>= 4;
        }
    }
}

// Adjacent input pairs differ only in their high coordinate. 72 and
// 128 are both multiples of eight, so no group sees the omitted slots.
#[inline(never)]
fn transpose(b: &mut [u8], y: &[u8], start: usize, end: usize, high: E) {
    let m = high.pre_mul();
    let mut tab = [[E::ZERO; 16]; 2];
    for j in (start..end).step_by(8) {
        let col = if j < 72 { j } else { j + 56 };
        subsets(&mut tab[0], y, j);
        subsets(&mut tab[1], y, j + 4);
        let mut sel = [E::ZERO; 8];
        for i in 0..4 {
            let a = get(b, (col >> 1) + i);
            let h = E::pre_mul_apply(&m, a);
            sel[2 * i] = a ^ h;
            sel[2 * i + 1] = h;
        }
        for l in 0..5 {
            gather(
                b,
                SUM + 64 * l,
                &tab,
                core::array::from_fn(|i| wire_word(sel[i].0[l])),
            );
        }
    }
}

// For each of sixteen nibbles, store every XOR of its four alpha
// powers. The 64 powers for a single GF64 limb suffice for both the
// initial lane claim and the final direct contraction. Keep map output
// in polynomial basis so multiplying by X costs one shift and a mask.
#[inline(never)]
pub(crate) fn phi_table(out: &mut [u8], alpha: E) {
    let mut p = E::ONE;
    let step = alpha.pre_mul();
    for t in 0..16 {
        set(out, 16 * t, E::ZERO);
        for k in 0..4 {
            let v = E(p.0.map(wire_word));
            for j in 0..1 << k {
                let sum = get(out, t * 16 + j) ^ v;
                set(out, t * 16 + j + (1 << k), sum);
            }
            let next = 4 * t + k + 1;
            p = if next == 1 {
                alpha
            } else if next % 2 == 0 {
                // The singleton for alpha^(next/2) is already in the map.
                let half = next / 2;
                let cell = (half / 4) * 16 + (1 << (half % 4));
                E(get(out, cell).0.map(tower_word)).square()
            } else {
                E::pre_mul_apply(&step, p)
            };
        }
    }
    // Low terms of X^64 + X^4 + X^3 + X + 1 are the two nibbles of 0x1b.
    let defect = p ^ E((get(out, 11) ^ get(out, 17)).0.map(tower_word));
    set(out, 256, p);
    set(out, 257, defect);
}

#[inline(never)]
pub(crate) fn phi_limb(out: &[u8], mut word: u64) -> E {
    let mut x = E::ZERO;
    for t in 0..16 {
        x ^= get(out, t * 16 + (word as usize & 15));
        word >>= 4;
    }
    x
}

#[inline(never)]
fn corrections(b: &mut [u8], weights: &[u8], start: usize, end: usize) {
    let p = get(b, MAP + 256);
    let d = get(b, MAP + 257);
    let mut stride = if start == 0 {
        E::ONE
    } else {
        get(b, STRIDES + start)
    };
    for l in start..end {
        set(b, STRIDES + l, stride);
        let factor = (d * stride).pre_mul();
        for i in 0..32 {
            let c = E::pre_mul_apply(&factor, get(weights, i));
            set(b, CORRECTIONS + l * 32 + i, c);
        }
        stride *= p;
    }
    set(b, STRIDES + end, stride);
}

#[inline(never)]
fn seeds(b: &mut [u8], weights: &[u8]) {
    // Apply phi to individual 64-bit limbs before recombining. Multiplying
    // a row by Y only permutes and XORs whole limbs, so we can rotate the
    // five weighted limb sums instead of evaluating phi five times.
    let mut sums = [E::ZERO; 5];
    for i in 0..32 {
        let lambda = get(weights, i).pre_mul();
        for (l, v) in sums.iter_mut().enumerate() {
            *v ^= E::pre_mul_apply(&lambda, get(b, IMAGES + 5 * i + l));
        }
    }
    for l in 0..5 {
        let mut seed = sums[0];
        for (k, &x) in sums.iter().enumerate().skip(1) {
            seed ^= get(b, STRIDES + k) * x;
        }
        set(b, SEEDS + l, seed);
        let [a, b, c, d, e] = sums;
        sums = [e, a, b ^ e, c, d];
    }
    set(b, ACC, E::ZERO);
}

#[inline(never)]
fn carries(b: &mut [u8]) {
    b[CARRIES * 40..BANK * 40].fill(0);
    let mut tab = [[E::ZERO; 16]; 2];
    for i in (0..32).step_by(8) {
        let sel = core::array::from_fn::<_, 8, _>(|j| get(b, TEMP + i + j));
        for (j, &row) in sel.iter().enumerate() {
            set(b, TEMP + i + j, mul_y(row));
        }
        for k in 0..5 {
            subsets(&mut tab[0], b, CORRECTIONS + k * 32 + i);
            subsets(&mut tab[1], b, CORRECTIONS + k * 32 + i + 4);
            // Bit 63-t is the overflow during multiplication of X^t*x
            // by X. X^64 = X^4+X^3+X+1, so the first overflows can
            // contribute again after 60, 61 or 63 shifts. A third
            // overflow cannot reach the end of this 64-bit block.
            let bits = sel.map(|row| {
                let x = row.0[k];
                x ^ (x >> 60) ^ (x >> 61) ^ (x >> 63)
            });
            gather(b, CARRIES, &tab, bits);
        }
    }
}

#[inline(never)]
fn limb(b: &mut [u8], alpha: E, l: usize) {
    let m = alpha.pre_mul();
    let mut image = get(b, SEEDS + l);
    let mut acc = get(b, ACC);
    carries(b);
    acc ^= image * get(b, SUM + 64 * l);
    for k in 1..64 {
        image = E::pre_mul_apply(&m, image) ^ get(b, CARRIES + 64 - k);
        acc ^= image * get(b, SUM + 64 * l + k);
    }
    set(b, ACC, acc);
}

#[inline(always)]
fn projection(y: &[u8], k: usize) -> E {
    // The first 64 of every 256 words are reserved. This leaves 192
    // usable words, all mapping to physical columns >=128.
    get(y, 2 * (64 + k % 192) + ((k / 192) & 1) - 56)
}

#[inline(never)]
fn bank_rows(b: &mut [u8], bank: &[u8], y: &[u8], start: usize, end: usize) {
    for slot in start..end {
        let mut weight = get(bank, slot);
        let mut j = 5 * slot;
        // Most slots never reach a padding break. Use five consecutive
        // reads at stride 2 with a single address calculation.
        if j % 192 <= 187 {
            let at = 2 * (64 + j % 192) + ((j / 192) & 1) - 56;
            let mut v = get(y, at + 8);
            for i in (0..4).rev() {
                v = mul_y(v) ^ get(y, at + 2 * i);
            }
            add(b, BANK + j / 384, weight * v);
            continue;
        }
        let end = j + 5;
        while j < end {
            let pair = j / 384;
            let stop = end.min((pair + 1) * 384);
            let mut v = projection(y, stop - 1);
            for k in (j..stop - 1).rev() {
                v = mul_y(v) ^ projection(y, k);
            }
            add(b, BANK + pair, weight * v);
            // A slot straddling a physical row needs a second product.
            if stop < end {
                for _ in j..stop {
                    weight = mul_y(weight);
                }
            }
            j = stop;
        }
    }
}

/// Reuse the bind budget to expand the low eight column bits
/// before sampling Y. The prefix retains its 64-power map here too.
pub(crate) fn init(scratch: &mut [u8], z: &[E; 14]) {
    // Row factors and phi images depend only on z and the bind coin.
    // Store them ahead of the transposition, which rewrites slots 0..256.
    expand(scratch, ROW, &z[9..]);
    for i in 0..32 {
        let poly = E(get(scratch, ROW + permute_row(i)).0.map(wire_word));
        set(scratch, TEMP + i, poly);
        for l in 0..5 {
            let image = phi_limb(&scratch[MAP_OFFSET..], poly.0[l]);
            set(scratch, IMAGES + 5 * i + l, E(image.0.map(tower_word)));
        }
    }
    expand(scratch, 0, &z[..8]);
    scratch[BANK * 40..(BANK + 8) * 40].fill(0);
    scratch[SUM * 40..MAP_OFFSET].fill(0);
    scratch[CURSOR..SCRATCH].fill(0);
}

/// Advance one deterministic slice. Scratch must be initialized by init() and remain
/// private to the verifier while all inputs remain frozen. Inputs are the
/// last 14 evaluation coordinates, the 32 derived row weights, the two bind
/// coins, 578 tower-basis slot coefficients and 456 tower-basis Y
/// entries. Both byte arrays are little endian. None means malformed,
/// Some(None) means more work, Some(Some(value)) gives the final dot product.
#[inline(always)]
pub fn step(
    scratch: &mut [u8],
    z: &[E; 14],
    weights: &[u8],
    eta: E,
    alpha: E,
    bank: &[u8],
    y: &[u8],
) -> Option<Option<E>> {
    if weights.len() != 32 * 40 || bank.len() != 578 * 40 || y.len() != 456 * 40 {
        return None;
    }
    let (b, cursor) = scratch.get_mut(..SCRATCH)?.split_at_mut(CURSOR);
    let step = (u64::from_le_bytes(cursor.try_into().ok()?) as usize).checked_add(1)?;
    match step {
        1 => {
            transpose(b, y, 0, 232, z[8]);
            corrections(b, weights, 0, 2);
            bank_rows(b, bank, y, 0, 72);
        }
        2 => {
            transpose(b, y, 232, 456, z[8]);
            corrections(b, weights, 2, 5);
            bank_rows(b, bank, y, 72, 128);
        }
        3 => {
            seeds(b, weights);
            limb(b, alpha, 0);
            limb(b, alpha, 1);
            bank_rows(b, bank, y, 128, 136);
        }
        4 => {
            limb(b, alpha, 2);
            limb(b, alpha, 3);
            limb(b, alpha, 4);
            bank_rows(b, bank, y, 136, 148);
        }
        5 => {
            bank_rows(b, bank, y, 148, 578);
            let mut sum = E::ZERO;
            for i in 0..8 {
                sum ^= get(b, BANK + i) * get(weights, permute_row(i));
            }
            cursor.copy_from_slice(&5u64.to_le_bytes());
            return Some(Some(get(b, ACC) ^ eta * sum));
        }
        _ => return None,
    }
    cursor.copy_from_slice(&(step as u64).to_le_bytes());
    Some(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::fill_eq_table_f;
    extern crate std;
    use std::vec;

    // Expand each bank term separately, evaluate phi at all addresses,
    // and fold all 512 column weights before contraction.
    #[test]
    fn direct_matches_dense() {
        let mut seed = 971u64;
        let mut draw = || {
            E(core::array::from_fn(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            }))
        };
        let mut bank = vec![0; 578 * 40];
        let mut y = vec![0; 456 * 40];
        for w in bank.chunks_exact_mut(40).chain(y.chunks_exact_mut(40)) {
            w.copy_from_slice(&draw().to_bytes());
        }
        let point: [E; 5] = core::array::from_fn(|_| draw());
        let z = core::array::from_fn(|_| draw());
        let eta = draw();
        let alpha = draw();
        let mut powers = [E::ONE; 320];
        for i in 1..320 {
            powers[i] = powers[i - 1] * alpha;
        }
        let mut eq = vec![E::ZERO; 16384];
        fill_eq_table_f(&z, &mut eq);
        let mut lambda = [E::ZERO; 32];
        fill_eq_table_f(&point, &mut lambda);
        let mut weights = [E::ZERO; 512];
        for (k, x) in eq.into_iter().enumerate() {
            let row = (k >> 9) ^ (((k >> 9) & 3) << 3);
            let col = ((k & 255) << 1) | ((k >> 8) & 1);
            let mut image = E::ZERO;
            for (l, word) in x.0.map(wire_word).into_iter().enumerate() {
                for bit in 0..64 {
                    if word >> bit & 1 != 0 {
                        image ^= powers[64 * l + bit];
                    }
                }
            }
            weights[col] ^= lambda[row] * image;
        }
        for (slot, bytes) in bank.as_chunks::<40>().0.iter().enumerate() {
            let mut c = E::from_bytes(bytes);
            for k in 5 * slot..5 * slot + 5 {
                let i = 256 * (k / 192) + 64 + k % 192;
                let row = (i >> 9) ^ (((i >> 9) & 3) << 3);
                let col = 2 * (i & 255) + ((i >> 8) & 1);
                weights[col] ^= c * eta * lambda[row];
                c *= E::Y;
            }
        }
        let expected = (0..456).fold(E::ZERO, |sum, j| {
            sum ^ get(&y, j) * weights[if j < 72 { j } else { j + 56 }]
        });
        let mut scratch = vec![0; SCRATCH];
        let mut weights = [0u8; 32 * 40];
        for (i, x) in lambda.into_iter().enumerate() {
            set(&mut weights, i, x);
        }
        phi_table(&mut scratch[MAP_OFFSET..], alpha);
        init(&mut scratch, &z);
        assert!(step(&mut scratch, &z, &weights, eta, alpha, &bank[1..], &y).is_none());
        loop {
            if let Some(actual) = step(&mut scratch, &z, &weights, eta, alpha, &bank, &y).unwrap() {
                assert_eq!(actual, expected);
                break;
            }
        }
        assert!(step(&mut scratch, &z, &weights, eta, alpha, &bank, &y).is_none());
    }
}
