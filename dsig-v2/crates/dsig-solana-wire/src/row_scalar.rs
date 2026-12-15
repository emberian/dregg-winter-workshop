//! Direct terminal scalar for the Quarter 32 × 456 row opening.
//! The verifier obtains every argument from the checked prefix, bind and
//! suffix transcripts. Never accept the returned scalar without comparing
//! it to the sumcheck final claim.
//!
//! Arithmetic is in the Solana tower except where we explicitly inspect
//! binary coefficients in the wire polynomial basis.

use crate::field::{Ext5 as E, SlabExt};
use crate::row_tree::suffix::{tower_element, wire_word};

// Scratch in 40-byte units. The first 256 cells hold a partial column equality
// table and are reused after transposition. The cursor is program-owned.
const SUM: usize = 368;
const LAMBDA: usize = SUM + 320;
const CURSOR: usize = (LAMBDA + 32) * 40;
pub const SCRATCH: usize = CURSOR + 8;
const ROW: usize = 0;
const POWERS: usize = 256;
const STRIDES: usize = POWERS + 64;
const CORRECTIONS: usize = ROW + 32;
const SEEDS: usize = 192;
const ACC: usize = SEEDS + 5;
const CARRIES: usize = ACC + 1;
const BANK: usize = CARRIES + 64;
const TEMP: usize = 333;
// After seeds(), CARRIES and BANK may safely overlap dead POWERS.
const _: () = {
    assert!(CORRECTIONS + 160 <= SEEDS);
    assert!(SEEDS + 5 <= POWERS);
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

#[inline(never)]
fn expand(b: &mut [u8], base: usize, coords: &[E]) {
    set(b, base, E::ONE);
    for (k, &r) in coords.iter().enumerate() {
        let m = r.pre_mul();
        let n = 1 << k;
        for j in 0..n {
            let x = get(b, base + j);
            let hi = E::pre_mul_apply(&m, x);
            set(b, base + j, x ^ hi);
            set(b, base + n + j, hi);
        }
    }
}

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

#[inline(always)]
fn gather(b: &mut [u8], base: usize, tab: &[E; 16], [a, d, e, f]: [u64; 4]) {
    // Gather 16 nibbles in parallel. Each nibble selects one
    // subset. Four passes account for all 64 coefficient bits.
    const M: u64 = 0x1111_1111_1111_1111;
    for k in 0..4 {
        let mut masks =
            ((a >> k) & M) | (((d >> k) & M) << 1) | (((e >> k) & M) << 2) | (((f >> k) & M) << 3);
        for t in 0..16 {
            add(b, base + 4 * t + k, tab[(masks & 15) as usize]);
            masks >>= 4;
        }
    }
}

// For every basis bit k, XOR all Y[j] selected by bit k of the permuted
// column equality. Four adjacent Y entries share a 16-element subset table.
// The 56 skipped columns are zero, but their coordinates were still used.
#[inline(never)]
fn transpose(b: &mut [u8], y: &[u8], start: usize, end: usize, high: E) {
    let m = high.pre_mul();
    let mut tab = [E::ZERO; 16];
    for j in (start..end).step_by(4) {
        let col = if j < 72 { j } else { j + 56 };
        subsets(&mut tab, y, j);
        // The high coordinate is the physical low bit. Expand its
        // sibling pair in registers and skip all 28 omitted pairs.
        let a = get(b, col >> 1);
        let d = get(b, (col >> 1) + 1);
        let ah = E::pre_mul_apply(&m, a);
        let dh = E::pre_mul_apply(&m, d);
        let sel = [a ^ ah, ah, d ^ dh, dh];
        for l in 0..5 {
            gather(b, SUM + 64 * l, &tab, sel.map(|x| wire_word(x.0[l])));
        }
    }
}

#[inline(never)]
fn powers(b: &mut [u8], alpha: E) {
    // Only 64 successive powers are required. Multiplication by X
    // contributes a correction D for each overflowing polynomial limb.
    let m = alpha.pre_mul();
    let mut p = E::ONE;
    for i in 0..64 {
        set(b, POWERS + i, p);
        p = E::pre_mul_apply(&m, p);
    }
    let d = p ^ get(b, POWERS + 4) ^ get(b, POWERS + 3) ^ alpha ^ E::ONE;
    set(b, STRIDES, p);
    set(b, STRIDES + 1, d);
}

#[inline(never)]
fn corrections(b: &mut [u8]) {
    let p = get(b, STRIDES);
    let d = get(b, STRIDES + 1);
    let mut stride = E::ONE;
    for l in 0..5 {
        set(b, STRIDES + l, stride);
        let factor = (d * stride).pre_mul();
        for i in 0..32 {
            let c = E::pre_mul_apply(&factor, get(b, LAMBDA + i));
            set(b, CORRECTIONS + l * 32 + i, c);
        }
        stride *= p;
    }
}

#[inline(never)]
fn seeds(b: &mut [u8]) {
    // Apply phi to individual 64-bit limbs before recombining. Multiplying
    // a row by Y only permutes and XORs whole limbs, so we can rotate the
    // five weighted limb sums instead of evaluating phi five times.
    let mut sums = [E::ZERO; 5];
    for i in 0..32 {
        let poly = E(get(b, ROW + permute_row(i)).0.map(wire_word));
        set(b, TEMP + i, poly);
    }
    for i in 0..32 {
        set(b, ROW + i, get(b, TEMP + i));
    }
    // The 16 selectors use the same nibble power table across all rows.
    // Reuse the correction cells until the weighted seed sums are ready.
    b[CORRECTIONS * 40..SEEDS * 40].fill(0);
    let mut tab = [E::ZERO; 16];
    for n in 0..16 {
        subsets(&mut tab, b, POWERS + 4 * n);
        for j in 0..160 {
            let x = u64::from_le_bytes(b[8 * j..8 * j + 8].try_into().unwrap());
            add(b, CORRECTIONS + j, tab[((x >> (4 * n)) & 15) as usize]);
        }
    }
    for i in 0..32 {
        let lambda = get(b, LAMBDA + i).pre_mul();
        for (l, v) in sums.iter_mut().enumerate() {
            *v ^= E::pre_mul_apply(&lambda, get(b, CORRECTIONS + 5 * i + l));
        }
    }
    corrections(b);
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
    b[BANK * 40..(BANK + 8) * 40].fill(0);
}

#[inline(never)]
fn carries(b: &mut [u8]) {
    b[CARRIES * 40..BANK * 40].fill(0);
    let mut tab = [E::ZERO; 16];
    for i in (0..32).step_by(4) {
        let sel = core::array::from_fn::<_, 4, _>(|j| get(b, ROW + i + j));
        for (j, &row) in sel.iter().enumerate() {
            set(b, ROW + i + j, mul_y(row));
        }
        for k in 0..5 {
            subsets(&mut tab, b, CORRECTIONS + k * 32 + i);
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
fn limb(b: &mut [u8], alpha: E, l: usize, first: usize, last: usize) {
    let m = alpha.pre_mul();
    let mut image = get(b, SEEDS + l);
    let mut acc = get(b, ACC);
    if first == 0 {
        carries(b);
        acc ^= image * get(b, SUM + 64 * l);
    }
    for k in first.max(1)..last {
        image = E::pre_mul_apply(&m, image) ^ get(b, CARRIES + 64 - k);
        acc ^= image * get(b, SUM + 64 * l + k);
    }
    set(b, ACC, acc);
    set(b, SEEDS + l, image);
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
        let mut weight = tower_element(bank[40 * slot..40 * slot + 40].try_into().unwrap());
        let mut j = 5 * slot;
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

/// Advance one deterministic slice. Scratch starts zeroed and must remain
/// private to the verifier while all inputs remain frozen. Inputs are the
/// last 14 evaluation coordinates, the five row challenges, the two bind
/// coins, 578 polynomial-basis slot coefficients and 456 tower-basis Y
/// entries. Both byte arrays are little endian. None means malformed,
/// Some(None) means more work, Some(Some(value)) gives the final dot product.
#[inline(always)]
pub fn step(
    scratch: &mut [u8],
    z: &[E; 14],
    point: &[E; 5],
    eta: E,
    alpha: E,
    bank: &[u8],
    y: &[u8],
) -> Option<Option<E>> {
    if bank.len() != 578 * 40 || y.len() != 456 * 40 {
        return None;
    }
    let (b, cursor) = scratch.get_mut(..SCRATCH)?.split_at_mut(CURSOR);
    let step = u64::from_le_bytes(cursor.try_into().ok()?) as usize;
    match step {
        0 => {
            expand(b, LAMBDA, point);
            expand(b, 0, &z[..8]);
            b[SUM * 40..LAMBDA * 40].fill(0);
            powers(b, alpha);
        }
        1..=2 => {
            let j = (step - 1) * 228;
            transpose(b, y, j, j + 228, z[8]);
        }
        3 => {
            expand(b, ROW, &z[9..]);
            seeds(b);
        }
        // Split the middle limb across the two cranks. Its image
        // and carry table continue unchanged at the boundary.
        4 => {
            limb(b, alpha, 0, 0, 64);
            limb(b, alpha, 1, 0, 64);
            limb(b, alpha, 2, 0, 22);
        }
        5 => {
            limb(b, alpha, 2, 22, 64);
            limb(b, alpha, 3, 0, 64);
            limb(b, alpha, 4, 0, 64);
        }
        6..=7 => {
            let j = (step - 6) * 289;
            bank_rows(b, bank, y, j, j + 289);
            if step == 7 {
                let mut sum = E::ZERO;
                for i in 0..8 {
                    sum ^= get(b, BANK + i) * get(b, LAMBDA + permute_row(i));
                }
                cursor.copy_from_slice(&8u64.to_le_bytes());
                return Some(Some(get(b, ACC) ^ eta * sum));
            }
        }
        _ => return None,
    }
    cursor.copy_from_slice(&((step + 1) as u64).to_le_bytes());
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
        let point = core::array::from_fn(|_| draw());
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
            let mut c = tower_element(bytes);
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
        assert!(step(&mut scratch, &z, &point, eta, alpha, &bank[1..], &y).is_none());
        loop {
            if let Some(actual) = step(&mut scratch, &z, &point, eta, alpha, &bank, &y).unwrap() {
                assert_eq!(actual, expected);
                break;
            }
        }
        assert!(step(&mut scratch, &z, &point, eta, alpha, &bank, &y).is_none());
    }
}
