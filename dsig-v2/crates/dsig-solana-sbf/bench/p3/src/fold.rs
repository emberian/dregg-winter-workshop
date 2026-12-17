//! Differential P3 STIR arithmetic benchmark. Draws, authenticated rows and
//! reference answers come from the host. No transcript or commitment authority.
use dsig_solana_wire::{
    field::{Ext3, GF2_64, PreMulExt3, PreMulGf64, SlabExt},
    row_tree::suffix::tower_word,
};
use pinocchio::{ProgramResult, error::ProgramError};

use crate::{DRAWS, N0, N1, N2, ROW_BYTES, SHAPE};
const FINAL: usize = DRAWS + ROW_BYTES;
const FOLDS: usize = FINAL + 32 * 24;
const POINTS: usize = FOLDS + (N0 + N1 + N2) * 24;
const TOTAL: usize = POINTS + (13 * N0 + 9 * N1 + 5 * N2) * 8;

// Native polynomial-basis Cantor vectors of Plonky3 0d80373 binary-field.
// W_j(domain(i)) = domain(i >> j). Use one lookup per six bits.
const CANTOR: [u64; 24] = [
    1,
    0x19c9369f278adc03,
    0xb848d14948d52b97,
    0xe5f0921e86ad769e,
    0x454a70e754ee7a57,
    0xaf1869279f21569f,
    0x501d2518e3ce5a54,
    0x189be8f8f84c1b84,
    0x12f4ab0a52ba0969,
    0x07732d7d6990c817,
    0x06ec364d0a087b2c,
    0x0671f0101819757d,
    0x1e3cc5732db6a35f,
    0xa30ac69959393f9a,
    0x5f1d9ba5c49d877f,
    0xa221e6bddc52370b,
    0x5a8a2150f1199d10,
    0xa646c4ced5ebfb52,
    0xed78145bce5f13b5,
    0x535abdf47e23045b,
    0x1f495b2fc7c16f0c,
    0,
    0,
    0, // indices are strictly below 2^21
];
static SELECT: [[u64; 64]; 4] = {
    let mut t = [[0; 64]; 4];
    let mut k = 0;
    while k < 4 {
        let mut i = 1usize;
        while i < 64 {
            t[k][i] = t[k][i & (i - 1)] ^ CANTOR[6 * k + i.trailing_zeros() as usize];
            i += 1;
        }
        k += 1;
    }
    t
};

#[inline(always)]
pub(super) fn point(i: usize) -> u64 {
    let high = if cfg!(feature = "rate8") {
        SELECT[3][(i >> 18) & 7]
    } else {
        0
    };
    high ^ SELECT[0][i & 63] ^ SELECT[1][(i >> 6) & 63] ^ SELECT[2][(i >> 12) & 63]
}

#[inline(always)]
pub(super) fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

#[inline(never)]
pub(super) fn ext(b: &[u8], at: usize) -> Ext3 {
    Ext3([
        tower_word(word(b, at)),
        tower_word(word(b, at + 8)),
        tower_word(word(b, at + 16)),
    ])
}

// All rows of the base tree use the same interpolation weights. Expand
// them once, then multiply base words only. Their sum is one, so omit
// weight zero by subtracting (XORing) the first word from all others.
#[inline(never)]
fn prepare<const W: usize>(oracle: &[u8], draw: usize, out: &mut [[PreMulGf64; 3]; W]) {
    let mut weights = [Ext3::ZERO; W];
    weights[0] = Ext3::ONE;
    let mut size = 1;
    while size < W {
        let coin = PreMulExt3::new(ext(oracle, 24 * (draw + size.ilog2() as usize)));
        for j in 0..size {
            weights[size + j] = coin.mul(weights[j]);
            weights[j] = weights[j] ^ weights[size + j];
        }
        size *= 2;
    }
    for j in 1..W {
        out[j] = weights[j].0.map(|a| PreMulGf64::new(GF2_64(a)));
    }
}

#[inline(never)]
pub(super) fn base<const W: usize>(rows: &[u8], oracle: &[u8], draw: usize, out: &mut [Ext3]) {
    let mut weights = [[PreMulGf64::new(GF2_64(0)); 3]; W];
    prepare(oracle, draw, &mut weights);
    for (row, result) in rows.chunks_exact(W * 8).zip(out) {
        let a = word(row, 0);
        let mut v = Ext3([tower_word(a), 0, 0]);
        for (j, w) in weights.iter().enumerate().skip(1) {
            let b = tower_word(word(row, 8 * j) ^ a);
            v = v ^ Ext3([w[0].mul_u64(b), w[1].mul_u64(b), w[2].mul_u64(b)]);
        }
        *result = v;
    }
}

#[inline(never)]
pub(super) fn fold<const PAIRS: usize>(row: &[u8], coins: &[PreMulExt3]) -> Ext3 {
    let mut v = [Ext3::ZERO; PAIRS];
    for (i, x) in v.iter_mut().enumerate() {
        let a = ext(row, 48 * i);
        let b = ext(row, 48 * i + 24);
        *x = a ^ coins[0].mul(a ^ b);
    }
    for (pass, coin) in coins[1..].iter().enumerate() {
        for j in 0..(PAIRS / 2) >> pass {
            let a = v[2 * j];
            v[j] = a ^ coin.mul(a ^ v[2 * j + 1]);
        }
    }
    v[0]
}

// Final statement uses monomial coefficients, not the interpolation rule
// above. Both presets use at most 18 address bits in the final tree.
#[inline(never)]
pub(super) fn evaluate<const N: usize>(
    coeffs: &[Ext3; N],
    idx: usize,
) -> Result<Ext3, ProgramError> {
    let mut v = *coeffs;
    for pass in 0..N.ilog2() {
        let x = tower_word(point(idx >> pass));
        let twiddle = u32::try_from(x).map_err(|_| ProgramError::InvalidAccountData)?;
        for i in 0..(N / 2) >> pass {
            v[i] = v[2 * i] ^ v[2 * i + 1].mul_twiddle(twiddle);
        }
    }
    Ok(v[0])
}

/// ix = [tree, first query in this tree, count]. Each call independently
/// reconstructs the four coins, and for tree two the 32 final coefficients.
#[inline(never)]
pub fn run(ix: &[u8], account: &[u8], staged: Option<(&[u8], &[u8])>) -> ProgramResult {
    let &[tree, start, count] = ix else {
        return Err(ProgramError::InvalidInstructionData);
    };
    let i = tree as usize;
    let &(depth, n, width) = SHAPE.get(i).ok_or(ProgramError::InvalidInstructionData)?;
    let first = [0, N0, N0 + N1][i];
    let vars = [13, 9, 5][i];
    let p0 = [0, 13 * N0, 13 * N0 + 9 * N1][i];
    let rows = [DRAWS, DRAWS + 128 * N0, DRAWS + 128 * N0 + 384 * N1][i];
    let start = start as usize;
    let end = start + count as usize;
    if count == 0 || end > n {
        return Err(ProgramError::InvalidInstructionData);
    }
    if account.len() != TOTAL {
        return Err(ProgramError::InvalidAccountData);
    }
    let (leaves, polynomial) = staged.unwrap_or((&account[rows..], &account[FINAL..]));
    let draw = 11 + 6 * tree as usize;
    let mut bases = [Ext3::ZERO; N0];
    if tree == 0 {
        base::<16>(
            &leaves[start * width..end * width],
            account,
            draw,
            &mut bases[start..end],
        );
    }
    let coins: [_; 4] = core::array::from_fn(|i| PreMulExt3::new(ext(account, (draw + i) * 24)));
    let mut coeffs = [Ext3::ZERO; 32];
    if tree == 2 {
        for (i, x) in coeffs.iter_mut().enumerate() {
            *x = ext(polynomial, 24 * i);
        }
    }
    for i in start..end {
        let q = first + i;
        let at = 768 + q * 4;
        let idx = u32::from_be_bytes(account[at..at + 4].try_into().unwrap()) as usize;
        if idx >= 1 << depth {
            return Err(ProgramError::InvalidAccountData);
        }
        let start = i * width;
        let value = if tree == 0 {
            bases[i]
        } else {
            fold::<8>(&leaves[start..start + width], &coins)
        };
        if value != ext(account, FOLDS + q * 24) {
            return Err(ProgramError::Custom(1));
        }
        let points = POINTS + 8 * (p0 + i * vars);
        for j in 0..vars {
            if point(idx >> (vars - 1 - j)) != word(account, points + 8 * j) {
                return Err(ProgramError::Custom(2));
            }
        }
        if tree == 2 && evaluate(&coeffs, idx)? != value {
            return Err(ProgramError::Custom(3));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interpolation_selects_each_column_and_preserves_constants() {
        fn check<const W: usize>() {
            let mut rows = [0u8; 512];
            let mut draws = [0u8; 120];
            let mut answers = [Ext3::ZERO; 2];
            for i in 0..W {
                rows[8 * i] = i as u8;
                rows[8 * (W + i)] = 73;
            }
            for index in 0..W {
                for j in 0..W.ilog2() as usize {
                    draws[j * 24] = ((index >> j) & 1) as u8;
                }
                base::<W>(&rows[..16 * W], &draws, 0, &mut answers);
                assert_eq!(
                    answers,
                    [
                        Ext3([tower_word(index as u64), 0, 0]),
                        Ext3([tower_word(73), 0, 0])
                    ]
                );
            }
        }
        check::<16>();
        check::<32>();
    }

    #[test]
    fn final_twiddles_fit_after_basis_conversion_and_run() {
        // The native Cantor words are wide. The multiplier consumes their
        // tower representations. Since both maps are binary-linear, the
        // basis check covers every valid combination in either tree shape.
        for i in 0..SHAPE[2].0 {
            assert!(u32::try_from(tower_word(point(1 << i))).is_ok());
        }
        assert!(point(2) > u64::from(u32::MAX));
        assert_eq!(tower_word(point(2)), 3);
        // Polynomial X at index 2. Set every folding coin to zero, so the
        // first row element must be exactly the reference value.
        let mut account = [0u8; TOTAL];
        let q = N0 + N1;
        let addr = 768 + q * 4;
        account[addr..addr + 4].copy_from_slice(&2u32.to_be_bytes());
        let value = CANTOR[1].to_le_bytes();
        let row = DRAWS + 128 * N0 + 384 * N1;
        account[row..row + 8].copy_from_slice(&value);
        account[FINAL + 24..FINAL + 32].copy_from_slice(&1u64.to_le_bytes());
        let folded = FOLDS + q * 24;
        account[folded..folded + 8].copy_from_slice(&value);
        let points = POINTS + (13 * N0 + 9 * N1) * 8;
        account[points + 24..points + 32].copy_from_slice(&1u64.to_le_bytes());
        account[points + 32..points + 40].copy_from_slice(&value);
        assert_eq!(run(&[2, 0, 1], &account, None), Ok(()));
        account[FINAL + 24] ^= 1;
        assert_eq!(
            run(&[2, 0, 1], &account, None),
            Err(ProgramError::Custom(3))
        );
    }
}
