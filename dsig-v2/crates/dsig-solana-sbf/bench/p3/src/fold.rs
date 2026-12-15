//! Differential P3 STIR arithmetic benchmark. Draws, authenticated rows and
//! reference answers come from the host. No transcript or commitment authority.
use dsig_solana_wire::{
    field::{Ext3, GF2_64, PreMulExt3, SlabExt},
    row_tree::suffix::tower_word,
};
use pinocchio::{ProgramResult, error::ProgramError};

const FINAL: usize = 1152 + 43 * 128 + 53 * 384;
const FOLDS: usize = FINAL + 32 * 24;
const POINTS: usize = FOLDS + 96 * 24;
const TOTAL: usize = POINTS + 948 * 8;

// Native polynomial-basis Cantor vectors from p3_fold.cantor_basis().
// W_j(domain(i)) = domain(i >> j). Three six-bit lookups suffice.
const CANTOR: [u64; 18] = [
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
];
static SELECT: [[u64; 64]; 3] = {
    let mut t = [[0; 64]; 3];
    let mut k = 0;
    while k < 3 {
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
fn point(i: usize) -> u64 {
    SELECT[0][i & 63] ^ SELECT[1][(i >> 6) & 63] ^ SELECT[2][(i >> 12) & 63]
}

#[inline(always)]
fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

#[inline(never)]
fn ext(b: &[u8], at: usize) -> Ext3 {
    Ext3([
        tower_word(word(b, at)),
        tower_word(word(b, at + 8)),
        tower_word(word(b, at + 16)),
    ])
}

#[inline(never)]
fn fold(row: &[u8], coins: &[PreMulExt3; 4]) -> Ext3 {
    let mut v = [Ext3::ZERO; 8];
    for (i, x) in v.iter_mut().enumerate() {
        *x = if row.len() == 128 {
            let a = word(row, 16 * i);
            let b = word(row, 16 * i + 8);
            Ext3::from_gf64(GF2_64(tower_word(a))) ^ coins[0].mul_gf64(GF2_64(tower_word(a ^ b)))
        } else {
            let a = ext(row, 48 * i);
            let b = ext(row, 48 * i + 24);
            a ^ coins[0].mul(a ^ b)
        };
    }
    for (pass, coin) in coins[1..].iter().enumerate() {
        for j in 0..4 >> pass {
            let a = v[2 * j];
            v[j] = a ^ coin.mul(a ^ v[2 * j + 1]);
        }
    }
    v[0]
}

// Final statement uses monomial coefficients, not the interpolation rule
// above. The last tree has only 15 address bits, in the GF(2^16) subfield.
#[inline(never)]
fn evaluate(coeffs: &[Ext3; 32], idx: usize) -> Result<Ext3, ProgramError> {
    let mut v = *coeffs;
    for pass in 0..5 {
        let x = tower_word(point(idx >> pass));
        let twiddle = u32::try_from(x).map_err(|_| ProgramError::InvalidAccountData)?;
        for i in 0..16 >> pass {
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
    let (n, first, depth, vars, p0, rows, width) = match tree {
        0 => (43, 0, 18, 13, 0, 1152, 128),
        1 => (31, 43, 16, 9, 43 * 13, 1152 + 43 * 128, 384),
        2 => (
            22,
            74,
            15,
            5,
            43 * 13 + 31 * 9,
            1152 + 43 * 128 + 31 * 384,
            384,
        ),
        _ => return Err(ProgramError::InvalidInstructionData),
    };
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
    let coins = core::array::from_fn(|i| PreMulExt3::new(ext(account, (draw + i) * 24)));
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
        let value = fold(&leaves[start..start + width], &coins);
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
