//! Pay-Per-Bit Transpose-Dual `Row-SIS` Commitment over `Fp61` (`p = 2^61 - 2^54 + 1`).
//!
//! ### Why Transpose-Dual `Row-SIS` Breaks the Reed-Solomon `WHIR` Bit-Pricing Bottleneck
//! Under Reed-Solomon `WHIR`, committing `d * B * N` binary `{0, 1}` indicator cells (`Shout`)
//! encodes every `{0, 1}` entry into a full 61-bit codeword symbol, costing `O(d B N log(dBN))`
//! field multiplications.
//!
//! `RowSisCommit` commits an `n x m` witness matrix `M` (`n <= MAX_ROWS = 1024`) against a
//! PRG-seeded SIS matrix `A in F_{p61}^{KAPPA x m}` (`KAPPA = 384`) as the transpose-dual image:
//!
//! ```text
//! T = A * M^T  mod p61   in F_{p61}^{KAPPA x n}
//! ```
//!
//! 1. **Pay-Per-Bit Binary Fast-Path (`commit_binary`)**:
//!    For `{0, 1}` columns (`Shout(d, B)` one-hot indicators, DFA transition selectors, `Flock`
//!    `chi`-AND bits):
//!    * `0` entries are **skipped (`0` ops)**;
//!    * `1` entries perform **pure `Fp` addition `T[:, r] += A[:, j]` (`0` multiplications,
//!      `g_w = 1` digit, `0` radix split)**!
//!
//!    For `Shout(d, B)` with `N` queries, only `d * N` cells are `1` regardless of `B`, so
//!    commitment work is `d * N * KAPPA` additions and **zero** multiplications!
//!
//! 2. **General `Fp61` Signed Base-`2^16` Decomposition (`commit_fp`, `g_w = 4`)**:
//!    Centers `v in F_{p61}` into `(-p61/2, p61/2) subset (-2^60, 2^60)` and decomposes into
//!    `4` balanced signed digits `d_l in [-2^15, 2^15]`.
//!    At open time, row challenge `u_1 in F_{p61}^n` (`n <= 1024`) is decomposed into `4` signed
//!    base-`2^16` digit vectors `u_{b} in [-2^15, 2^15]^n`. Each folded integer vector
//!    `w_{l,b} = M_l^T * u_b` satisfies:
//!    * Binary witness (`|M| <= 1`): `||w_b||_inf <= 1024 * 2^15 = 2^25 << p61/2`,
//!    * General witness (`|M_l| <= 2^15`): `||w_{l,b}||_inf <= 1024 * 2^30 = 2^40 << p61/2`.
//!
//!    Hence **zero `mod p61` wrap-around** occurs!
//!
//! 3. **Inner-Ajtai Role & Asymptotic Opening Complexity (Honest Accounting)**:
//!    `RowSisCommit` is an **inner Ajtai / transpose-dual commitment tier**, NOT a standalone
//!    `< 64 KiB` sublinear PCS: sending the folded row vectors `w_{l,b} in Z^m` directly has
//!    `O(m) = O(sqrt(N))` opening size (`~120 KiB` at `N = 2^20`, `~480 KiB` at `N = 2^24` with
//!    `n = 1024`) and `O(KAPPA * m)` verifier work unless composed with an outer `LaBRADOR`/`Akita`
//!    norm-and-dot-product recursive compressor.
//!
//! 4. **Mandatory Booleanity Pairing on `{0, 1}` Columns**:
//!    Small infinity norm `||w_b||_inf <= 2^25` binds integer shortness (`{-1, 0, 1, 2}`), NOT
//!    `{0, 1}` booleanity by itself; `prove_binary_opening` / `verify_binary_opening` pairs the
//!    Row-SIS opening with a degree-2 booleanity zerocheck `sum_x eq(z, x) b(x)(b(x) - 1) = 0`.

use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};

use crate::sumcheck::{prove_product, verify_product};

/// SIS output rows (`384` `Fp61` elements = ~2,928 bytes per row image).
pub const KAPPA: usize = 384;

/// Maximum row dimension `n` per unchunked transpose-dual block (`1024 * 2^30 = 2^40 << p61/2`).
pub const MAX_ROWS: usize = 1024;

/// Number of balanced base-`2^16` digits for general `Fp61` elements (`4 * 16 = 64 > 61`).
pub const RADIX_DIGITS: usize = 4;

/// Signed digit half-width `2^15 = 32768`.
pub const DIGIT_BOUND: i64 = 1 << 15;

/// Infinity-norm bound for binary `{0, 1}` folded witnesses: `n * 2^15 <= 1024 * 2^15 = 2^25`.
pub const BINARY_NORM_BOUND: u64 = (MAX_ROWS as u64) * (DIGIT_BOUND as u64);

/// Infinity-norm bound for general `Fp61` digit-folded witnesses: `1024 * 2^15 * 2^15 = 2^40`.
pub const GENERAL_NORM_BOUND: u64 = (MAX_ROWS as u64) * (DIGIT_BOUND as u64) * (DIGIT_BOUND as u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowSisError {
    /// Invalid dimensions (`rows == 0`, `rows > MAX_ROWS`, or mismatched lengths).
    Shape,
    /// Binary commit called with a value outside `{0, 1}`.
    NotBinary,
    /// Folded witness exceeds the exact no-wraparound infinity-norm bound.
    NormOverflow { limb: usize, chal_digit: usize, observed: u64, limit: u64 },
    /// Linear Row-SIS check `A * w_{l,b} == T_l * u_b (mod p61)` failed.
    LinearBinding { limb: usize, chal_digit: usize },
    /// Multilinear evaluation mismatch against folded columns.
    EvalMismatch,
    /// Paired `{0, 1}` booleanity sumcheck failed.
    Booleanity,
}

/// Deterministic PRG-expanded SIS matrix `A in F_{p61}^{KAPPA x cols}` stored column-major
/// (`col_j` is contiguous `a_cols[j * KAPPA .. (j + 1) * KAPPA]`) so `T[:, r] += A[:, j]` is a
/// single cache-line sequential vector addition!
#[derive(Clone, Debug)]
pub struct RowSisKey {
    pub seed: [u8; 32],
    pub cols: usize,
    pub a_cols: Vec<Fp>,
}

impl RowSisKey {
    pub fn from_seed(seed: [u8; 32], cols: usize) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let a_cols = (0..KAPPA * cols).map(|_| rng.fp()).collect();
        Self { seed, cols, a_cols }
    }

    #[inline]
    pub fn col(&self, j: usize) -> &[Fp] {
        &self.a_cols[j * KAPPA..(j + 1) * KAPPA]
    }

    /// Compute `A * w mod p61` (`w` has length `self.cols`) returning a `KAPPA`-vector.
    pub fn mul_vec_i64(&self, w: &[i64]) -> Vec<Fp> {
        assert_eq!(w.len(), self.cols);
        let mut out = vec![Fp::ZERO; KAPPA];
        for (j, &wj) in w.iter().enumerate() {
            if wj == 0 {
                continue;
            }
            let col = self.col(j);
            if wj == 1 {
                for (o, &a) in out.iter_mut().zip(col) {
                    *o += a;
                }
            } else if wj == -1 {
                for (o, &a) in out.iter_mut().zip(col) {
                    *o -= a;
                }
            } else {
                let coeff = i64_to_fp(wj);
                for (o, &a) in out.iter_mut().zip(col) {
                    *o += a * coeff;
                }
            }
        }
        out
    }
}

#[inline]
pub fn i64_to_fp(x: i64) -> Fp {
    if x >= 0 {
        Fp::new(x as u64)
    } else {
        Fp::ZERO - Fp::new((-x) as u64)
    }
}

/// Center `v in F_{p61}` into `(-(p-1)/2, (p-1)/2] subset (-2^60, 2^60)`.
#[inline]
pub fn fp_to_centered_i64(v: Fp) -> i64 {
    let raw = v.value();
    let half_p = dsig_field::fp::P >> 1;
    if raw <= half_p {
        raw as i64
    } else {
        (raw as i128 - dsig_field::fp::P as i128) as i64
    }
}

/// Balanced base-`2^16` signed decomposition of `v in F_{p61}` into `4` digits in `[-2^15, 2^15]`.
pub fn decompose_base16_signed(v: Fp) -> [i64; RADIX_DIGITS] {
    let mut cur = fp_to_centered_i64(v);
    let mut digits = [0i64; RADIX_DIGITS];
    for d in &mut digits {
        let rem = cur.rem_euclid(1 << 16);
        let signed = if rem > DIGIT_BOUND { rem - (1 << 16) } else { rem };
        *d = signed;
        cur = (cur - signed) >> 16;
    }
    debug_assert_eq!(cur, 0);
    digits
}

/// Transpose-dual Row-SIS commitment `T` for either binary (`limbs.len() == 1`) or general
/// `Fp61` (`limbs.len() == RADIX_DIGITS`) `rows x cols` matrices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowSisCommitment {
    pub rows: usize,
    pub cols: usize,
    pub is_binary: bool,
    /// `limbs[l]` has length `KAPPA * rows` (row-major by `r`: `T_l[:, r]` is `limbs[l][r * KAPPA..(r + 1) * KAPPA]`).
    pub limbs: Vec<Vec<Fp>>,
}

impl RowSisCommitment {
    pub fn size_bytes(&self) -> usize {
        16 + self.limbs.iter().map(|v| v.len() * Fp::BYTES).sum::<usize>()
    }

    pub fn bind_to_transcript(&self, t: &mut Transcript) {
        let mut hdr = b"dsig-hypergraph/row-sis/v1".to_vec();
        hdr.extend_from_slice(&(self.rows as u64).to_le_bytes());
        hdr.extend_from_slice(&(self.cols as u64).to_le_bytes());
        hdr.push(self.is_binary as u8);
        t.absorb(b"rowsis/hdr", &hdr);
        for limb in &self.limbs {
            t.absorb_fp(b"rowsis/limb", limb);
        }
    }
}

/// Statistics highlighting the pay-per-bit zero-mul invariant on `{0, 1}` witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowSisCommitStats {
    pub skipped_zeros: usize,
    pub column_additions: usize,
    pub field_multiplications: usize,
}

/// Commit a `{0, 1}` witness matrix `matrix` (`rows * cols` row-major) via Pay-Per-Bit Row-SIS:
/// * `0` entries perform `0` operations;
/// * `1` entries perform pure vector addition `T[:, r] += A[:, j]` (`0` multiplications, `0` radix split!).
pub fn commit_binary(
    key: &RowSisKey,
    rows: usize,
    cols: usize,
    matrix: &[u8],
) -> Result<(RowSisCommitment, RowSisCommitStats), RowSisError> {
    if rows == 0 || rows > MAX_ROWS || cols != key.cols || matrix.len() != rows * cols {
        return Err(RowSisError::Shape);
    }
    let mut t_img = vec![Fp::ZERO; KAPPA * rows];
    let mut skipped_zeros = 0usize;
    let mut column_additions = 0usize;
    for r in 0..rows {
        let t_row = &mut t_img[r * KAPPA..(r + 1) * KAPPA];
        let m_row = &matrix[r * cols..(r + 1) * cols];
        for (j, &bit) in m_row.iter().enumerate() {
            match bit {
                0 => skipped_zeros += 1,
                1 => {
                    column_additions += 1;
                    let a_col = key.col(j);
                    for (dst, &a) in t_row.iter_mut().zip(a_col) {
                        *dst += a;
                    }
                }
                _ => return Err(RowSisError::NotBinary),
            }
        }
    }
    Ok((
        RowSisCommitment {
            rows,
            cols,
            is_binary: true,
            limbs: vec![t_img],
        },
        RowSisCommitStats {
            skipped_zeros,
            column_additions,
            field_multiplications: 0,
        },
    ))
}

/// Decomposed state kept by the prover for general `Fp61` Row-SIS openings.
#[derive(Clone, Debug)]
pub struct RowSisFpState {
    pub rows: usize,
    pub cols: usize,
    /// `digits[l]` (`l in 0..4`) holds `rows * cols` signed digits in `[-2^15, 2^15]`.
    pub digits: [Vec<i64>; RADIX_DIGITS],
}

/// Commit a general `Fp61` witness matrix (`rows * cols` row-major) via 4-digit signed base-`2^16` Row-SIS.
pub fn commit_fp(
    key: &RowSisKey,
    rows: usize,
    cols: usize,
    matrix: &[Fp],
) -> Result<(RowSisCommitment, RowSisFpState), RowSisError> {
    if rows == 0 || rows > MAX_ROWS || cols != key.cols || matrix.len() != rows * cols {
        return Err(RowSisError::Shape);
    }
    let mut digits: [Vec<i64>; RADIX_DIGITS] = std::array::from_fn(|_| vec![0i64; rows * cols]);
    let mut limbs: Vec<Vec<Fp>> = (0..RADIX_DIGITS).map(|_| vec![Fp::ZERO; KAPPA * rows]).collect();
    for r in 0..rows {
        for j in 0..cols {
            let ds = decompose_base16_signed(matrix[r * cols + j]);
            let a_col = key.col(j);
            for l in 0..RADIX_DIGITS {
                let dl = ds[l];
                digits[l][r * cols + j] = dl;
                if dl == 0 {
                    continue;
                }
                let coeff = i64_to_fp(dl);
                let t_row = &mut limbs[l][r * KAPPA..(r + 1) * KAPPA];
                for (dst, &a) in t_row.iter_mut().zip(a_col) {
                    *dst += a * coeff;
                }
            }
        }
    }
    Ok((
        RowSisCommitment {
            rows,
            cols,
            is_binary: false,
            limbs,
        },
        RowSisFpState { rows, cols, digits },
    ))
}

/// Inner-Ajtai Row-SIS opening proof (`O(cols)` folded signed integer vectors + optional booleanity sumcheck).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowSisOpening {
    /// `folded[l][b]` (`l` in `0..num_limbs`, `b` in `0..RADIX_DIGITS`) has length `cols`.
    pub folded: Vec<[Vec<i64>; RADIX_DIGITS]>,
    /// Present iff `commitment.is_binary`: degree-3 sumcheck rounds + final evaluation for `eq(z, x) b(x)(b(x)-1) = 0`.
    pub bool_rounds: Option<(Vec<Vec<Ext5>>, Ext5)>,
}

impl RowSisOpening {
    /// Raw byte size (6 bytes per `<= 41`-bit signed entry in `folded` + 40 bytes per `Ext5` round element).
    pub fn size_bytes(&self) -> usize {
        let vec_bytes: usize = self
            .folded
            .iter()
            .map(|arr| arr.iter().map(|w| w.len() * 6).sum::<usize>())
            .sum();
        let bool_bytes = self
            .bool_rounds
            .as_ref()
            .map_or(0, |(rs, _)| (1 + rs.iter().map(Vec::len).sum::<usize>()) * 40);
        vec_bytes + bool_bytes
    }
}

/// Decompose a row-challenge vector `u_row in F_{p61}^rows` into `4` signed base-`2^16` digit vectors.
fn decompose_row_challenge(u_row: &[Fp]) -> [Vec<i64>; RADIX_DIGITS] {
    let rows = u_row.len();
    let mut out: [Vec<i64>; RADIX_DIGITS] = std::array::from_fn(|_| vec![0i64; rows]);
    for (r, &u) in u_row.iter().enumerate() {
        let ds = decompose_base16_signed(u);
        for b in 0..RADIX_DIGITS {
            out[b][r] = ds[b];
        }
    }
    out
}

/// Compute `T_l * u_b mod p61` (`KAPPA` elements) where `t_limb` has length `KAPPA * rows`.
fn fold_commitment_limb(t_limb: &[Fp], rows: usize, u_b: &[i64]) -> Vec<Fp> {
    let mut acc = vec![Fp::ZERO; KAPPA];
    for r in 0..rows {
        let ur = u_b[r];
        if ur == 0 {
            continue;
        }
        let coeff = i64_to_fp(ur);
        let t_row = &t_limb[r * KAPPA..(r + 1) * KAPPA];
        for (dst, &tv) in acc.iter_mut().zip(t_row) {
            *dst += tv * coeff;
        }
    }
    acc
}

/// Prove evaluation of a general `Fp61` `rows x cols` matrix (`rows = 2^log_rows`, `cols = 2^log_cols`)
/// at multilinear point `(r_col, r_row)` (base-field row challenge `u_row` + extension column evaluation).
pub fn open_fp(
    comm: &RowSisCommitment,
    state: &RowSisFpState,
    u_row: &[Fp],
    u_col: &[Ext5],
) -> Result<(Ext5, RowSisOpening), RowSisError> {
    if comm.is_binary || u_row.len() != comm.rows || u_col.len() != comm.cols {
        return Err(RowSisError::Shape);
    }
    let u_digits = decompose_row_challenge(u_row);
    let mut folded = Vec::with_capacity(RADIX_DIGITS);
    let mut eval = Ext5::ZERO;
    let base16 = Fp::new(1 << 16);
    let mut pow_l = Fp::ONE;
    for l in 0..RADIX_DIGITS {
        let m_l = &state.digits[l];
        let mut limb_vecs: [Vec<i64>; RADIX_DIGITS] = std::array::from_fn(|_| vec![0i64; comm.cols]);
        let mut pow_lb = pow_l;
        for b in 0..RADIX_DIGITS {
            let ub = &u_digits[b];
            let w = &mut limb_vecs[b];
            for r in 0..comm.rows {
                let ur = ub[r];
                if ur == 0 {
                    continue;
                }
                let row_slice = &m_l[r * comm.cols..(r + 1) * comm.cols];
                for j in 0..comm.cols {
                    w[j] += row_slice[j] * ur;
                }
            }
            let dot_col: Ext5 = w.iter().zip(u_col).map(|(&wj, &cj)| cj.mul_base(i64_to_fp(wj))).sum();
            eval += dot_col.mul_base(pow_lb);
            pow_lb *= base16;
        }
        folded.push(limb_vecs);
        pow_l *= base16;
    }
    Ok((eval, RowSisOpening { folded, bool_rounds: None }))
}

/// Verify an opening (`open_fp` or `open_binary` core check) against `key` and `comm`.
pub fn verify_opening_core(
    key: &RowSisKey,
    comm: &RowSisCommitment,
    u_row: &[Fp],
    u_col: &[Ext5],
    claimed_eval: Ext5,
    opening: &RowSisOpening,
) -> Result<(), RowSisError> {
    let expected_limbs = if comm.is_binary { 1 } else { RADIX_DIGITS };
    if comm.rows == 0
        || comm.rows > MAX_ROWS
        || comm.cols != key.cols
        || comm.limbs.len() != expected_limbs
        || opening.folded.len() != expected_limbs
        || u_row.len() != comm.rows
        || u_col.len() != comm.cols
    {
        return Err(RowSisError::Shape);
    }
    let norm_limit = if comm.is_binary { BINARY_NORM_BOUND } else { GENERAL_NORM_BOUND };
    let u_digits = decompose_row_challenge(u_row);
    let base16 = Fp::new(1 << 16);
    let mut pow_l = Fp::ONE;
    let mut recomputed = Ext5::ZERO;
    for l in 0..expected_limbs {
        let mut pow_lb = pow_l;
        for b in 0..RADIX_DIGITS {
            let w = &opening.folded[l][b];
            if w.len() != comm.cols {
                return Err(RowSisError::Shape);
            }
            let max_abs = w.iter().map(|&x| x.unsigned_abs()).max().unwrap_or(0);
            if max_abs > norm_limit {
                return Err(RowSisError::NormOverflow {
                    limb: l,
                    chal_digit: b,
                    observed: max_abs,
                    limit: norm_limit,
                });
            }
            let lhs = key.mul_vec_i64(w);
            let rhs = fold_commitment_limb(&comm.limbs[l], comm.rows, &u_digits[b]);
            if lhs != rhs {
                return Err(RowSisError::LinearBinding { limb: l, chal_digit: b });
            }
            let dot_col: Ext5 = w.iter().zip(u_col).map(|(&wj, &cj)| cj.mul_base(i64_to_fp(wj))).sum();
            recomputed += dot_col.mul_base(pow_lb);
            pow_lb *= base16;
        }
        pow_l *= base16;
    }
    if recomputed != claimed_eval {
        return Err(RowSisError::EvalMismatch);
    }
    Ok(())
}

/// Complete binary Row-SIS opening paired with a degree-3 booleanity zerocheck
/// `sum_x eq(z, x) M(x) (M(x) - 1) = 0`, binding `M in {0, 1}^{rows x cols}` (not merely `||w||_inf`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryRowSisProof {
    pub eval_opening: RowSisOpening,
    pub bool_rounds: Vec<Vec<Ext5>>,
    /// Coordinate projections `v_k = <M^T e_k, eq(rho_col)>` (`k in 0..5`) of `M(rho_col, rho_row)`.
    pub bool_coord_evals: [Ext5; 5],
    pub bool_opening: RowSisOpening,
}

fn fold_i64_matrix(rows: usize, cols: usize, matrix: &[i64], u_row: &[Fp], u_col: &[Ext5]) -> (Ext5, RowSisOpening) {
    let u_digits = decompose_row_challenge(u_row);
    let mut limb_vecs: [Vec<i64>; RADIX_DIGITS] = std::array::from_fn(|_| vec![0i64; cols]);
    let base16 = Fp::new(1 << 16);
    let mut pow_b = Fp::ONE;
    let mut eval = Ext5::ZERO;
    for b in 0..RADIX_DIGITS {
        let ub = &u_digits[b];
        let w = &mut limb_vecs[b];
        for r in 0..rows {
            let ur = ub[r];
            if ur == 0 {
                continue;
            }
            let row_slice = &matrix[r * cols..(r + 1) * cols];
            for j in 0..cols {
                w[j] += row_slice[j] * ur;
            }
        }
        let dot_col: Ext5 = w.iter().zip(u_col).map(|(&wj, &cj)| cj.mul_base(i64_to_fp(wj))).sum();
        eval += dot_col.mul_base(pow_b);
        pow_b *= base16;
    }
    (eval, RowSisOpening { folded: vec![limb_vecs], bool_rounds: None })
}

fn ext5_basis_mul(k: usize, val: Ext5) -> Ext5 {
    let mut xk = [Fp::ZERO; 5];
    xk[k] = Fp::ONE;
    Ext5(xk) * val
}

/// Prove evaluation `<M * u_col, u_row>` AND `{0, 1}` booleanity of a committed `2^log_rows x 2^log_cols` matrix.
pub fn prove_binary_opening(
    comm: &RowSisCommitment,
    matrix: &[u8],
    u_row: &[Fp],
    u_col: &[Ext5],
    t: &mut Transcript,
) -> Result<(Ext5, BinaryRowSisProof), RowSisError> {
    if !comm.is_binary
        || !comm.rows.is_power_of_two()
        || !comm.cols.is_power_of_two()
        || matrix.len() != comm.rows * comm.cols
        || matrix.iter().any(|&b| b > 1)
    {
        return Err(RowSisError::Shape);
    }
    let m_i64: Vec<i64> = matrix.iter().map(|&b| b as i64).collect();
    prove_binary_from_i64(comm, &m_i64, u_row, u_col, t)
}

fn prove_binary_from_i64(
    comm: &RowSisCommitment,
    m_i64: &[i64],
    u_row: &[Fp],
    u_col: &[Ext5],
    t: &mut Transcript,
) -> Result<(Ext5, BinaryRowSisProof), RowSisError> {
    if u_row.len() != comm.rows || u_col.len() != comm.cols {
        return Err(RowSisError::Shape);
    }
    comm.bind_to_transcript(t);
    t.absorb_fp(b"rowsis/u_row", u_row);
    t.absorb_ext(b"rowsis/u_col", u_col);
    let (eval, eval_opening) = fold_i64_matrix(comm.rows, comm.cols, m_i64, u_row, u_col);
    t.absorb_ext(b"rowsis/eval", &[eval]);

    let log_cols = comm.cols.trailing_zeros() as usize;
    let log_rows = comm.rows.trailing_zeros() as usize;
    let z = t.challenge_exts(log_cols + log_rows);
    let eq_z = eq_table(&z);
    let m_ext: Vec<Ext5> = m_i64.iter().map(|&x| Ext5::from_base(i64_to_fp(x))).collect();
    let m_m1: Vec<Ext5> = m_ext.iter().map(|&x| x - Ext5::ONE).collect();
    let (bool_rounds, rho, _) = prove_product(t, vec![eq_z, m_ext, m_m1]);

    let eq_col = eq_table(&rho[..log_cols]);
    let eq_row = eq_table(&rho[log_cols..]);
    let mut coords: [Vec<Fp>; 5] = std::array::from_fn(|_| vec![Fp::ZERO; comm.rows]);
    for (r, er) in eq_row.iter().enumerate() {
        for k in 0..5 {
            coords[k][r] = er.0[k];
        }
    }
    let mut bool_coord_evals = [Ext5::ZERO; 5];
    for k in 0..5 {
        let mut vk = Ext5::ZERO;
        for r in 0..comm.rows {
            let ck = coords[k][r];
            if ck == Fp::ZERO {
                continue;
            }
            let mut row_dot = Ext5::ZERO;
            let row_slice = &m_i64[r * comm.cols..(r + 1) * comm.cols];
            for j in 0..comm.cols {
                if row_slice[j] != 0 {
                    row_dot += eq_col[j].mul_base(i64_to_fp(row_slice[j]));
                }
            }
            vk += row_dot.mul_base(ck);
        }
        bool_coord_evals[k] = vk;
    }
    t.absorb_ext(b"rowsis/bool_coords", &bool_coord_evals);
    let gammas: [Fp; 5] = std::array::from_fn(|_| t.challenge_fp());
    let mut u_bool = vec![Fp::ZERO; comm.rows];
    for r in 0..comm.rows {
        for k in 0..5 {
            u_bool[r] += gammas[k] * coords[k][r];
        }
    }
    let (_, bool_opening) = fold_i64_matrix(comm.rows, comm.cols, m_i64, &u_bool, &eq_col);
    Ok((
        eval,
        BinaryRowSisProof {
            eval_opening,
            bool_rounds,
            bool_coord_evals,
            bool_opening,
        },
    ))
}

/// Verify both the linear Row-SIS evaluation opening AND the paired `{0, 1}` booleanity zerocheck.
pub fn verify_binary_opening(
    key: &RowSisKey,
    comm: &RowSisCommitment,
    u_row: &[Fp],
    u_col: &[Ext5],
    claimed_eval: Ext5,
    proof: &BinaryRowSisProof,
    t: &mut Transcript,
) -> Result<(), RowSisError> {
    if !comm.is_binary || !comm.rows.is_power_of_two() || !comm.cols.is_power_of_two() {
        return Err(RowSisError::Shape);
    }
    comm.bind_to_transcript(t);
    t.absorb_fp(b"rowsis/u_row", u_row);
    t.absorb_ext(b"rowsis/u_col", u_col);
    verify_opening_core(key, comm, u_row, u_col, claimed_eval, &proof.eval_opening)?;
    t.absorb_ext(b"rowsis/eval", &[claimed_eval]);

    let log_cols = comm.cols.trailing_zeros() as usize;
    let log_rows = comm.rows.trailing_zeros() as usize;
    let vars = log_cols + log_rows;
    let z = t.challenge_exts(vars);
    let (rho, fin) = verify_product(t, Ext5::ZERO, &proof.bool_rounds, vars, 3).ok_or(RowSisError::Booleanity)?;
    let mut bool_eval = Ext5::ZERO;
    for k in 0..5 {
        bool_eval += ext5_basis_mul(k, proof.bool_coord_evals[k]);
    }
    if fin != eq_eval(&z, &rho) * bool_eval * (bool_eval - Ext5::ONE) {
        return Err(RowSisError::Booleanity);
    }
    t.absorb_ext(b"rowsis/bool_coords", &proof.bool_coord_evals);
    let gammas: [Fp; 5] = std::array::from_fn(|_| t.challenge_fp());
    let eq_col = eq_table(&rho[..log_cols]);
    let eq_row = eq_table(&rho[log_cols..]);
    let mut u_bool = vec![Fp::ZERO; comm.rows];
    for (r, er) in eq_row.iter().enumerate() {
        for k in 0..5 {
            u_bool[r] += gammas[k] * er.0[k];
        }
    }
    let combined_eval: Ext5 = (0..5).map(|k| proof.bool_coord_evals[k].mul_base(gammas[k])).sum();
    verify_opening_core(key, comm, &u_bool, &eq_col, combined_eval, &proof.bool_opening)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn shout_one_hot_pay_per_bit_commits_with_zero_multiplications() {
        // Simulate Shout(d = 4, B = 16) over N = 64 queries:
        // Total binary cells = 4 * 16 * 64 = 4,096 (`rows = 64, cols = 64`),
        // of which ONLY `4 * 64 = 256` entries are `1` and `3,840` are `0`!
        let (rows, cols) = (64, 64);
        let key = RowSisKey::from_seed([7u8; 32], cols);
        let mut rng = SplitMix64::new(42);
        let mut matrix = vec![0u8; rows * cols];
        for r in 0..rows {
            for chunk in 0..4 {
                let nibble = (rng.next_u64() & 15) as usize;
                matrix[r * cols + chunk * 16 + nibble] = 1;
            }
        }
        let (comm, stats) = commit_binary(&key, rows, cols, &matrix).unwrap();
        assert_eq!(stats.field_multiplications, 0);
        assert_eq!(stats.column_additions, 4 * rows);
        assert_eq!(stats.skipped_zeros, rows * cols - 4 * rows);

        let u_row: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();
        let (eval, proof) = prove_binary_opening(&comm, &matrix, &u_row, &u_col, &mut Transcript::new(b"test")).unwrap();
        verify_binary_opening(&key, &comm, &u_row, &u_col, eval, &proof, &mut Transcript::new(b"test")).unwrap();
    }

    #[test]
    fn booleanity_zerocheck_catches_small_non_binary_integers_that_pass_norm_bound() {
        let (rows, cols) = (8, 8);
        let key = RowSisKey::from_seed([9u8; 32], cols);
        // Malicious small-integer matrix containing `-1` and `2`: its folded norm `<= 2 * 8 * 2^15 << 2^25`
        // passes `verify_opening_core`'s norm bound, so ONLY the paired booleanity zerocheck catches it!
        let mut bad_i64 = vec![0i64; rows * cols];
        bad_i64[0] = 2;
        bad_i64[1] = -1;
        let mut t_img = vec![Fp::ZERO; KAPPA * rows];
        for r in 0..rows {
            for j in 0..cols {
                let v = bad_i64[r * cols + j];
                if v != 0 {
                    let c = i64_to_fp(v);
                    for (dst, &a) in t_img[r * KAPPA..(r + 1) * KAPPA].iter_mut().zip(key.col(j)) {
                        *dst += a * c;
                    }
                }
            }
        }
        let comm = RowSisCommitment { rows, cols, is_binary: true, limbs: vec![t_img] };
        let mut rng = SplitMix64::new(99);
        let u_row: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();
        let (eval, proof) = prove_binary_from_i64(&comm, &bad_i64, &u_row, &u_col, &mut Transcript::new(b"cheat")).unwrap();
        // Raw Ajtai opening alone passes (since `|-1|, |2|` are tiny integers!):
        assert!(verify_opening_core(&key, &comm, &u_row, &u_col, eval, &proof.eval_opening).is_ok());
        // Paired booleanity verifier rejects deterministically!
        let res = verify_binary_opening(&key, &comm, &u_row, &u_col, eval, &proof, &mut Transcript::new(b"cheat"));
        assert_eq!(res, Err(RowSisError::Booleanity));
    }

    #[test]
    fn general_fp61_four_digit_signed_base16_roundtrips_without_wraparound() {
        let (rows, cols) = (32, 32);
        let key = RowSisKey::from_seed([13u8; 32], cols);
        let mut rng = SplitMix64::new(1234);
        let matrix: Vec<Fp> = (0..rows * cols).map(|_| rng.fp()).collect();
        let (comm, state) = commit_fp(&key, rows, cols, &matrix).unwrap();
        let u_row: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();
        let (eval, mut opening) = open_fp(&comm, &state, &u_row, &u_col).unwrap();
        verify_opening_core(&key, &comm, &u_row, &u_col, eval, &opening).unwrap();

        // Check direct multilinear inner product `<M * u_col, u_row>`:
        let mut expected = Ext5::ZERO;
        for r in 0..rows {
            let mut row_dot = Ext5::ZERO;
            for j in 0..cols {
                row_dot += u_col[j].mul_base(matrix[r * cols + j]);
            }
            expected += row_dot.mul_base(u_row[r]);
        }
        assert_eq!(eval, expected);

        // Norm-overflow tampering is rejected before linear binding:
        opening.folded[0][0][0] = (GENERAL_NORM_BOUND + 1) as i64;
        assert!(matches!(
            verify_opening_core(&key, &comm, &u_row, &u_col, eval, &opening),
            Err(RowSisError::NormOverflow { .. })
        ));
    }
}
