//! Pay-Per-Bit Transpose-Dual `Row-SIS` Commitment over `Fp61` (`p = 2^61 - 2^54 + 1`).
//!
//! ### Why Transpose-Dual `Row-SIS` Breaks the Reed-Solomon `WHIR` Bit-Pricing Bottleneck
//! Under Reed-Solomon `WHIR`, committing `d * B * N` binary `{0, 1}` indicator cells (`Shout`)
//! encodes every `{0, 1}` entry into a full 61-bit codeword symbol, costing `O(d B N log(dBN))`
//! field multiplications.
//!
//! `RowSisCommit` commits an `n x m` witness matrix `M` (`n <= MAX_ROWS = 2^16`) against a
//! PRG-seeded SIS matrix `A in F_{p61}^{kappa x m}` as the transpose-dual image:
//!
//! ```text
//! T = A * M^T  mod p61   in F_{p61}^{kappa x n}
//! ```
//!
//! with `kappa = KAPPA = 768` on the binary path and `kappa = general_kappa(n)` (`768..=1152`,
//! growing with `ceil(log2 n)`) on the general path.
//!
//! 1. **Pay-Per-Bit Binary Fast-Path (`commit_binary`)**:
//!    For `{0, 1}` columns (`Shout(d, B)` one-hot indicators, DFA transition selectors, `Flock`
//!    `chi`-AND bits):
//!    * `0` entries are skipped (`0` ops);
//!    * `1` entries perform pure `Fp` addition `T[:, r] += A[:, j]` (`0` multiplications).
//!
//!    For `Shout(d, B)` with `N` queries, only `d * N` cells are `1` regardless of `B`, so
//!    commitment work is `d * N * KAPPA` additions and zero multiplications.
//!
//! 2. **General `Fp61` Signed Base-`2^8` Decomposition (`commit_fp`, `RADIX_DIGITS = 8`)**:
//!    Centers `v in F_{p61}` into `[-(p-1)/2, (p-1)/2]` (`|v| < 2^60`) and decomposes it into
//!    `8` balanced digits `d_l in [-127, 128]` with `v = sum_l d_l 2^{8l}` over `Z`
//!    (`8` digits suffice: after `7` digits the carry is `<= 2^60 / 2^56 + 1 = 17 <= 128`).
//!    At open time the row vector `u in F_{p61}^n` is decomposed the same way into `8` digit
//!    vectors `u_b in [-127, 128]^n` and the prover sends `w_{l,b} = M_l^T u_b in Z^m`.
//!
//! 3. **Norm bound enforced by the verifier** (`DIGIT_BOUND = 2^7`, `n = rows`):
//!
//!    ```text
//!    binary  (|M[r,j]| <= 1):        |w_b[j]|     <= n * 2^7          (<= 2^23 at n = 2^16)
//!    general (|M_l[r,j]| <= 2^7):    |w_{l,b}[j]| <= n * 2^7 * 2^7    (<= 2^30 at n = 2^16)
//!    ```
//!
//!    The bound depends only on `n` and the digit sizes; the row vector enters only through its
//!    digits, so the bound holds for every `u in F_{p61}^n` (caller point or Fiat-Shamir output).
//!    `binary_norm_bound(n)` / `general_norm_bound(n)` are what `verify_opening_core` checks.
//!
//!    No wrap-around mod `p61`: each `w` entry is a 4-byte `i32` on the wire; the verifier rejects
//!    `|w| > beta` before reducing. With `beta <= 2^30`:
//!    * the honest integer sum `M_l^T u_b` stays in `[-beta, beta]`, so its residue equals the
//!      mod-`p` product and `A w == T_l u_b (mod p)` holds exactly;
//!    * reduction is injective on `[-beta, beta]` (`2 beta <= 2^31 < p`), so two accepted
//!      openings `w != w'` of the same `T_l u_b` give `z = w - w' != 0 (mod p)` with
//!      `A z == 0 (mod p)` and `||z||_inf <= 2 beta`: a SIS solution.
//!
//!    The claimed evaluation is recomputed as
//!    `sum_{l,b} 2^{8(l+b)} <w_{l,b}, u_col> == sum_{r,j} M[r,j] u[r] u_col[j] (mod p)`,
//!    using `sum_b 2^{8b} u_b = centered(u)` and `sum_l 2^{8l} M_l = centered(M)`.
//!
//! 4. **SIS hardness of the binding** (`SIS_{n = kappa, q = p61, m = cols, beta_inf = 2 beta}`).
//!    Model: BKZ-`b` in a sub-lattice of dimension `kappa < d <= m` finds a vector of length
//!    `delta_b^d q^{kappa/d}`; the attack is counted as successful once that length is `< q` and
//!    `<= beta_inf * sqrt(d)` (an `l2` relaxation that favours the attacker); cost is core-SVP
//!    `0.292 b` classical / `0.265 b` quantum. Figures below take `cols` unbounded (the optimal
//!    `d` stays below `4000`), so they hold for every `cols`.
//!
//!    | path    | `ceil(log2 rows)` | `beta_inf` | `kappa` | `b`  | classical | quantum |
//!    |---------|-------------------|------------|---------|------|-----------|---------|
//!    | binary  | `<= 16`           | `<= 2^24`  | 768     | 524  | 153.0     | 138.9   |
//!    | general | `9`               | `2^24`     | 768     | 524  | 153.0     | 138.9   |
//!    | general | `10`              | `2^25`     | 832     | 533  | 155.6     | 141.2   |
//!    | general | `11`              | `2^26`     | 832     | 488  | 142.5     | 129.3   |
//!    | general | `12`              | `2^27`     | 896     | 495  | 144.5     | 131.2   |
//!    | general | `13`              | `2^28`     | 960     | 500  | 146.0     | 132.5   |
//!    | general | `14`              | `2^29`     | 1024    | 504  | 147.2     | 133.6   |
//!    | general | `15`              | `2^30`     | 1088    | 506  | 147.8     | 134.1   |
//!    | general | `16`              | `2^31`     | 1152    | 507  | 148.0     | 134.4   |
//!
//!    Rows below `2^9` have a smaller bound at `kappa = 768` and therefore more margin. Every
//!    shape `RowSisShape::for_log_n` produces is at `>= 128` bits quantum on both paths. With
//!    `kappa = 768` the general path would fall to `106.5` bits at `rows = 2^12` and `76.3` at
//!    `rows = 2^16`; `GENERAL_KAPPA` is the table that prevents this.
//!
//! 5. **Shape and asymptotic cost** (`RowSisShape::for_log_n`): `rows = 2^{min(floor(log_n / 2), 16)}`,
//!    `cols = N / rows`. Per `(limb, challenge digit)` pair the verifier does `kappa * cols`
//!    (`A w`) plus `kappa * rows` (`T_l u_b`) multiplications, so verifier work and commitment
//!    size are `O(kappa * sqrt(N))` with `kappa <= 1152` for `N <= 2^32`. `RowSisCommit` is an inner Ajtai tier: the
//!    opening sends `O(cols)` integers per pair, and compressing it below `O(sqrt(N))` needs an
//!    outer `LaBRADOR`/`Akita` norm-and-dot-product compressor. It is binding, not hiding.
//!
//! 6. **Mandatory Booleanity Pairing on `{0, 1}` Columns**:
//!    The infinity norm binds integer shortness, not `{0, 1}` booleanity; `prove_binary_opening`
//!    / `verify_binary_opening` pair the Row-SIS opening with a degree-3 booleanity zerocheck
//!    `sum_x eq(z, x) b(x)(b(x) - 1) = 0`.
//!
//! 7. **Fiat-Shamir schedule**: the key (`kappa`, `RADIX_DIGITS`, `cols`, `seed`), the
//!    commitment, the evaluation point, the claimed evaluation and the folded vectors of the
//!    evaluation opening are absorbed before the zerocheck point `z`; the zerocheck rounds and
//!    coordinate claims before the batching scalars; the folded vectors of the booleanity
//!    opening before returning, so challenges a caller draws afterwards depend on them.

use dsig_field::poly::{eq_eval, eq_table, fold_into};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript, par};

use dsig_field::sumcheck::{DEFAULT_ROUND_LABEL, verify_rounds};

/// SIS output rows of the binary path, and the floor of the general path (`768` `Fp61`
/// elements per column image).
pub const KAPPA: usize = 768;

/// General-path SIS output rows indexed by `ceil(log2(rows))` (`0..=16`): the smallest multiple
/// of `64` (at least `KAPPA`) for which the module-doc estimator gives `>= 128` bits quantum at
/// `2 * general_norm_bound(2^i)` with unbounded `cols`. At `i = 16`, `1088` gives `b = 469`
/// (`124.3` bits) and `1152` gives `b = 507` (`134.4` bits).
pub const GENERAL_KAPPA: [usize; 17] =
    [768, 768, 768, 768, 768, 768, 768, 768, 768, 768, 832, 832, 896, 960, 1024, 1088, 1152];

/// SIS output rows a general `Fp61` commitment with `rows` rows must use.
pub const fn general_kappa(rows: usize) -> usize {
    GENERAL_KAPPA[rows.next_power_of_two().trailing_zeros() as usize]
}

/// SIS output rows a commitment of the given kind and row count must use.
pub const fn required_kappa(rows: usize, is_binary: bool) -> usize {
    if is_binary { KAPPA } else { general_kappa(rows) }
}

/// Maximum row dimension `n` (`rows = 2^{floor(log_n / 2)}` is capped here).
pub const MAX_ROWS: usize = 1 << 16;

/// Number of balanced base-`2^8` digits for general `Fp61` elements (`8 * 8 = 64 > 61`).
pub const RADIX_DIGITS: usize = 8;

/// Digit radix `2^8`.
const RADIX_BITS: u32 = 8;

/// Largest absolute value of a balanced base-`2^8` digit (digits lie in `[-127, 128]`).
pub const DIGIT_BOUND: i64 = 1 << (RADIX_BITS - 1);

/// Infinity-norm bound on folded binary witnesses with `rows` rows: `rows * 2^7`.
pub const fn binary_norm_bound(rows: usize) -> u64 {
    (rows as u64) * (DIGIT_BOUND as u64)
}

/// Infinity-norm bound on folded general witnesses with `rows` rows: `rows * 2^7 * 2^7`.
pub const fn general_norm_bound(rows: usize) -> u64 {
    (rows as u64) * (DIGIT_BOUND as u64) * (DIGIT_BOUND as u64)
}

/// `binary_norm_bound(MAX_ROWS) = 2^23`.
pub const BINARY_NORM_BOUND: u64 = binary_norm_bound(MAX_ROWS);

/// `general_norm_bound(MAX_ROWS) = 2^30`.
pub const GENERAL_NORM_BOUND: u64 = general_norm_bound(MAX_ROWS);

// Injective reduction on `[-beta, beta]` and nonzero SIS differences need `2 beta < p`.
const _: () = assert!(2 * GENERAL_NORM_BOUND < dsig_field::fp::P);
const _: () = assert!(BINARY_NORM_BOUND <= GENERAL_NORM_BOUND);

/// Balanced `rows x cols` shape for `N = 2^log_n` cells: `rows = 2^{min(floor(log_n / 2), 16)}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowSisShape {
    pub rows: usize,
    pub cols: usize,
}

impl RowSisShape {
    pub fn for_log_n(log_n: usize) -> Self {
        let log_rows = (log_n / 2).min(MAX_ROWS.trailing_zeros() as usize);
        Self { rows: 1 << log_rows, cols: 1 << (log_n - log_rows) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowSisError {
    /// Invalid dimensions (`rows == 0`, `rows > MAX_ROWS`, or mismatched lengths).
    Shape,
    /// Binary commit called with a value outside `{0, 1}`.
    NotBinary,
    /// Folded witness exceeds the no-wraparound infinity-norm bound.
    NormOverflow { limb: usize, chal_digit: usize, observed: u64, limit: u64 },
    /// Linear Row-SIS check `A * w_{l,b} == T_l * u_b (mod p61)` failed.
    LinearBinding { limb: usize, chal_digit: usize },
    /// Multilinear evaluation mismatch against folded columns.
    EvalMismatch,
    /// Paired `{0, 1}` booleanity sumcheck failed.
    Booleanity,
}

/// Deterministic PRG-expanded SIS matrix `A in F_{p61}^{kappa x cols}` stored column-major
/// (`col_j` is contiguous `a_cols[j * kappa .. (j + 1) * kappa]`) so `T[:, r] += A[:, j]` is a
/// single sequential vector addition.
#[derive(Clone, Debug)]
pub struct RowSisKey {
    pub seed: [u8; 32],
    pub kappa: usize,
    pub cols: usize,
    pub a_cols: Vec<Fp>,
}

impl RowSisKey {
    /// Key with `kappa = KAPPA`, for binary commitments (and general ones with `rows <= 2^9`).
    pub fn from_seed(seed: [u8; 32], cols: usize) -> Self {
        Self::with_kappa(seed, KAPPA, cols)
    }

    /// Key with `kappa = general_kappa(rows)`, for general `Fp61` commitments with `rows` rows.
    pub fn for_fp(seed: [u8; 32], rows: usize, cols: usize) -> Self {
        Self::with_kappa(seed, general_kappa(rows), cols)
    }

    pub fn with_kappa(seed: [u8; 32], kappa: usize, cols: usize) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let a_cols = (0..kappa * cols).map(|_| rng.fp()).collect();
        Self { seed, kappa, cols, a_cols }
    }

    #[inline]
    pub fn col(&self, j: usize) -> &[Fp] {
        &self.a_cols[j * self.kappa..(j + 1) * self.kappa]
    }

    /// Absorb the public parameters `(kappa, RADIX_DIGITS, cols, seed)`.
    pub fn bind_to_transcript(&self, t: &mut Transcript) {
        let mut buf = Vec::with_capacity(56);
        buf.extend_from_slice(&(self.kappa as u64).to_le_bytes());
        buf.extend_from_slice(&(RADIX_DIGITS as u64).to_le_bytes());
        buf.extend_from_slice(&(self.cols as u64).to_le_bytes());
        buf.extend_from_slice(&self.seed);
        t.absorb(b"rowsis/key", &buf);
    }

    /// Compute `A * w mod p61` (`w` has length `self.cols`) returning a `kappa`-vector: one `i128`
    /// lane per output and one reduction per output (`|w_j a_j| < 2^31 * 2^61 = 2^92`, and the
    /// key holds `kappa * cols < 2^35` elements, so `|sum| < 2^127`).
    pub fn mul_vec_i32(&self, w: &[i32]) -> Vec<Fp> {
        assert_eq!(w.len(), self.cols);
        debug_assert!(self.cols < 1 << 35);
        let mut acc = vec![0i128; self.kappa];
        for (j, &wj) in w.iter().enumerate() {
            saxpy_i128(&mut acc, wj as i64, self.col(j));
        }
        acc.into_iter().map(fp_from_i128).collect()
    }
}

/// `acc += c * col` over `i128` lanes (no reduction).
#[inline(always)]
fn saxpy_i128(acc: &mut [i128], c: i64, col: &[Fp]) {
    let c = c as i128;
    for (a, &x) in acc.iter_mut().zip(col) {
        *a += c * x.value() as i128;
    }
}

/// Residue of an `i128` with `|x| < 2^127` (one `reduce128`).
#[inline(always)]
fn fp_from_i128(x: i128) -> Fp {
    let m = Fp::from_u128(x.unsigned_abs());
    if x < 0 { -m } else { m }
}

/// Residue of `x` mod `p61` (defined for every `i64`, including `i64::MIN`).
#[inline]
pub fn i64_to_fp(x: i64) -> Fp {
    let mag = Fp::new(x.unsigned_abs());
    if x >= 0 { mag } else { Fp::ZERO - mag }
}

/// Center `v in F_{p61}` into `[-(p-1)/2, (p-1)/2] subset (-2^60, 2^60)`.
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

/// Balanced base-`2^8` decomposition of `v in F_{p61}` into `8` digits in `[-127, 128]`
/// (`cur & 255` is `rem_euclid(256)` in two's complement).
pub fn decompose_base256_signed(v: Fp) -> [i16; RADIX_DIGITS] {
    let mut cur = fp_to_centered_i64(v);
    let mut digits = [0i16; RADIX_DIGITS];
    for d in &mut digits {
        let mut rem = cur & ((1 << RADIX_BITS) - 1);
        if rem > DIGIT_BOUND {
            rem -= 1 << RADIX_BITS;
        }
        *d = rem as i16;
        cur = (cur - rem) >> RADIX_BITS;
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
    /// `limbs[l]` has length `kappa * rows` (row-major by `r`: `T_l[:, r]` is `limbs[l][r * kappa..(r + 1) * kappa]`),
    /// with `kappa = required_kappa(rows, is_binary)`.
    pub limbs: Vec<Vec<Fp>>,
}

impl RowSisCommitment {
    pub fn size_bytes(&self) -> usize {
        16 + self.limbs.iter().map(|v| v.len() * Fp::BYTES).sum::<usize>()
    }

    pub fn bind_to_transcript(&self, t: &mut Transcript) {
        let mut hdr = b"dsig-hypergraph/row-sis/v2".to_vec();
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
/// * `1` entries perform pure vector addition `T[:, r] += A[:, j]` (`0` multiplications).
pub fn commit_binary(
    key: &RowSisKey,
    rows: usize,
    cols: usize,
    matrix: &[u8],
) -> Result<(RowSisCommitment, RowSisCommitStats), RowSisError> {
    if rows == 0 || rows > MAX_ROWS || cols != key.cols || key.kappa != KAPPA || matrix.len() != rows * cols {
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
    /// `digits[l]` (`l in 0..RADIX_DIGITS`) holds `rows * cols` signed digits in `[-127, 128]`.
    pub digits: [Vec<i16>; RADIX_DIGITS],
}

/// Commit a general `Fp61` witness matrix (`rows * cols` row-major) via 8-digit signed base-`2^8` Row-SIS.
///
/// Rows are independent: each worker keeps one `i128` lane per `(digit, output)` and reduces
/// once per output (`|d a| <= 2^7 * 2^61`, so `|sum| <= cols * 2^68 < 2^127` for any `cols`
/// whose `kappa * cols` key fits in memory).
pub fn commit_fp(
    key: &RowSisKey,
    rows: usize,
    cols: usize,
    matrix: &[Fp],
) -> Result<(RowSisCommitment, RowSisFpState), RowSisError> {
    if rows == 0 || rows > MAX_ROWS || cols != key.cols || matrix.len() != rows * cols {
        return Err(RowSisError::Shape);
    }
    let kappa = general_kappa(rows);
    if key.kappa != kappa {
        return Err(RowSisError::Shape);
    }
    debug_assert!(cols < 1 << 59);
    let per_row: Vec<(Vec<i16>, Vec<Fp>)> = par::map_range(rows, 1, |r| {
        let mut row_digits = vec![0i16; RADIX_DIGITS * cols];
        let mut acc = vec![0i128; RADIX_DIGITS * kappa];
        for j in 0..cols {
            let ds = decompose_base256_signed(matrix[r * cols + j]);
            let col = key.col(j);
            for (l, &d) in ds.iter().enumerate() {
                row_digits[l * cols + j] = d;
                saxpy_i128(&mut acc[l * kappa..(l + 1) * kappa], d as i64, col);
            }
        }
        (row_digits, acc.into_iter().map(fp_from_i128).collect())
    });
    let mut digits: [Vec<i16>; RADIX_DIGITS] = std::array::from_fn(|_| Vec::with_capacity(rows * cols));
    let mut limbs: Vec<Vec<Fp>> = (0..RADIX_DIGITS).map(|_| Vec::with_capacity(kappa * rows)).collect();
    for (row_digits, t_row) in &per_row {
        for l in 0..RADIX_DIGITS {
            digits[l].extend_from_slice(&row_digits[l * cols..(l + 1) * cols]);
            limbs[l].extend_from_slice(&t_row[l * kappa..(l + 1) * kappa]);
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

/// Inner-Ajtai Row-SIS opening: the folded signed integer vectors `w_{l,b} = M_l^T u_b`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowSisOpening {
    /// `folded[l][b]` (`l` in `0..num_limbs`, `b` in `0..RADIX_DIGITS`) has length `cols`.
    pub folded: Vec<[Vec<i32>; RADIX_DIGITS]>,
}

impl RowSisOpening {
    /// Raw byte size (4 bytes per signed entry: `|w| <= GENERAL_NORM_BOUND = 2^30`).
    pub fn size_bytes(&self) -> usize {
        self.folded
            .iter()
            .map(|arr| arr.iter().map(|w| w.len() * 4).sum::<usize>())
            .sum()
    }

    /// Absorb every folded vector (as little-endian `i32`s, exactly the bytes [`Self::size_bytes`]
    /// charges, one framed message per `(l, b)`).
    pub fn bind_to_transcript(&self, t: &mut Transcript) {
        t.absorb(b"rowsis/folded/limbs", &(self.folded.len() as u64).to_le_bytes());
        let mut buf = Vec::new();
        for arr in &self.folded {
            for w in arr {
                buf.clear();
                for &x in w {
                    buf.extend_from_slice(&x.to_le_bytes());
                }
                t.absorb(b"rowsis/folded", &buf);
            }
        }
    }
}

/// Decompose a row vector `u_row in F_{p61}^rows` into `8` signed base-`2^8` digit vectors.
fn decompose_row_challenge(u_row: &[Fp]) -> [Vec<i16>; RADIX_DIGITS] {
    let rows = u_row.len();
    let mut out: [Vec<i16>; RADIX_DIGITS] = std::array::from_fn(|_| vec![0i16; rows]);
    for (r, &u) in u_row.iter().enumerate() {
        let ds = decompose_base256_signed(u);
        for b in 0..RADIX_DIGITS {
            out[b][r] = ds[b];
        }
    }
    out
}

/// Compute `T_l * u_b mod p61` (`kappa` elements) where `t_limb` has length `kappa * rows`:
/// `i128` lanes, one reduction per output (`|u t| < 2^7 * 2^61`, `rows <= 2^16`).
fn fold_commitment_limb(t_limb: &[Fp], kappa: usize, rows: usize, u_b: &[i16]) -> Vec<Fp> {
    let mut acc = vec![0i128; kappa];
    for (r, &ur) in u_b.iter().enumerate().take(rows) {
        saxpy_i128(&mut acc, ur as i64, &t_limb[r * kappa..(r + 1) * kappa]);
    }
    acc.into_iter().map(fp_from_i128).collect()
}

/// `<w, u_col>` for an integer vector `w` (`|w| < 2^31 < p`).
fn dot_col_i32(w: &[i32], u_col: &[Ext5]) -> Ext5 {
    w.iter().zip(u_col).map(|(&wj, &cj)| cj.mul_base(i64_to_fp(wj as i64))).sum()
}

/// Fold one digit matrix `m` (`rows * cols`, row-major, small integer entries) against the digits
/// of `u_row`, returning `[M^T u_b]_b` and `sum_b 2^{8b} <M^T u_b, u_col>`. `Err` if a folded
/// entry leaves the `i32` wire range (only possible for a state with oversized digits).
fn fold_digit_matrix<T: Copy + Into<i64>>(
    rows: usize,
    cols: usize,
    m: &[T],
    u_digits: &[Vec<i16>; RADIX_DIGITS],
    u_col: &[Ext5],
) -> Result<([Vec<i32>; RADIX_DIGITS], Ext5), RowSisError> {
    let radix = Fp::new(1 << RADIX_BITS);
    let mut pow_b = Fp::ONE;
    let mut eval = Ext5::ZERO;
    let mut wide = vec![0i64; cols];
    let mut out: [Vec<i32>; RADIX_DIGITS] = std::array::from_fn(|_| Vec::new());
    for (b, ub) in u_digits.iter().enumerate() {
        wide.fill(0);
        for (r, &ur) in ub.iter().enumerate().take(rows) {
            let ur = ur as i64;
            for (wj, &mj) in wide.iter_mut().zip(&m[r * cols..(r + 1) * cols]) {
                *wj += mj.into() * ur;
            }
        }
        let w: Vec<i32> = wide.iter().map(|&x| i32::try_from(x)).collect::<Result<_, _>>().map_err(|_| {
            let observed = wide.iter().map(|x| x.unsigned_abs()).max().unwrap_or(0);
            RowSisError::NormOverflow { limb: 0, chal_digit: b, observed, limit: i32::MAX as u64 }
        })?;
        eval += dot_col_i32(&w, u_col).mul_base(pow_b);
        pow_b *= radix;
        out[b] = w;
    }
    Ok((out, eval))
}

/// Prove evaluation `<M * u_col, u_row>` of a general `Fp61` `rows x cols` matrix
/// (base-field row vector `u_row`, extension column vector `u_col`). No transcript: see
/// `prove_fp_opening` for the Fiat-Shamir-bound version.
pub fn open_fp(
    comm: &RowSisCommitment,
    state: &RowSisFpState,
    u_row: &[Fp],
    u_col: &[Ext5],
) -> Result<(Ext5, RowSisOpening), RowSisError> {
    if comm.is_binary
        || u_row.len() != comm.rows
        || u_col.len() != comm.cols
        || state.rows != comm.rows
        || state.cols != comm.cols
        || state.digits.iter().any(|d| d.len() != comm.rows * comm.cols)
    {
        return Err(RowSisError::Shape);
    }
    let u_digits = decompose_row_challenge(u_row);
    let radix_l = Fp::new(1 << RADIX_BITS);
    let mut folded = Vec::with_capacity(RADIX_DIGITS);
    let mut eval = Ext5::ZERO;
    let mut pow_l = Fp::ONE;
    for (l, m_l) in state.digits.iter().enumerate() {
        let (limb_vecs, e) = fold_digit_matrix(comm.rows, comm.cols, m_l, &u_digits, u_col).map_err(|e| match e {
            RowSisError::NormOverflow { chal_digit, observed, limit, .. } => {
                RowSisError::NormOverflow { limb: l, chal_digit, observed, limit }
            }
            other => other,
        })?;
        eval += e.mul_base(pow_l);
        folded.push(limb_vecs);
        pow_l *= radix_l;
    }
    Ok((eval, RowSisOpening { folded }))
}

/// Verify an opening (`open_fp` or the binary core) against `key` and `comm`: shape (including
/// `key.kappa == required_kappa(rows, is_binary)`), the per-entry norm bound `general_norm_bound(rows)` / `binary_norm_bound(rows)`, the linear
/// checks `A w_{l,b} == T_l u_b`, and the recomputed evaluation.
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
        || key.kappa != required_kappa(comm.rows, comm.is_binary)
        || key.a_cols.len() != key.kappa * key.cols
        || comm.limbs.len() != expected_limbs
        || comm.limbs.iter().any(|t| t.len() != key.kappa * comm.rows)
        || opening.folded.len() != expected_limbs
        || u_row.len() != comm.rows
        || u_col.len() != comm.cols
    {
        return Err(RowSisError::Shape);
    }
    let norm_limit = if comm.is_binary { binary_norm_bound(comm.rows) } else { general_norm_bound(comm.rows) };
    let u_digits = decompose_row_challenge(u_row);
    let radix = Fp::new(1 << RADIX_BITS);
    let mut pow_l = Fp::ONE;
    let mut recomputed = Ext5::ZERO;
    for l in 0..expected_limbs {
        let mut pow_lb = pow_l;
        for b in 0..RADIX_DIGITS {
            let w = &opening.folded[l][b];
            if w.len() != comm.cols {
                return Err(RowSisError::Shape);
            }
            let max_abs = w.iter().map(|&x| x.unsigned_abs() as u64).max().unwrap_or(0);
            if max_abs > norm_limit {
                return Err(RowSisError::NormOverflow {
                    limb: l,
                    chal_digit: b,
                    observed: max_abs,
                    limit: norm_limit,
                });
            }
            let lhs = key.mul_vec_i32(w);
            let rhs = fold_commitment_limb(&comm.limbs[l], key.kappa, comm.rows, &u_digits[b]);
            if lhs != rhs {
                return Err(RowSisError::LinearBinding { limb: l, chal_digit: b });
            }
            recomputed += dot_col_i32(w, u_col).mul_base(pow_lb);
            pow_lb *= radix;
        }
        pow_l *= radix;
    }
    if recomputed != claimed_eval {
        return Err(RowSisError::EvalMismatch);
    }
    Ok(())
}

fn absorb_statement(key: &RowSisKey, comm: &RowSisCommitment, u_row: &[Fp], u_col: &[Ext5], eval: Ext5, t: &mut Transcript) {
    key.bind_to_transcript(t);
    comm.bind_to_transcript(t);
    t.absorb_fp(b"rowsis/u_row", u_row);
    t.absorb_ext(b"rowsis/u_col", u_col);
    t.absorb_ext(b"rowsis/eval", &[eval]);
}

/// `open_fp` with the key, commitment, point, claimed evaluation and folded vectors absorbed
/// into `t`, so challenges drawn from `t` afterwards depend on all of them.
pub fn prove_fp_opening(
    key: &RowSisKey,
    comm: &RowSisCommitment,
    state: &RowSisFpState,
    u_row: &[Fp],
    u_col: &[Ext5],
    t: &mut Transcript,
) -> Result<(Ext5, RowSisOpening), RowSisError> {
    let (eval, opening) = open_fp(comm, state, u_row, u_col)?;
    absorb_statement(key, comm, u_row, u_col, eval, t);
    opening.bind_to_transcript(t);
    Ok((eval, opening))
}

/// Verifier for `prove_fp_opening` (same absorption schedule).
pub fn verify_fp_opening(
    key: &RowSisKey,
    comm: &RowSisCommitment,
    u_row: &[Fp],
    u_col: &[Ext5],
    claimed_eval: Ext5,
    opening: &RowSisOpening,
    t: &mut Transcript,
) -> Result<(), RowSisError> {
    if comm.is_binary {
        return Err(RowSisError::Shape);
    }
    verify_opening_core(key, comm, u_row, u_col, claimed_eval, opening)?;
    absorb_statement(key, comm, u_row, u_col, claimed_eval, t);
    opening.bind_to_transcript(t);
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

fn fold_small_matrix<T: Copy + Into<i64>>(
    rows: usize,
    cols: usize,
    matrix: &[T],
    u_row: &[Fp],
    u_col: &[Ext5],
) -> Result<(Ext5, RowSisOpening), RowSisError> {
    let u_digits = decompose_row_challenge(u_row);
    let (limb_vecs, eval) = fold_digit_matrix(rows, cols, matrix, &u_digits, u_col)?;
    Ok((eval, RowSisOpening { folded: vec![limb_vecs] }))
}

fn ext5_basis_mul(k: usize, val: Ext5) -> Ext5 {
    let mut xk = [Fp::ZERO; 5];
    xk[k] = Fp::ONE;
    Ext5(xk) * val
}

/// Largest product length [`prove_eq_shifted_product`] supports (`eq` plus up to 6 shifts).
const MAX_SHIFTED_DEGREE: usize = 7;

/// `sum_x eq(x) prod_s (w(x) + shifts[s])` as a product sumcheck whose transcript and outputs are
/// those of `prove_product(t, DEFAULT_ROUND_LABEL, vec![eq, w + shifts[0], ..], None)`. Round 0
/// reads the base-field `w(i)` (`i < n`) directly, so only `eq` and one folded `Ext5` copy of `w` (from
/// `n / 2` on) are ever materialized. Returns `(rounds, point, eq(point), w(point))`.
pub(crate) fn prove_eq_shifted_product(
    t: &mut Transcript,
    mut eq: Vec<Ext5>,
    w: impl Fn(usize) -> Fp + Sync,
    shifts: &[Fp],
) -> (Vec<Vec<Ext5>>, Vec<Ext5>, Ext5, Ext5) {
    let n = eq.len();
    let degree = 1 + shifts.len();
    assert!(n.is_power_of_two() && degree <= MAX_SHIFTED_DEGREE);
    let vars = n.trailing_zeros() as usize;
    if vars == 0 {
        return (Vec::new(), Vec::new(), eq[0], Ext5::from_base(w(0)));
    }
    let mut msgs = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    type Acc = [Ext5; MAX_SHIFTED_DEGREE + 1];
    let combine = |a: Acc, b: Acc| -> Acc { std::array::from_fn(|i| a[i] + b[i]) };
    let mut send = |t: &mut Transcript, evals: Acc| {
        let (msg, r) = dsig_field::sumcheck::prover_round(t, DEFAULT_ROUND_LABEL, &evals[..=degree]);
        msgs.push(msg);
        point.push(r);
        r
    };

    let evals = par::fold_range(
        n / 2,
        1 << 12,
        || [Ext5::ZERO; MAX_SHIFTED_DEGREE + 1],
        |mut acc, m| {
            let (w0, w1) = (w(2 * m), w(2 * m + 1));
            let (dw, e0) = (w1 - w0, eq[2 * m]);
            let de = eq[2 * m + 1] - e0;
            let (mut wt, mut et) = (w0, e0);
            for a in acc.iter_mut().take(degree + 1) {
                let prod = shifts.iter().fold(Fp::ONE, |p, &c| p * (wt + c));
                *a += et.mul_base(prod);
                wt += dw;
                et += de;
            }
            acc
        },
        combine,
    );
    let r = send(t, evals);
    let mut wv: Vec<Ext5> =
        par::map_range(n / 2, 1 << 12, |m| r.mul_base(w(2 * m + 1) - w(2 * m)) + Ext5::from_base(w(2 * m)));
    let mut scratch = vec![Ext5::ZERO; n / 2];
    fold_into(&eq, r, &mut scratch);
    std::mem::swap(&mut eq, &mut scratch);
    let shifts_ext: Vec<Ext5> = shifts.iter().map(|&c| Ext5::from_base(c)).collect();

    for _ in 1..vars {
        let evals = par::fold_range(
            wv.len() / 2,
            1 << 12,
            || [Ext5::ZERO; MAX_SHIFTED_DEGREE + 1],
            |mut acc, m| {
                let (w0, e0) = (wv[2 * m], eq[2 * m]);
                let (dw, de) = (wv[2 * m + 1] - w0, eq[2 * m + 1] - e0);
                let (mut wt, mut et) = (w0, e0);
                for a in acc.iter_mut().take(degree + 1) {
                    let prod = shifts_ext.iter().fold(et, |p, &c| p * (wt + c));
                    *a += prod;
                    wt += dw;
                    et += de;
                }
                acc
            },
            combine,
        );
        let r = send(t, evals);
        for v in [&mut wv, &mut eq] {
            scratch.truncate(v.len() / 2);
            fold_into(v, r, &mut scratch);
            std::mem::swap(v, &mut scratch);
        }
    }
    (msgs, point, eq[0], wv[0])
}

/// Prove evaluation `<M * u_col, u_row>` AND `{0, 1}` booleanity of a committed `2^log_rows x 2^log_cols` matrix.
pub fn prove_binary_opening(
    key: &RowSisKey,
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
    prove_binary_from_small(key, comm, matrix, u_row, u_col, t)
}

fn prove_binary_from_small<T: Copy + Into<i64> + Sync>(
    key: &RowSisKey,
    comm: &RowSisCommitment,
    m: &[T],
    u_row: &[Fp],
    u_col: &[Ext5],
    t: &mut Transcript,
) -> Result<(Ext5, BinaryRowSisProof), RowSisError> {
    if u_row.len() != comm.rows || u_col.len() != comm.cols || m.len() != comm.rows * comm.cols {
        return Err(RowSisError::Shape);
    }
    let (eval, eval_opening) = fold_small_matrix(comm.rows, comm.cols, m, u_row, u_col)?;
    absorb_statement(key, comm, u_row, u_col, eval, t);
    eval_opening.bind_to_transcript(t);

    let log_cols = comm.cols.trailing_zeros() as usize;
    let log_rows = comm.rows.trailing_zeros() as usize;
    let z = t.challenge_exts(log_cols + log_rows);
    let (bool_rounds, rho, _, _) =
        prove_eq_shifted_product(t, eq_table(&z), |i| i64_to_fp(m[i].into()), &[Fp::ZERO, -Fp::ONE]);

    let eq_col = eq_table(&rho[..log_cols]);
    let eq_row = eq_table(&rho[log_cols..]);
    // `<M[r, .], eq_col>` once per row; the 5 coordinate claims are dot products with it.
    let row_dots: Vec<Ext5> = par::map_range(comm.rows, 16, |r| {
        m[r * comm.cols..(r + 1) * comm.cols]
            .iter()
            .zip(&eq_col)
            .map(|(&v, e)| e.mul_base(i64_to_fp(v.into())))
            .sum()
    });
    let bool_coord_evals: [Ext5; 5] =
        std::array::from_fn(|k| row_dots.iter().zip(&eq_row).map(|(d, er)| d.mul_base(er.0[k])).sum());
    t.absorb_ext(b"rowsis/bool_coords", &bool_coord_evals);
    let gammas: [Fp; 5] = std::array::from_fn(|_| t.challenge_fp());
    let u_bool: Vec<Fp> =
        eq_row.iter().map(|er| (0..5).fold(Fp::ZERO, |acc, k| acc + gammas[k] * er.0[k])).collect();
    let (_, bool_opening) = fold_small_matrix(comm.rows, comm.cols, m, &u_bool, &eq_col)?;
    bool_opening.bind_to_transcript(t);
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
    verify_opening_core(key, comm, u_row, u_col, claimed_eval, &proof.eval_opening)?;
    absorb_statement(key, comm, u_row, u_col, claimed_eval, t);
    proof.eval_opening.bind_to_transcript(t);

    let log_cols = comm.cols.trailing_zeros() as usize;
    let log_rows = comm.rows.trailing_zeros() as usize;
    let vars = log_cols + log_rows;
    let z = t.challenge_exts(vars);
    let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, Ext5::ZERO, &proof.bool_rounds, vars, 3).ok_or(RowSisError::Booleanity)?;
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
    verify_opening_core(key, comm, &u_bool, &eq_col, combined_eval, &proof.bool_opening)?;
    proof.bool_opening.bind_to_transcript(t);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn random_binary(rows: usize, cols: usize, seed: u64) -> Vec<u8> {
        let mut rng = SplitMix64::new(seed);
        (0..rows * cols).map(|_| (rng.next_u64() & 1) as u8).collect()
    }

    fn kat_hex(tr: &mut Transcript) -> String {
        (0..4).map(|_| format!("{:016x}", tr.challenge_fp().value())).collect()
    }

    fn kat_of(label: &str, dbg: String) -> String {
        let mut tr = Transcript::new(b"kat");
        tr.absorb(label.as_bytes(), dbg.as_bytes());
        let h = kat_hex(&mut tr);
        eprintln!("kat {label}: {h}");
        h
    }

    /// Known-answer digests for fixed seeds. Commitments and the transcript-free `open_fp` output
    /// pin the arithmetic; the transcript continuations pin the Fiat-Shamir wire.
    #[test]
    fn kat_row_sis_commit_open_and_binary() {
        let (rows, cols) = (16, 32);
        let key = RowSisKey::for_fp([51u8; 32], rows, cols);
        let mut rng = SplitMix64::new(52);
        let matrix: Vec<Fp> = (0..rows * cols).map(|_| rng.fp()).collect();
        let (comm, state) = commit_fp(&key, rows, cols, &matrix).unwrap();
        let u_row: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();
        let (eval, opening) = open_fp(&comm, &state, &u_row, &u_col).unwrap();
        let mut tp = Transcript::new(b"kat-fp");
        prove_fp_opening(&key, &comm, &state, &u_row, &u_col, &mut tp).unwrap();
        let got = [
            kat_of("commit_fp", format!("{:?}", comm.limbs)),
            kat_of("open_fp", format!("{eval:?}{:?}", opening.folded)),
            kat_of("fp_transcript", kat_hex(&mut tp)),
        ];

        let bkey = RowSisKey::from_seed([53u8; 32], cols);
        let bits = random_binary(rows, cols, 54);
        let (bcomm, stats) = commit_binary(&bkey, rows, cols, &bits).unwrap();
        let mut tb = Transcript::new(b"kat-bin");
        let (beval, bproof) = prove_binary_opening(&bkey, &bcomm, &bits, &u_row, &u_col, &mut tb).unwrap();
        verify_binary_opening(&bkey, &bcomm, &u_row, &u_col, beval, &bproof, &mut Transcript::new(b"kat-bin")).unwrap();
        let bin = [
            kat_of("commit_binary", format!("{:?}{stats:?}", bcomm.limbs)),
            kat_of("binary_proof", format!("{beval:?}{bproof:?}{}", kat_hex(&mut tb))),
        ];
        assert_eq!(
            got,
            [
                "120f88785be005c71635c0c2daea05d61f25c1c43e62d61312b671300d7acba1",
                "0d21fbf5c0bc361113452001bcda4e09112511b816cfba6e0355d75976d29553",
                // 4-byte folded-entry wire (was `182e66bd...` with 8-byte entries).
                "0da89f3d3149302402ead8f69dc2d89e1644f428a687a8750c3eb0220e149f91",
            ]
        );
        assert_eq!(
            bin,
            [
                "109e4160318c48a60cbabbee84e14587199702ce3f1a8d0c1b2104750defcab7",
                // 4-byte folded-entry wire (was `10ee914c...` with 8-byte entries).
                "051e37bf87625a851278829f795e99aa06453f6b4d4b82fc1cbea9bbd8515e3e",
            ]
        );
    }

    #[test]
    fn shout_one_hot_pay_per_bit_commits_with_zero_multiplications() {
        // Simulate Shout(d = 4, B = 16) over N = 64 queries:
        // Total binary cells = 4 * 16 * 64 = 4,096 (`rows = 64, cols = 64`),
        // of which only `4 * 64 = 256` entries are `1` and `3,840` are `0`.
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
        let mut tp = Transcript::new(b"test");
        let (eval, proof) = prove_binary_opening(&key, &comm, &matrix, &u_row, &u_col, &mut tp).unwrap();
        let mut tv = Transcript::new(b"test");
        verify_binary_opening(&key, &comm, &u_row, &u_col, eval, &proof, &mut tv).unwrap();
        // Prover and verifier leave the transcript in the same state.
        assert_eq!(tp.challenge_ext(), tv.challenge_ext());
    }

    #[test]
    fn booleanity_zerocheck_catches_small_non_binary_integers_that_pass_norm_bound() {
        let (rows, cols) = (8, 8);
        let key = RowSisKey::from_seed([9u8; 32], cols);
        // Small-integer matrix containing `-1` and `2`: its folded norm `<= 2 * 8 * 2^7` is
        // below `binary_norm_bound(8) = 2^10`, so only the paired booleanity zerocheck catches it.
        let mut bad_i64 = vec![0i64; rows * cols];
        bad_i64[0] = 2;
        bad_i64[1] = -1;
        let mut t_img = vec![Fp::ZERO; key.kappa * rows];
        for r in 0..rows {
            for j in 0..cols {
                let v = bad_i64[r * cols + j];
                if v != 0 {
                    let c = i64_to_fp(v);
                    for (dst, &a) in t_img[r * key.kappa..(r + 1) * key.kappa].iter_mut().zip(key.col(j)) {
                        *dst += a * c;
                    }
                }
            }
        }
        let comm = RowSisCommitment { rows, cols, is_binary: true, limbs: vec![t_img] };
        let mut rng = SplitMix64::new(99);
        let u_row: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();
        let (eval, proof) =
            prove_binary_from_small(&key, &comm, &bad_i64, &u_row, &u_col, &mut Transcript::new(b"cheat")).unwrap();
        // The raw Ajtai opening alone passes (`|-1|, |2|` are small integers):
        assert!(verify_opening_core(&key, &comm, &u_row, &u_col, eval, &proof.eval_opening).is_ok());
        let res = verify_binary_opening(&key, &comm, &u_row, &u_col, eval, &proof, &mut Transcript::new(b"cheat"));
        assert_eq!(res, Err(RowSisError::Booleanity));
    }

    #[test]
    fn signed_base256_digits_reconstruct_centered_value() {
        let p = dsig_field::fp::P;
        let mut rng = SplitMix64::new(5);
        let edge = [0, 1, p >> 1, (p >> 1) + 1, p - 1];
        for v in edge.into_iter().map(Fp::new).chain((0..4096).map(|_| rng.fp())) {
            let ds = decompose_base256_signed(v);
            let mut acc: i128 = 0;
            for (l, &d) in ds.iter().enumerate() {
                assert!((-(DIGIT_BOUND - 1)..=DIGIT_BOUND).contains(&(d as i64)));
                acc += (d as i128) << (8 * l);
            }
            assert_eq!(acc, fp_to_centered_i64(v) as i128);
        }
    }

    #[test]
    fn general_fp61_eight_digit_signed_base256_roundtrips_without_wraparound() {
        let (rows, cols) = (32, 32);
        let key = RowSisKey::for_fp([13u8; 32], rows, cols);
        let mut rng = SplitMix64::new(1234);
        let matrix: Vec<Fp> = (0..rows * cols).map(|_| rng.fp()).collect();
        let (comm, state) = commit_fp(&key, rows, cols, &matrix).unwrap();
        let u_row: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();
        let (eval, mut opening) = open_fp(&comm, &state, &u_row, &u_col).unwrap();
        verify_opening_core(&key, &comm, &u_row, &u_col, eval, &opening).unwrap();
        let max_abs = opening.folded.iter().flatten().flatten().map(|x| x.unsigned_abs() as u64).max().unwrap();
        assert!(max_abs <= general_norm_bound(rows));

        let mut expected = Ext5::ZERO;
        for r in 0..rows {
            let mut row_dot = Ext5::ZERO;
            for j in 0..cols {
                row_dot += u_col[j].mul_base(matrix[r * cols + j]);
            }
            expected += row_dot.mul_base(u_row[r]);
        }
        assert_eq!(eval, expected);

        // `w + p` has the same residue, so it passes the linear check and the evaluation; only
        // the integer norm bound rejects it.
        // `w + p` is not representable on the 4-byte wire; any entry above the bound is
        // rejected before the linear check.
        opening.folded[0][0][0] = general_norm_bound(rows) as i32 + 1;
        assert!(matches!(
            verify_opening_core(&key, &comm, &u_row, &u_col, eval, &opening),
            Err(RowSisError::NormOverflow { limb: 0, chal_digit: 0, .. })
        ));
    }

    #[test]
    fn opening_of_oversized_digit_commitment_is_rejected_by_norm_bound() {
        // A committer that skips the base-2^8 decomposition and commits limb-0 digits of `4096`.
        // The honest fold at `u = 100` has entries `32 * 4096 * 100 = 13_107_200`, above
        // `general_norm_bound(32) = 32 * 2^14 = 524_288` (and below the former `2^40` bound).
        let (rows, cols) = (32, 32);
        let key = RowSisKey::for_fp([21u8; 32], rows, cols);
        let mut digits: [Vec<i16>; RADIX_DIGITS] = std::array::from_fn(|_| vec![0i16; rows * cols]);
        digits[0] = vec![4096; rows * cols];
        let k = key.kappa;
        let mut limbs: Vec<Vec<Fp>> = (0..RADIX_DIGITS).map(|_| vec![Fp::ZERO; k * rows]).collect();
        for r in 0..rows {
            for j in 0..cols {
                let c = i64_to_fp(digits[0][r * cols + j] as i64);
                for (dst, &a) in limbs[0][r * k..(r + 1) * k].iter_mut().zip(key.col(j)) {
                    *dst += a * c;
                }
            }
        }
        let comm = RowSisCommitment { rows, cols, is_binary: false, limbs };
        let state = RowSisFpState { rows, cols, digits };
        let u_row = vec![Fp::new(100); rows];
        let mut rng = SplitMix64::new(77);
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();
        let (eval, opening) = open_fp(&comm, &state, &u_row, &u_col).unwrap();
        assert_eq!(
            verify_opening_core(&key, &comm, &u_row, &u_col, eval, &opening),
            Err(RowSisError::NormOverflow {
                limb: 0,
                chal_digit: 0,
                observed: 13_107_200,
                limit: general_norm_bound(rows),
            })
        );
    }

    #[test]
    fn key_seed_is_bound_into_binary_transcript() {
        // Same SIS matrix, different declared seed: the verifier's challenges differ from the
        // prover's, so the booleanity zerocheck rejects.
        let (rows, cols) = (16, 16);
        let key = RowSisKey::from_seed([3u8; 32], cols);
        let matrix = random_binary(rows, cols, 8);
        let (comm, _) = commit_binary(&key, rows, cols, &matrix).unwrap();
        let mut rng = SplitMix64::new(11);
        let u_row: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();
        let (eval, proof) =
            prove_binary_opening(&key, &comm, &matrix, &u_row, &u_col, &mut Transcript::new(b"seed")).unwrap();
        verify_binary_opening(&key, &comm, &u_row, &u_col, eval, &proof, &mut Transcript::new(b"seed")).unwrap();

        let relabelled = RowSisKey { seed: [4u8; 32], ..key.clone() };
        let res = verify_binary_opening(&relabelled, &comm, &u_row, &u_col, eval, &proof, &mut Transcript::new(b"seed"));
        assert_eq!(res, Err(RowSisError::Booleanity));
    }

    #[test]
    fn folded_vectors_are_bound_into_transcript() {
        let (rows, cols) = (8, 16);
        let key = RowSisKey::for_fp([17u8; 32], rows, cols);
        let mut rng = SplitMix64::new(4321);
        let matrix: Vec<Fp> = (0..rows * cols).map(|_| rng.fp()).collect();
        let (comm, state) = commit_fp(&key, rows, cols, &matrix).unwrap();
        let u_row: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..cols).map(|_| rng.ext5()).collect();

        let mut tp = Transcript::new(b"fold");
        let (eval, opening) = prove_fp_opening(&key, &comm, &state, &u_row, &u_col, &mut tp).unwrap();
        let mut tv = Transcript::new(b"fold");
        verify_fp_opening(&key, &comm, &u_row, &u_col, eval, &opening, &mut tv).unwrap();
        let c_verifier = tv.challenge_ext();
        assert_eq!(tp.challenge_ext(), c_verifier);

        // The continuation challenge is a function of every folded entry: replaying the
        // statement with one entry changed gives a different challenge.
        let replay = |op: &RowSisOpening| {
            let mut t = Transcript::new(b"fold");
            key.bind_to_transcript(&mut t);
            comm.bind_to_transcript(&mut t);
            t.absorb_fp(b"rowsis/u_row", &u_row);
            t.absorb_ext(b"rowsis/u_col", &u_col);
            t.absorb_ext(b"rowsis/eval", &[eval]);
            op.bind_to_transcript(&mut t);
            t.challenge_ext()
        };
        assert_eq!(replay(&opening), c_verifier);
        let mut swapped = opening.clone();
        swapped.folded[RADIX_DIGITS - 1][RADIX_DIGITS - 1][cols - 1] += 1;
        assert_ne!(replay(&swapped), c_verifier);
    }

    /// Smallest BKZ block size `b` for which the module-doc model finds a SIS solution
    /// (`n = kappa`, `q = p61`, sub-dimension `n < d <= m`, success iff
    /// `d log delta_b + n log q / d < log q` and `<= log beta_inf + log(d) / 2`), or `None`.
    fn sis_min_block(n: usize, m: usize, log_beta_inf: f64) -> Option<usize> {
        let log_q = (dsig_field::fp::P as f64).log2();
        let log_delta = |b: f64| {
            ((b / (2.0 * std::f64::consts::PI * std::f64::consts::E)) * (std::f64::consts::PI * b).powf(1.0 / b))
                .powf(1.0 / (2.0 * (b - 1.0)))
                .log2()
        };
        let attackable = |b: usize| {
            let ld = log_delta(b as f64);
            (n + 1..=m).step_by(4).any(|d| {
                let df = d as f64;
                let ell = df * ld + (n as f64) * log_q / df;
                ell < log_q && ell <= log_beta_inf + 0.5 * df.log2()
            })
        };
        let (mut lo, mut hi) = (50usize, 2999usize);
        if !attackable(hi) {
            return None;
        }
        while lo < hi {
            let mid = (lo + hi) / 2;
            if attackable(mid) { hi = mid } else { lo = mid + 1 }
        }
        Some(lo)
    }

    fn quantum_bits(kappa: usize, norm_bound: u64) -> f64 {
        // `cols = 2^14` stands in for unbounded `cols`: the optimal `d` stays below `4000`.
        let log_beta_inf = ((2 * norm_bound) as f64).log2();
        sis_min_block(kappa, 1 << 14, log_beta_inf).map_or(f64::INFINITY, |b| 0.265 * b as f64)
    }

    #[test]
    fn general_kappa_keeps_128_bit_quantum_up_to_max_rows() {
        for log_rows in 0..=16usize {
            let rows = 1usize << log_rows;
            let general = quantum_bits(general_kappa(rows), general_norm_bound(rows));
            assert!(general >= 128.0, "general rows = 2^{log_rows}: {general:.1} bits");
            let bin = quantum_bits(KAPPA, binary_norm_bound(rows));
            assert!(bin >= 128.0, "binary rows = 2^{log_rows}: {bin:.1} bits");
        }
        // The parameter that carries `rows = 2^16`: `1152`, with the bound `2^30` it protects.
        assert_eq!(general_kappa(MAX_ROWS), 1152);
        assert_eq!(GENERAL_NORM_BOUND, 1 << 30);
        assert!(quantum_bits(1088, GENERAL_NORM_BOUND) < 128.0);
        assert!(quantum_bits(KAPPA, GENERAL_NORM_BOUND) < 128.0);
        // Non-power-of-two rows round up.
        assert_eq!(general_kappa(MAX_ROWS / 2 + 1), 1152);
    }

    #[test]
    fn general_commitment_rejects_key_below_required_kappa() {
        // `rows = 2^16` general commitment presented with a `KAPPA = 768` key: rejected on shape
        // before any SIS check, so the 76.3-bit configuration cannot be verified.
        let (rows, cols) = (MAX_ROWS, 2);
        let weak = RowSisKey::from_seed([41u8; 32], cols);
        let comm = RowSisCommitment {
            rows,
            cols,
            is_binary: false,
            limbs: vec![vec![Fp::ZERO; KAPPA * rows]; RADIX_DIGITS],
        };
        let opening = RowSisOpening { folded: vec![std::array::from_fn(|_| vec![0i32; cols]); RADIX_DIGITS] };
        let u_row = vec![Fp::ZERO; rows];
        let u_col = vec![Ext5::ZERO; cols];
        assert_eq!(
            verify_opening_core(&weak, &comm, &u_row, &u_col, Ext5::ZERO, &opening),
            Err(RowSisError::Shape)
        );
        // `commit_fp` refuses the weak key for this row count, and accepts it where it suffices.
        assert_eq!(commit_fp(&weak, 1 << 10, cols, &vec![Fp::ZERO; (1 << 10) * cols]).unwrap_err(), RowSisError::Shape);
        assert!(commit_fp(&weak, 1 << 9, cols, &vec![Fp::ZERO; (1 << 9) * cols]).is_ok());
        let strong = RowSisKey::for_fp([41u8; 32], 1 << 10, cols);
        assert_eq!(strong.kappa, 832);
        assert!(commit_fp(&strong, 1 << 10, cols, &vec![Fp::ZERO; (1 << 10) * cols]).is_ok());
    }

    #[test]
    fn shape_rows_and_cols_scale_as_sqrt_n() {
        for log_n in 0..=40usize {
            let s = RowSisShape::for_log_n(log_n);
            assert_eq!(s.rows * s.cols, 1usize << log_n);
            assert!(s.rows <= MAX_ROWS);
            if log_n <= 32 {
                // `rows = 2^{floor(log_n / 2)}`, `cols = 2^{ceil(log_n / 2)}`: `rows + cols <= 3 * 2^{floor(log_n / 2)}`.
                assert_eq!(s.rows, 1 << (log_n / 2));
                assert!(s.rows <= s.cols && s.cols <= 2 * s.rows);
                assert!((s.rows + s.cols) * (s.rows + s.cols) <= 9 << log_n);
            } else {
                assert_eq!(s.rows, MAX_ROWS);
            }
        }
        // `N = 2^24`: `4096 x 4096` instead of the former `MAX_ROWS = 1024` shape `1024 x 16384`.
        assert_eq!(RowSisShape::for_log_n(24), RowSisShape { rows: 4096, cols: 4096 });

        // A committed balanced shape: commitment holds `KAPPA * rows` elements and the verifier
        // folds `KAPPA x rows` and `KAPPA x cols`.
        let s = RowSisShape::for_log_n(11);
        assert_eq!((s.rows, s.cols), (32, 64));
        let key = RowSisKey::from_seed([23u8; 32], s.cols);
        let m = random_binary(s.rows, s.cols, 29);
        let (comm, _) = commit_binary(&key, s.rows, s.cols, &m).unwrap();
        assert_eq!(comm.limbs[0].len(), KAPPA * s.rows);
        assert_eq!(key.a_cols.len(), KAPPA * s.cols);
        let mut rng = SplitMix64::new(31);
        let u_row: Vec<Fp> = (0..s.rows).map(|_| rng.fp()).collect();
        let u_col: Vec<Ext5> = (0..s.cols).map(|_| rng.ext5()).collect();
        let (eval, proof) = prove_binary_opening(&key, &comm, &m, &u_row, &u_col, &mut Transcript::new(b"shape")).unwrap();
        verify_binary_opening(&key, &comm, &u_row, &u_col, eval, &proof, &mut Transcript::new(b"shape")).unwrap();
        assert!(commit_binary(&key, MAX_ROWS + 1, s.cols, &[]).is_err());
    }
}
