// SPDX-License-Identifier: AGPL-3.0-or-later
//! Q62 Integer Root-Chain Base-2 LMSR `ScoringDealer`, Non-Uniform Rational B-Splines (`deg 0..=3`
//! with interior knot multiplicity), Carathéodory `check_hull_price_cert`, and wash-invariant
//! `κG + κ'R` risk-dispersion fee (`score_v2_q`), matching Lean `PanZk.Zkvm.ScoringDealer`
//! definition by definition (`0` floats, zero OS dependencies, WASM-ready).

use dsig_field::keccak::{TurboShake256, digest50_framed};

/// Fractional precision bits (`62`).
pub const Q62_BITS: u32 = 62;
/// Fixed-point unity (`2^62`).
pub const Q62_ONE: u64 = 1u64 << 62;
/// Upper-bound slack added to `log2_ceil` (`128` Q62 units).
pub const LOG_SLACK: u64 = 128;
/// Default fee denominator in basis points (`10_000`).
pub const FEE_BPS_DENOM: u64 = 10_000;
/// Domain tag for `"DRGRIGHT/v1"` bearer sub-assets (`SolanaSquaredL2.drgRightTag`).
pub const DRG_RIGHT_TAG: &[u8; 11] = b"DRGRIGHT/v1";
/// Domain tag for canonical `"SSQMOSVK1"` Mosaic VK digests.
pub const MOSAIC_VK_TAG: &[u8; 9] = b"SSQMOSVK1";

/// Exact 63-entry Q62 floor square-root chain (`PanZk.Zkvm.ScoringDealer.tableList`):
/// `table[0] = 2^61`, `table[k + 1] = isqrt(table[k] * 2^62)`.
pub const EXP2_NEG_TABLE_Q62: [u64; 63] = [
    2_305_843_009_213_693_952,
    3_260_954_456_333_195_553,
    3_877_950_241_171_266_237,
    4_228_934_724_888_366_667,
    4_416_165_660_797_809_418,
    4_512_867_096_753_504_462,
    4_562_008_997_483_360_348,
    4_586_780_255_215_411_730,
    4_599_216_278_082_138_664,
    4_605_446_927_862_164_403,
    4_608_565_417_332_308_034,
    4_610_125_453_837_388_244,
    4_610_905_670_110_601_998,
    4_611_295_827_762_151_832,
    4_611_490_918_967_884_500,
    4_611_588_467_665_893_035,
    4_611_637_242_788_701_949,
    4_611_661_630_543_559_955,
    4_611_673_824_469_352_644,
    4_611_679_921_444_339_947,
    4_611_682_969_934_856_343,
    4_611_684_494_180_870_227,
    4_611_685_256_304_066_091,
    4_611_685_637_365_711_254,
    4_611_685_827_896_545_643,
    4_611_685_923_161_965_789,
    4_611_685_970_794_676_600,
    4_611_685_994_611_032_190,
    4_611_686_006_519_210_031,
    4_611_686_012_473_298_963,
    4_611_686_015_450_343_432,
    4_611_686_016_938_865_667,
    4_611_686_017_683_126_785,
    4_611_686_018_055_257_344,
    4_611_686_018_241_322_623,
    4_611_686_018_334_355_263,
    4_611_686_018_380_871_583,
    4_611_686_018_404_129_743,
    4_611_686_018_415_758_823,
    4_611_686_018_421_573_363,
    4_611_686_018_424_480_633,
    4_611_686_018_425_934_268,
    4_611_686_018_426_661_085,
    4_611_686_018_427_024_494,
    4_611_686_018_427_206_198,
    4_611_686_018_427_297_050,
    4_611_686_018_427_342_476,
    4_611_686_018_427_365_189,
    4_611_686_018_427_376_546,
    4_611_686_018_427_382_224,
    4_611_686_018_427_385_063,
    4_611_686_018_427_386_483,
    4_611_686_018_427_387_193,
    4_611_686_018_427_387_548,
    4_611_686_018_427_387_725,
    4_611_686_018_427_387_814,
    4_611_686_018_427_387_858,
    4_611_686_018_427_387_880,
    4_611_686_018_427_387_891,
    4_611_686_018_427_387_897,
    4_611_686_018_427_387_900,
    4_611_686_018_427_387_901,
    4_611_686_018_427_387_902,
];

const _: () = {
    assert!(EXP2_NEG_TABLE_Q62[0] == (1u64 << 61));
    let mut k = 0usize;
    while k < 62 {
        let r = EXP2_NEG_TABLE_Q62[k + 1] as u128;
        let sq = (EXP2_NEG_TABLE_Q62[k] as u128) * (Q62_ONE as u128);
        assert!(r * r <= sq && sq < (r + 1) * (r + 1));
        k += 1;
    }
};

/// Typed errors returned by `ScoringDealer`, NURBS evaluation, and Carathéodory hull certification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScoringDealerError {
    /// Zero liquidity parameter `b`, invalid denominator, or `scale < legs`.
    InvalidParameters,
    /// Empty inventory or state list.
    EmptyInventory,
    /// Vector length mismatch against the dealer's leg count.
    LengthMismatch { expected: usize, got: usize },
    /// Integer arithmetic overflow or out-of-range conversion.
    ArithmeticOutOfBounds,
    /// Fill attempts to deliver more of `leg` than `inventory[leg] + receive[leg]`.
    InsufficientInventory { leg: usize, available: u64, deliver: u64 },
    /// Post-fill dealer inventory is not normalized (contains idle complete sets).
    NotNormalized,
    /// Fill violates potential monotonicity (`effective_debit > W(next) - W(cur)`).
    PotentialDecreased { before: i128, after: i128, effective_debit: i128 },
    /// Dealer state violates solvency (`cash + W(inv) < 0` or `debit > cash`).
    Insolvent { cash: i128, potential: i128 },
    /// Fill fee falls short of the wash-invariant `κG + κ'R` floor.
    InsufficientFee { got: u64, required: u64 },
    /// Malformed NURBS specification (degree > 3, non-monotone knots, zero weight, or wrong length).
    InvalidNurbsSpec,
    /// Candidate price vector fails Carathéodory convex-hull certification (potential Dutch book).
    InvalidHullCertificate,
}

// ============================================================================
// 1. Q62 Base-2 LMSR Arithmetic (Exact Match to `PanZk.Zkvm.ScoringDealer`)
// ============================================================================

/// Lean `ScoringDealer.fracProduct`: `floor(2^62 * 2^(-fq / 2^62))` for `fq < 2^62`.
pub fn frac_product(fq: u64) -> u64 {
    let mut acc = u128::from(Q62_ONE);
    let one = u128::from(Q62_ONE);
    for j in 0..62usize {
        if ((fq >> (61 - j)) & 1) == 1 {
            acc = (acc * u128::from(EXP2_NEG_TABLE_Q62[j + 1])) / one;
        }
    }
    acc as u64
}

/// Lean `ScoringDealer.exp2Neg`: downward-rounded `max(1, floor(2^62 * 2^(-d / b)))`.
/// Matches Lean `exp2Neg` identically across the entire `(b, d)` domain (including `b = 0 -> Q62_ONE`);
/// the proved approximation bound `exp2Neg_below_the_real_value` requires `0 < b <= Q62_ONE`, which
/// [`liquidity_cost`], [`prices_of`], and [`ScoringDealerState`] constructors enforce.
pub fn exp2_neg(b: u64, d: u64) -> u64 {
    if b == 0 {
        return Q62_ONE;
    }
    let n = d / b;
    let r = d % b;
    if n >= 62 {
        return 1;
    }
    let b128 = u128::from(b);
    let fq = ((u128::from(r) * u128::from(Q62_ONE) + b128 - 1) / b128) as u64;
    (frac_product(fq) >> n).max(1)
}

/// Lean `ScoringDealer.log2Ceil`: upward-rounded `L̂(s)` for `s >= 2^62` (`62` squarings + `128`).
pub fn log2_ceil(s: u128) -> u128 {
    let one = u128::from(Q62_ONE);
    if s < one {
        return u128::from(LOG_SLACK);
    }
    let bit_log = 127 - s.leading_zeros();
    let n = u128::from(bit_log.saturating_sub(62));
    let mut x = s >> (n as u32);
    let mut frac = 0u128;
    let two_one = 2 * one;
    for j in 0..62u32 {
        let y = (x * x) / one;
        if y >= two_one {
            frac += 1u128 << (61 - j);
            x = y / 2;
        } else {
            x = y;
        }
    }
    n * one + frac + u128::from(LOG_SLACK)
}

/// Lean `ScoringDealer.listMin`.
pub fn list_min(inventory: &[u64]) -> u64 {
    inventory.iter().copied().min().unwrap_or(0)
}

/// Lean `ScoringDealer.exponentials`: `Ê(inv_i - min(inv))`.
pub fn exponentials(b: u64, inventory: &[u64]) -> Vec<u64> {
    let m = list_min(inventory);
    inventory.iter().map(|&v| exp2_neg(b, v - m)).collect()
}

/// Lean `ScoringDealer.liquidityCost`: `ceil(b * L̂(sum_i Ê(inv_i - m)) / 2^62)`.
/// Enforces the proved Lean approximation domain `0 < b <= Q62_ONE`.
pub fn liquidity_cost(b: u64, inventory: &[u64]) -> Result<u64, ScoringDealerError> {
    if b == 0 || b > Q62_ONE {
        return Err(ScoringDealerError::InvalidParameters);
    }
    if inventory.is_empty() {
        return Err(ScoringDealerError::EmptyInventory);
    }
    let sum_exp: u128 = exponentials(b, inventory)
        .into_iter()
        .try_fold(0u128, |acc, e| acc.checked_add(u128::from(e)))
        .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    let one = u128::from(Q62_ONE);
    let num = u128::from(b)
        .checked_mul(log2_ceil(sum_exp))
        .and_then(|x| x.checked_add(one - 1))
        .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    u64::try_from(num / one).map_err(|_| ScoringDealerError::ArithmeticOutOfBounds)
}

/// Lean `ScoringDealer.lmsrValue`: `Ŵ(inv) = min(inv) - liquidityCost(b, inv)`.
pub fn lmsr_value(b: u64, inventory: &[u64]) -> Result<i128, ScoringDealerError> {
    let m = list_min(inventory);
    let cost = liquidity_cost(b, inventory)?;
    Ok(i128::from(m) - i128::from(cost))
}

/// Lean `ScoringDealer.subsidyOf`: exact founding deposit `ceil(b * L̂(count * 2^62) / 2^62)`.
/// - For a `K`-leg dealer potential, pass `count = K`.
/// - For an `M`-explicit-state hull potential, pass `count = M`.
pub fn subsidy_of(b: u64, count: usize) -> Result<u64, ScoringDealerError> {
    if count == 0 {
        return Err(ScoringDealerError::EmptyInventory);
    }
    let zeros = vec![0u64; count];
    liquidity_cost(b, &zeros)
}

fn index_of_min(inventory: &[u64]) -> usize {
    let mut best_idx = 0usize;
    let mut best_val = inventory[0];
    for (i, &v) in inventory.iter().enumerate().skip(1) {
        if v < best_val {
            best_val = v;
            best_idx = i;
        }
    }
    best_idx
}

/// Lean `ScoringDealer.pricesOf`: strictly interior simplex prices summing identically to `scale`.
/// Enforces the proved Lean approximation domain `0 < b <= Q62_ONE`.
pub fn prices_of(b: u64, scale: u64, inventory: &[u64]) -> Result<Vec<u64>, ScoringDealerError> {
    let k = inventory.len();
    if b == 0 || b > Q62_ONE || k == 0 || scale < k as u64 {
        return Err(ScoringDealerError::InvalidParameters);
    }
    let es = exponentials(b, inventory);
    let s: u128 = es.iter().map(|&e| u128::from(e)).sum();
    let room = u128::from(scale - k as u64);
    let mut raw: Vec<u64> = es
        .iter()
        .map(|&e| 1u64 + ((u128::from(e) * room) / s) as u64)
        .collect();
    let raw_sum: u64 = raw.iter().sum();
    let idx = index_of_min(inventory);
    raw[idx] += scale - raw_sum;
    Ok(raw)
}

// ============================================================================
// 2. Non-Uniform Rational B-Splines (`deg 0..=3`, Interior Multiplicity)
// ============================================================================

/// Exact unsigned 256-bit integer `(hi, lo)` for overflow-free slice normalization and
/// dispersion-fee arithmetic across the full `u128`/`i128` domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct U256 {
    hi: u128,
    lo: u128,
}

impl U256 {
    const ZERO: Self = Self { hi: 0, lo: 0 };

    fn from_u128(v: u128) -> Self {
        Self { hi: 0, lo: v }
    }

    fn is_zero(self) -> bool {
        self.hi == 0 && self.lo == 0
    }

    fn checked_add(self, rhs: Self) -> Option<Self> {
        let (lo, carry) = self.lo.overflowing_add(rhs.lo);
        let hi = self.hi.checked_add(rhs.hi)?.checked_add(u128::from(carry))?;
        Some(Self { hi, lo })
    }

    fn add_u128_exact(self, rhs: u128) -> Self {
        let (lo, carry) = self.lo.overflowing_add(rhs);
        Self {
            hi: self.hi + u128::from(carry),
            lo,
        }
    }

    fn sub(self, rhs: Self) -> Self {
        let (lo, borrow) = self.lo.overflowing_sub(rhs.lo);
        Self {
            hi: self.hi - rhs.hi - u128::from(borrow),
            lo,
        }
    }

    fn shl1(self) -> Self {
        Self {
            hi: (self.hi << 1) | (self.lo >> 127),
            lo: self.lo << 1,
        }
    }

    fn mul_u128_wide(a: u128, b: u128) -> Self {
        let mask = 0xffff_ffff_ffff_ffffu128;
        let a0 = a & mask;
        let a1 = a >> 64;
        let b0 = b & mask;
        let b1 = b >> 64;
        let p00 = a0 * b0;
        let p01 = a0 * b1;
        let p10 = a1 * b0;
        let p11 = a1 * b1;
        let mid = (p00 >> 64) + (p01 & mask) + (p10 & mask);
        let lo = (p00 & mask) | (mid << 64);
        let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
        Self { hi, lo }
    }

    fn checked_mul_u128(self, rhs: u128) -> Option<Self> {
        let lo_prod = Self::mul_u128_wide(self.lo, rhs);
        let hi_prod = Self::mul_u128_wide(self.hi, rhs);
        if hi_prod.hi != 0 {
            return None;
        }
        let hi = hi_prod.lo.checked_add(lo_prod.hi)?;
        Some(Self { hi, lo: lo_prod.lo })
    }

    /// Exact unsigned division `floor(self / d)` for any `d > 0`, zero overflow across all `U256`.
    fn div_u128(self, d: u128) -> Self {
        debug_assert!(d > 0);
        let q_hi = self.hi / d;
        let mut r = self.hi % d;
        let mut q_lo = 0u128;
        for bit in (0..128u32).rev() {
            let b = (self.lo >> bit) & 1;
            let gap = d - r;
            if r >= gap {
                q_lo |= 1u128 << bit;
                r = (r - gap) + b;
            } else if b == 1 && r == gap - 1 {
                q_lo |= 1u128 << bit;
                r = 0;
            } else {
                r = (r << 1) | b;
            }
        }
        Self { hi: q_hi, lo: q_lo }
    }
}

/// Exact `floor(num * 2^62 / denom)` for `num <= denom` (`denom > 0`) via 62-step shift-subtract
/// over 256-bit integers — zero overflow for any `&[u128]` slice in memory.
fn mul_div_u128_u256_q62(num: u128, denom: U256) -> u64 {
    if denom.is_zero() || num == 0 {
        return 0;
    }
    let num256 = U256::from_u128(num);
    if num256 >= denom {
        return Q62_ONE;
    }
    let mut rem = num256;
    let mut q = 0u64;
    for _ in 0..Q62_BITS {
        q <<= 1;
        let gap = denom.sub(rem);
        if rem >= gap {
            rem = rem.sub(gap);
            q |= 1;
        } else {
            rem = rem.shl1();
        }
    }
    q
}

/// Exact `floor(num * 2^62 / denom)` for `num <= denom` (`denom > 0`) via 62-step shift-subtract,
/// completely free of `u128` overflow across the full `u128` range.
pub fn mul_div_u128_q62(num: u128, denom: u128) -> u64 {
    mul_div_u128_u256_q62(num, U256::from_u128(denom))
}

/// Lean `ScoringDealer.normalizeToTarget` at `target = Q62_ONE`: exact overflow-free integer
/// scaling summing identically to `Q62_ONE = 2^62` for ANY `&[u128]` slice (including `[u128::MAX; N]`).
pub fn normalize_to_q62(weights: &[u128]) -> Vec<u64> {
    if weights.is_empty() {
        return Vec::new();
    }
    let total = weights
        .iter()
        .copied()
        .fold(U256::ZERO, U256::add_u128_exact);
    if total.is_zero() {
        let k = weights.len() as u64;
        let base = Q62_ONE / k;
        let rem = Q62_ONE - base * k;
        let mut out = vec![base; weights.len()];
        out[0] += rem;
        return out;
    }
    let mut out: Vec<u64> = weights
        .iter()
        .map(|&x| mul_div_u128_u256_q62(x, total))
        .collect();
    let sum: u64 = out.iter().sum();
    out[0] += Q62_ONE - sum;
    out
}

/// Non-Uniform Rational B-Spline (NURBS) specification (`PanZk.Zkvm.ScoringDealer.NurbsSpec`),
/// supporting degrees `0..=3` and arbitrary interior knot multiplicity (`knots[i] <= knots[i + 1]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NurbsSpec {
    pub degree: u32,
    pub knots: Vec<i64>,
    pub weights: Vec<u64>,
}

impl NurbsSpec {
    /// Standard non-uniform B-spline with unit rational weights (`weights[i] = 1`).
    pub fn uniform_bspline(degree: u32, knots: Vec<i64>) -> Self {
        let legs = knots.len().saturating_sub(degree as usize + 1);
        Self {
            degree,
            knots,
            weights: vec![1u64; legs],
        }
    }

    /// Build a clamped non-uniform NURBS/B-spline knot vector from sorted `interior_knots` inside
    /// `[domain_min, domain_max]` (repeated interior knots produce `C^0`/`C^1` kinks).
    pub fn clamped(
        domain_min: i64,
        domain_max: i64,
        interior_knots: &[i64],
        degree: u32,
        weights: Option<Vec<u64>>,
    ) -> Self {
        let d = degree.min(3);
        let hi = if domain_max > domain_min {
            domain_max
        } else {
            domain_min.saturating_add(1)
        };
        let mut sorted: Vec<i64> = interior_knots
            .iter()
            .map(|&k| k.clamp(domain_min, hi))
            .collect();
        sorted.sort_unstable();
        let mut knots = Vec::with_capacity(sorted.len() + 2 * (d as usize + 1));
        for _ in 0..=d {
            knots.push(domain_min);
        }
        knots.extend(sorted);
        for _ in 0..=d {
            knots.push(hi);
        }
        let legs = knots.len().saturating_sub(d as usize + 1);
        let weights = weights.unwrap_or_else(|| vec![1u64; legs]);
        Self {
            degree: d,
            knots,
            weights,
        }
    }

    /// Number of basis legs (`knots.len() - degree - 1`).
    pub fn legs(&self) -> usize {
        self.knots.len().saturating_sub(self.degree as usize + 1)
    }

    /// Lean `NurbsSpec.valid`: degree `<= 3`, positive legs, matching lengths, positive weights,
    /// non-decreasing knots (allowing interior knot multiplicity), non-degenerate active domain
    /// `knots[d] < knots[legs]`, Schoenberg–Whitney non-degeneracy (`knots[i] < knots[i + d + 1]`
    /// so zero dead legs exist), and clamped endpoints (`knots[0..=d]` equal and
    /// `knots[legs..=legs+d]` equal).
    pub fn sound(&self) -> bool {
        let d = self.degree as usize;
        let legs = self.legs();
        if self.degree > 3
            || legs == 0
            || self.knots.len() != legs + d + 1
            || self.weights.len() != legs
            || !self.weights.iter().all(|&w| w > 0)
            || !self.knots.windows(2).all(|w| w[0] <= w[1])
            || self.knots[d] >= self.knots[legs]
        {
            return false;
        }
        let sw_ok = (0..legs).all(|i| self.knots[i] < self.knots[i + d + 1]);
        let clamped_ok = (0..=d).all(|i| {
            self.knots[i] == self.knots[d] && self.knots[legs + i] == self.knots[legs]
        });
        sw_ok && clamped_ok
    }

    /// Evaluate the Q62 NURBS basis `R_{0..K-1}(x)` summing identically to `Q62_ONE = 2^62`
    /// (matching Lean `PanZk.Zkvm.ScoringDealer.nurbsBasisQ62` definition by definition).
    pub fn basis(&self, x: i64) -> Vec<u64> {
        nurbs_basis_q62(self, x)
    }
}

fn find_knot_span(knots: &[i64], d: usize, k_count: usize, x: i64) -> usize {
    let hi = knots[k_count];
    let mut span = d;
    if x >= hi {
        for idx in d..k_count {
            if knots[idx] < knots[idx + 1] {
                span = idx;
            }
        }
    } else {
        for idx in d..k_count {
            if knots[idx] <= x && x < knots[idx + 1] {
                span = idx;
            }
        }
    }
    span
}

/// Lean `ScoringDealer.bsplineBasisQ62`: exact integer Q62 Cox–de Boor evaluation (`0 / 0 = 0` on
/// repeated knots), guaranteed non-negative and summing identically to `Q62_ONE`.
pub fn bspline_basis_q62(knots: &[i64], degree: u32, x_raw: i64) -> Vec<u64> {
    let d = degree as usize;
    let k_count = knots.len().saturating_sub(d + 1);
    if k_count == 0 {
        return Vec::new();
    }
    let lo = knots[d];
    let hi = knots[k_count];
    let x = x_raw.clamp(lo, hi);
    let span = find_knot_span(knots, d, k_count, x);

    let mut basis = vec![0u128; k_count + d];
    basis[span] = u128::from(Q62_ONE);

    for p in 1..=d {
        let next_len = basis.len() - 1;
        let mut next = vec![0u128; next_len];
        for i in 0..next_len {
            let mut val = 0u128;
            let den_l = i128::from(knots[i + p]) - i128::from(knots[i]);
            if den_l > 0 {
                let num = i128::from(x) - i128::from(knots[i]);
                if num >= 0 {
                    val += ((num as u128) * basis[i]) / (den_l as u128);
                }
            }
            let den_r = i128::from(knots[i + p + 1]) - i128::from(knots[i + 1]);
            if den_r > 0 {
                let num = i128::from(knots[i + p + 1]) - i128::from(x);
                if num >= 0 {
                    val += ((num as u128) * basis[i + 1]) / (den_r as u128);
                }
            }
            next[i] = val;
        }
        basis = next;
    }

    normalize_to_q62(&basis[..k_count])
}

/// Lean `ScoringDealer.nurbsBasisQ62`: exact integer Q62 rational B-spline basis summing to `2^62`.
pub fn nurbs_basis_q62(spec: &NurbsSpec, x_raw: i64) -> Vec<u64> {
    let b = bspline_basis_q62(&spec.knots, spec.degree, x_raw);
    let weighted: Vec<u128> = b
        .into_iter()
        .zip(&spec.weights)
        .map(|(bi, &wi)| u128::from(bi) * u128::from(wi))
        .collect();
    normalize_to_q62(&weighted)
}

// ============================================================================
// 3. Explicit-State Hull Potential & Carathéodory `check_hull_price_cert`
// ============================================================================

/// Lean `ScoringDealer.stateInventory`: `(<inv, pay_q62>) / 2^62`.
pub fn state_inventory(pay_q62: &[u64], inventory: &[u64]) -> Result<u64, ScoringDealerError> {
    if pay_q62.len() != inventory.len() {
        return Err(ScoringDealerError::LengthMismatch {
            expected: inventory.len(),
            got: pay_q62.len(),
        });
    }
    let dot: u128 = inventory
        .iter()
        .zip(pay_q62)
        .try_fold(0u128, |acc, (&v, &p)| {
            acc.checked_add(u128::from(v) * u128::from(p))
        })
        .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    u64::try_from(dot >> Q62_BITS).map_err(|_| ScoringDealerError::ArithmeticOutOfBounds)
}

/// Lean `ScoringDealer.hullLmsrValue`: Q62 Base-2 LMSR potential evaluated over `M` explicit states
/// (`subsidy_of(b, M)` loss bound, exact complete-set translation equivariance when `sum(pay) == 2^62`).
pub fn hull_lmsr_value(
    b: u64,
    state_payoffs_q62: &[Vec<u64>],
    inventory: &[u64],
) -> Result<i128, ScoringDealerError> {
    if state_payoffs_q62.is_empty() {
        return Err(ScoringDealerError::EmptyInventory);
    }
    let state_invs: Vec<u64> = state_payoffs_q62
        .iter()
        .map(|pay| state_inventory(pay, inventory))
        .collect::<Result<_, _>>()?;
    lmsr_value(b, &state_invs)
}

/// Carathéodory support atom `(world, weight)` (`PanZk.Zkvm.ScoringDealer.HullAtom`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HullAtom<W> {
    pub world: W,
    pub weight: u64,
}

/// Exact signed 256-bit integer (two's complement `(hi, lo)`) for overflow-free Carathéodory
/// certificate verification over arbitrary `i128` prices and payoffs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct I256 {
    hi: i128,
    lo: u128,
}

impl I256 {
    const ZERO: Self = Self { hi: 0, lo: 0 };

    fn from_u256_signed(hi: u128, lo: u128, neg: bool) -> Option<Self> {
        if !neg {
            let hi_i = i128::try_from(hi).ok()?;
            Some(Self { hi: hi_i, lo })
        } else if hi == 0 && lo == 0 {
            Some(Self::ZERO)
        } else {
            let (nlo, borrow) = 0u128.overflowing_sub(lo);
            let nhi_u = 0u128.wrapping_sub(hi).wrapping_sub(u128::from(borrow));
            let nhi = nhi_u as i128;
            if nhi >= 0 {
                return None;
            }
            Some(Self { hi: nhi, lo: nlo })
        }
    }

    fn mul_i128(a: i128, b: i128) -> Option<Self> {
        let neg = (a < 0) ^ (b < 0);
        let ua = a.unsigned_abs();
        let ub = b.unsigned_abs();
        let mask = 0xffff_ffff_ffff_ffffu128;
        let a0 = ua & mask;
        let a1 = ua >> 64;
        let b0 = ub & mask;
        let b1 = ub >> 64;
        let p00 = a0 * b0;
        let p01 = a0 * b1;
        let p10 = a1 * b0;
        let p11 = a1 * b1;
        let mid = (p00 >> 64) + (p01 & mask) + (p10 & mask);
        let lo = (p00 & mask) | (mid << 64);
        let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
        Self::from_u256_signed(hi, lo, neg)
    }

    fn from_i128(v: i128) -> Self {
        if v >= 0 {
            Self { hi: 0, lo: v as u128 }
        } else {
            Self { hi: -1, lo: v as u128 }
        }
    }

    fn checked_add(self, rhs: Self) -> Option<Self> {
        let (lo, carry) = self.lo.overflowing_add(rhs.lo);
        let hi = self.hi.checked_add(rhs.hi)?.checked_add(i128::from(carry))?;
        Some(Self { hi, lo })
    }

    fn checked_sub(self, rhs: Self) -> Option<Self> {
        let (lo, borrow) = self.lo.overflowing_sub(rhs.lo);
        let hi = self.hi.checked_sub(rhs.hi)?.checked_sub(i128::from(borrow))?;
        Some(Self { hi, lo })
    }

    fn abs_u256(self) -> U256 {
        if self.hi >= 0 {
            U256 {
                hi: self.hi as u128,
                lo: self.lo,
            }
        } else {
            let (nlo, borrow) = 0u128.overflowing_sub(self.lo);
            let nhi = 0u128
                .wrapping_sub(self.hi as u128)
                .wrapping_sub(u128::from(borrow));
            U256 { hi: nhi, lo: nlo }
        }
    }
}

/// Lean `ScoringDealer.checkHullPriceCert`: exact $O(k \cdot \text{dim})$ integer Carathéodory
/// convex-hull price verifier using exact 256-bit accumulation (`0` overflow for any `i128` prices
/// and payoffs). Passing this guarantees zero Dutch-book arbitrage over all worlds.
pub fn check_hull_price_cert<W, F>(
    payoff: F,
    prices: &[i128],
    max_atoms: usize,
    atoms: &[HullAtom<W>],
) -> bool
where
    F: Fn(&W, usize) -> i128,
{
    if atoms.len() > max_atoms {
        return false;
    }
    let mut mass = 0i128;
    for a in atoms {
        if a.weight == 0 {
            return false;
        }
        let Some(next) = mass.checked_add(i128::from(a.weight)) else {
            return false;
        };
        mass = next;
    }
    if mass <= 0 {
        return false;
    }
    for (j, &pj) in prices.iter().enumerate() {
        let Some(lhs) = I256::mul_i128(mass, pj) else {
            return false;
        };
        let mut rhs = I256::ZERO;
        for a in atoms {
            let Some(term) = I256::mul_i128(i128::from(a.weight), payoff(&a.world, j)) else {
                return false;
            };
            let Some(next) = rhs.checked_add(term) else {
                return false;
            };
            rhs = next;
        }
        if lhs != rhs {
            return false;
        }
    }
    true
}

/// Lean `ScoringDealer.checkHullPriceCertUlp`: exact 256-bit `< 1 ULP` Carathéodory hull verifier
/// for rounded Q62 price vectors (`|mass * prices[j] - sum_r w_r * payoff(w_r, j)| < mass`).
/// By Lean `hull_no_dutch_book_ulp`, any price vector passing this bounds Dutch-book cost deviation
/// by strictly `< 1` Q62 ULP (`2^-62`) per unit of L1 portfolio notional.
pub fn check_hull_price_cert_ulp<W, F>(
    payoff: F,
    prices: &[i128],
    max_atoms: usize,
    atoms: &[HullAtom<W>],
) -> bool
where
    F: Fn(&W, usize) -> i128,
{
    if atoms.len() > max_atoms {
        return false;
    }
    let mut mass = 0i128;
    for a in atoms {
        if a.weight == 0 {
            return false;
        }
        let Some(next) = mass.checked_add(i128::from(a.weight)) else {
            return false;
        };
        mass = next;
    }
    if mass <= 0 {
        return false;
    }
    let mass_u256 = U256::from_u128(mass as u128);
    for (j, &pj) in prices.iter().enumerate() {
        let Some(lhs) = I256::mul_i128(mass, pj) else {
            return false;
        };
        let mut rhs = I256::ZERO;
        for a in atoms {
            let Some(term) = I256::mul_i128(i128::from(a.weight), payoff(&a.world, j)) else {
                return false;
            };
            let Some(next) = rhs.checked_add(term) else {
                return false;
            };
            rhs = next;
        }
        let Some(diff) = lhs.checked_sub(rhs) else {
            return false;
        };
        if diff.abs_u256() >= mass_u256 {
            return false;
        }
    }
    true
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Hamilton (largest-remainder) rounding of `exact_num[j] / mass` where
/// `sum_j exact_num[j] == mass * Q62_ONE`:
/// - Sums identically to `Q62_ONE`;
/// - Preserves every exact quotient (`exact_num[j] % mass == 0`) with zero error;
/// - Guarantees `|mass * out[j] - exact_num[j]| < mass` (`< 1` Q62 ULP) on every coordinate.
fn round_exact_num_to_q62(exact_num: &[u128], mass: u128) -> Vec<u64> {
    let mut out = Vec::with_capacity(exact_num.len());
    let mut rems: Vec<(usize, u128)> = Vec::with_capacity(exact_num.len());
    let mut sum = 0u64;
    for (j, &num) in exact_num.iter().enumerate() {
        let q = (num / mass) as u64;
        let r = num % mass;
        out.push(q);
        sum += q;
        if r > 0 {
            rems.push((j, r));
        }
    }
    let rem_units = (Q62_ONE - sum) as usize;
    rems.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for &(j, _) in rems.iter().take(rem_units) {
        out[j] += 1;
    }
    out
}

/// Certified Carathéodory hull-projected marginal price vector over a NURBS payoff curve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HullPriceCert {
    /// Hamilton-rounded Q62 quotes summing identically to `Q62_ONE`, passing
    /// `check_hull_price_cert_ulp` (`< 1` Q62 ULP) and exact `check_hull_price_cert` whenever
    /// `exact_num[j] % mass == 0` (including single-atom / degenerate-boundary quotes).
    pub prices_q62: Vec<u64>,
    /// Unprojected raw LMSR simplex prices (for diagnostics / Dutch-book comparison).
    pub raw_simplex_q62: Vec<u64>,
    /// Carathéodory support atoms (`1..=K` active worlds with gcd-reduced positive weights summing to `mass`).
    pub atoms: Vec<HullAtom<i64>>,
    /// Exact integer mass `sum_r atoms[r].weight`.
    pub mass: u128,
    /// Exact rational numerator `sum_r atoms[r].weight * R_j(x_r)` for every leg `j`
    /// (`sum_j exact_num[j] == mass * Q62_ONE`, exact 0-residual Carathéodory hull witness).
    pub exact_num: Vec<u128>,
}

impl HullPriceCert {
    // Each checker visits every coordinate of every atom. Evaluate each spline row only once.
    fn payoff_atoms(&self, spec: &NurbsSpec, width: usize) -> Option<Vec<HullAtom<Vec<u64>>>> {
        if width != spec.legs() || self.atoms.len() > width || !spec.sound() {
            return None;
        }
        Some(self.atoms.iter().map(|a| HullAtom {
            world: spec.basis(a.world),
            weight: a.weight,
        }).collect())
    }

    /// Verify the exact zero-residual rational Carathéodory hull identity (`exact_num / (mass * Q62_ONE)`).
    pub fn verify_exact(&self, spec: &NurbsSpec) -> bool {
        let Ok(mass_i128) = i128::try_from(self.mass) else {
            return false;
        };
        let Ok(exact_num_i128) = self
            .exact_num
            .iter()
            .map(|&v| i128::try_from(v))
            .collect::<Result<Vec<_>, _>>()
        else {
            return false;
        };
        if mass_i128.checked_mul(i128::from(Q62_ONE)).is_none()
            || self.mass != self.atoms.iter().map(|a| u128::from(a.weight)).sum::<u128>()
        {
            return false;
        }
        let Some(rows) = self.payoff_atoms(spec, self.exact_num.len()) else { return false };
        check_hull_price_cert(
            |row, j| mass_i128 * i128::from(row[j]),
            &exact_num_i128,
            spec.legs(),
            &rows,
        )
    }

    /// Verify that the exposed Q62 quotes `prices_q62` pass `< 1` ULP Carathéodory hull certification
    /// (`check_hull_price_cert_ulp`).
    pub fn verify_q62_ulp(&self, spec: &NurbsSpec) -> bool {
        let Some(rows) = self.payoff_atoms(spec, self.prices_q62.len()) else { return false };
        let prices_i128: Vec<i128> = self.prices_q62.iter().map(|&v| i128::from(v)).collect();
        check_hull_price_cert_ulp(
            |row, j| i128::from(row[j]),
            &prices_i128,
            spec.legs(),
            &rows,
        )
    }

    /// Verify that the exposed Q62 quotes `prices_q62` pass exact zero-residual `check_hull_price_cert`.
    pub fn verify_q62_exact(&self, spec: &NurbsSpec) -> bool {
        let Some(rows) = self.payoff_atoms(spec, self.prices_q62.len()) else { return false };
        let prices_i128: Vec<i128> = self.prices_q62.iter().map(|&v| i128::from(v)).collect();
        check_hull_price_cert(
            |row, j| i128::from(row[j]),
            &prices_i128,
            spec.legs(),
            &rows,
        )
    }
}

/// Minimal exact arbitrary-precision signed integer (little-endian base-`2^64` limbs, `0` floats,
/// `0` external crates) used exclusively for exact fraction-free Carathéodory nullspace reduction.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BigInt {
    neg: bool,
    limbs: Vec<u64>,
}

impl BigInt {
    fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    fn one() -> Self {
        Self {
            neg: false,
            limbs: vec![1],
        }
    }

    fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self {
                neg: false,
                limbs: vec![v],
            }
        }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn is_neg(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    fn negate(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }

    fn cmp_limbs(a: &[u64], b: &[u64]) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match a.len().cmp(&b.len()) {
            Ordering::Equal => {
                for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
                    match x.cmp(&y) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    fn add_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let av = u128::from(a.get(i).copied().unwrap_or(0));
            let bv = u128::from(b.get(i).copied().unwrap_or(0));
            let sum = av + bv + carry;
            out.push(sum as u64);
            carry = sum >> 64;
        }
        if carry > 0 {
            out.push(carry as u64);
        }
        out
    }

    /// Precondition: `cmp_limbs(a, b) != Less`.
    fn sub_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i128;
        for i in 0..a.len() {
            let av = i128::from(a[i]);
            let bv = i128::from(b.get(i).copied().unwrap_or(0));
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += 1i128 << 64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u64);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_limbs(a: &[u64], b: &[u64]) -> Vec<u64> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &bv) in b.iter().enumerate() {
                let prod = u128::from(av) * u128::from(bv) + u128::from(out[i + j]) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + b.len()] = (u128::from(out[i + b.len()]) + carry) as u64;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn bit_len_limbs(a: &[u64]) -> usize {
        match a.last() {
            None => 0,
            Some(&top) => (a.len() - 1) * 64 + (64 - top.leading_zeros() as usize),
        }
    }

    fn bit_len(&self) -> usize {
        Self::bit_len_limbs(&self.limbs)
    }

    fn shl1_add_bit(limbs: &mut Vec<u64>, bit: u64) {
        let mut carry = bit;
        for w in limbs.iter_mut() {
            let next_carry = *w >> 63;
            *w = (*w << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            limbs.push(carry);
        }
    }

    /// Exact unsigned binary long division on little-endian `u64` limbs (`b` must be non-empty).
    fn div_rem_limbs(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
        use std::cmp::Ordering;
        debug_assert!(!b.is_empty());
        if Self::cmp_limbs(a, b) == Ordering::Less {
            return (Vec::new(), a.to_vec());
        }
        let bits = Self::bit_len_limbs(a);
        let mut q = vec![0u64; a.len()];
        let mut rem: Vec<u64> = Vec::with_capacity(b.len() + 1);
        for bit in (0..bits).rev() {
            let b_in = (a[bit / 64] >> (bit % 64)) & 1;
            Self::shl1_add_bit(&mut rem, b_in);
            if Self::cmp_limbs(&rem, b) != Ordering::Less {
                rem = Self::sub_limbs(&rem, b);
                q[bit / 64] |= 1u64 << (bit % 64);
            }
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        while rem.last() == Some(&0) {
            rem.pop();
        }
        (q, rem)
    }

    fn add(&self, rhs: &Self) -> Self {
        use std::cmp::Ordering;
        if self.neg == rhs.neg {
            let mut out = Self {
                neg: self.neg,
                limbs: Self::add_limbs(&self.limbs, &rhs.limbs),
            };
            out.normalize();
            out
        } else {
            match Self::cmp_limbs(&self.limbs, &rhs.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut out = Self {
                        neg: self.neg,
                        limbs: Self::sub_limbs(&self.limbs, &rhs.limbs),
                    };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = Self {
                        neg: rhs.neg,
                        limbs: Self::sub_limbs(&rhs.limbs, &self.limbs),
                    };
                    out.normalize();
                    out
                }
            }
        }
    }

    fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.negate())
    }

    fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = Self {
            neg: self.neg ^ rhs.neg,
            limbs: Self::mul_limbs(&self.limbs, &rhs.limbs),
        };
        out.normalize();
        out
    }

    fn div_exact(&self, rhs: &Self) -> Self {
        debug_assert!(!rhs.is_zero());
        if self.is_zero() {
            return Self::zero();
        }
        if rhs.limbs.as_slice() == [1] {
            return if rhs.neg { self.negate() } else { self.clone() };
        }
        let (q, r) = Self::div_rem_limbs(&self.limbs, &rhs.limbs);
        debug_assert!(r.is_empty(), "BigInt::div_exact non-zero remainder");
        let mut out = Self {
            neg: self.neg ^ rhs.neg,
            limbs: q,
        };
        out.normalize();
        out
    }

    fn trailing_zeros(&self) -> usize {
        for (i, &w) in self.limbs.iter().enumerate() {
            if w != 0 {
                return i * 64 + w.trailing_zeros() as usize;
            }
        }
        0
    }

    fn shr(&self, shift: usize) -> Self {
        let limb_shift = shift / 64;
        let bit_shift = shift % 64;
        if limb_shift >= self.limbs.len() {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.limbs.len() - limb_shift);
        for i in limb_shift..self.limbs.len() {
            let lo = self.limbs[i] >> bit_shift;
            let hi = if bit_shift > 0 && i + 1 < self.limbs.len() {
                self.limbs[i + 1] << (64 - bit_shift)
            } else {
                0
            };
            out.push(lo | hi);
        }
        let mut res = Self {
            neg: self.neg,
            limbs: out,
        };
        res.normalize();
        res
    }

    fn to_u64_checked(&self) -> Option<u64> {
        if self.neg {
            return None;
        }
        match self.limbs.as_slice() {
            [] => Some(0),
            [v] => Some(*v),
            _ => None,
        }
    }
}

fn strip_common_twos(xs: &mut [BigInt]) {
    let mut min_tz: Option<usize> = None;
    for x in xs.iter() {
        if !x.is_zero() {
            let tz = x.trailing_zeros();
            min_tz = Some(min_tz.map_or(tz, |m| m.min(tz)));
            if min_tz == Some(0) {
                return;
            }
        }
    }
    if let Some(tz) = min_tz {
        if tz > 0 {
            for x in xs.iter_mut() {
                if !x.is_zero() {
                    *x = x.shr(tz);
                }
            }
        }
    }
}

/// Find a non-zero integer nullspace vector `v[0..r]` (`r = k + 1`) satisfying
/// `sum_{c=0}^{r-1} v[c] * cols[c][j] == 0` for all `j = 0..k-1` via exact fraction-free
/// Bareiss Gauss–Jordan elimination over [`BigInt`] (Sylvester's determinant identity keeps
/// every intermediate `O(k * 62)` bits, with all pivots sharing one common determinant `D`).
fn find_nullspace_vector(cols: &[&[u64]], k: usize) -> Option<Vec<BigInt>> {
    let r = cols.len();
    if r <= k {
        return None;
    }
    let mut mat: Vec<Vec<BigInt>> = (0..k)
        .map(|row| (0..r).map(|c| BigInt::from_u64(cols[c][row])).collect())
        .collect();

    let mut pivot_cols: Vec<usize> = Vec::with_capacity(k);
    let mut prev_piv = BigInt::one();
    let mut cur_row = 0usize;
    for col in 0..r {
        if cur_row >= k {
            break;
        }
        let Some(p) = (cur_row..k).find(|&row| !mat[row][col].is_zero()) else {
            continue;
        };
        if p != cur_row {
            mat.swap(cur_row, p);
        }
        let piv = mat[cur_row][col].clone();
        for row in 0..k {
            if row == cur_row {
                continue;
            }
            let f = mat[row][col].clone();
            for c in 0..r {
                let a = mat[row][c].mul(&piv);
                let b = mat[cur_row][c].mul(&f);
                mat[row][c] = a.sub(&b).div_exact(&prev_piv);
            }
        }
        prev_piv = piv;
        pivot_cols.push(col);
        cur_row += 1;
    }

    let free_col = (0..r).find(|c| !pivot_cols.contains(c))?;
    let mut v = vec![BigInt::zero(); r];
    v[free_col] = prev_piv;
    for (row, &pcol) in pivot_cols.iter().enumerate() {
        v[pcol] = mat[row][free_col].negate();
    }
    strip_common_twos(&mut v);
    if v.iter().all(BigInt::is_zero) {
        return None;
    }
    Some(v)
}

/// Genuine Carathéodory reduction: reduces any `M`-atom positive mixture
/// `sum_{m=0}^{M-1} w_m * R(x_m)` (`sum_j R_j(x) = Q62_ONE`) down to `<= legs` positive atoms
/// via Bareiss nullspace elimination while rescaling active weights back to `<= 62` bits after
/// each step. Rescaling can round small weights down.
fn caratheodory_reduce(
    xs: &[i64],
    payoffs: &[Vec<u64>],
    boltzmann: &[u64],
    legs: usize,
) -> Option<Vec<(i64, BigInt)>> {
    // Equal payoff rows share their first world. Add their full weights before any rescaling.
    let mut grouped = std::collections::BTreeMap::<&[u64], usize>::new();
    let mut active: Vec<(i64, &[u64], BigInt)> = Vec::new();
    for ((&x, pay), &weight) in xs.iter().zip(payoffs).zip(boltzmann) {
        if weight == 0 {
            continue;
        }
        let row = pay.as_slice();
        let idx = *grouped.entry(row).or_insert_with(|| {
            active.push((x, row, BigInt::zero()));
            active.len() - 1
        });
        active[idx].2 = active[idx].2.add(&BigInt::from_u64(weight));
    }
    drop(grouped);
    if active.is_empty() {
        return None;
    }
    while active.len() > legs {
        let r = legs + 1;
        let col_refs: Vec<&[u64]> = active[..r].iter().map(|a| a.1).collect();
        let mut v = find_nullspace_vector(&col_refs, legs)?;
        if !v.iter().any(BigInt::is_neg) {
            for x in &mut v {
                *x = x.negate();
            }
        }
        // Choose step `alpha = min_{v_i < 0} (w_i / (-v_i))` via exact cross-multiplication.
        let mut best_idx: Option<usize> = None;
        for i in 0..r {
            if !v[i].is_neg() {
                continue;
            }
            let neg_vi = v[i].negate();
            let better = match best_idx {
                None => true,
                Some(bi) => {
                    let neg_vb = v[bi].negate();
                    let lhs = active[i].2.mul(&neg_vb);
                    let rhs = active[bi].2.mul(&neg_vi);
                    BigInt::cmp_limbs(&lhs.limbs, &rhs.limbs) == std::cmp::Ordering::Less
                }
            };
            if better {
                best_idx = Some(i);
            }
        }
        let i_star = best_idx?;
        let num = active[i_star].2.clone();
        let den = v[i_star].negate();
        for i in 0..r {
            let term1 = active[i].2.mul(&den);
            let term2 = v[i].mul(&num);
            active[i].2 = term1.add(&term2);
        }
        for a in active[r..].iter_mut() {
            a.2 = a.2.mul(&den);
        }
        active.retain(|a| !a.2.is_zero());
        let max_bits = active.iter().map(|a| a.2.bit_len()).max().unwrap_or(0);
        if max_bits > 62 {
            let shift = max_bits - 62;
            for a in &mut active {
                a.2 = a.2.shr(shift);
            }
            active.retain(|a| !a.2.is_zero());
        }
    }
    Some(active.into_iter().map(|(x, _, w)| (x, w)).collect())
}

/// Project dealer inventory onto the NURBS convex hull `conv{ R(x_m) }` with at most `K`
/// Carathéodory support atoms. Reduce the full grid, drop zero-quantized tail atoms and
/// gcd-reduce weights. For this reduced mixture return both the exact rational
/// hull witness (`exact_num / mass`, zero residual) and Hamilton-rounded `prices_q62` (strictly
/// `< 1` Q62 ULP on every leg, exact whenever divisible).
pub fn project_and_certify_hull_prices(
    spec: &NurbsSpec,
    b: u64,
    inventory: &[u64],
    sample_states: &[i64],
) -> Result<HullPriceCert, ScoringDealerError> {
    if !spec.sound() {
        return Err(ScoringDealerError::InvalidNurbsSpec);
    }
    let legs = spec.legs();
    if inventory.len() != legs {
        return Err(ScoringDealerError::LengthMismatch {
            expected: legs,
            got: inventory.len(),
        });
    }
    if b == 0 || b > Q62_ONE || sample_states.is_empty() {
        return Err(ScoringDealerError::InvalidParameters);
    }
    let raw_simplex_q62 = prices_of(b, Q62_ONE, inventory)?;

    // Deduplicate and sort sample states plus knot breakpoints inside domain.
    let lo = spec.knots[spec.degree as usize];
    let hi = spec.knots[legs];
    let mut xs: Vec<i64> = sample_states
        .iter()
        .copied()
        .chain(spec.knots.iter().copied().filter(|&k| k >= lo && k <= hi))
        .map(|x| x.clamp(lo, hi))
        .collect();
    xs.sort_unstable();
    xs.dedup();

    let payoffs: Vec<Vec<u64>> = xs.iter().map(|&x| spec.basis(x)).collect();
    let grid_inv: Vec<u64> = payoffs
        .iter()
        .map(|pay| state_inventory(pay, inventory))
        .collect::<Result<_, _>>()?;
    let boltzmann = exponentials(b, &grid_inv);

    // Reduce all M states to at most K support atoms.
    let reduced = caratheodory_reduce(&xs, &payoffs, &boltzmann, legs)
        .ok_or(ScoringDealerError::InvalidHullCertificate)?;

    // Quantize exact `BigInt` Carathéodory weights uniformly so `mass * Q62_ONE` fits cleanly in
    // `i128` regardless of `legs`, dropping zero-quantized tail atoms and gcd-reducing.
    let per_atom_cap = ((1u128 << 62) / reduced.len().max(1) as u128).max(1) as u64;
    let cap_bits = (64 - per_atom_cap.leading_zeros()) as usize;
    let max_bits = reduced.iter().map(|(_, w)| w.bit_len()).max().unwrap_or(1);
    let mut shift = max_bits.saturating_sub(cap_bits);
    while reduced
        .iter()
        .any(|(_, w)| w.shr(shift).to_u64_checked().map_or(true, |v| v > per_atom_cap))
    {
        shift += 1;
    }

    let mut atoms: Vec<HullAtom<i64>> = reduced
        .iter()
        .filter_map(|(world, w)| {
            let q = w.shr(shift).to_u64_checked().unwrap_or(0);
            (q > 0).then_some(HullAtom {
                world: *world,
                weight: q,
            })
        })
        .collect();
    if atoms.is_empty() {
        let best_world = reduced
            .iter()
            .max_by(|a, b| BigInt::cmp_limbs(&a.1.limbs, &b.1.limbs))
            .map(|(w, _)| *w)
            .unwrap_or(xs[0]);
        atoms.push(HullAtom {
            world: best_world,
            weight: 1,
        });
    }
    let g = atoms.iter().fold(0u64, |acc, a| gcd_u64(acc, a.weight)).max(1);
    for a in &mut atoms {
        a.weight /= g;
    }

    let mass: u128 = atoms.iter().map(|a| u128::from(a.weight)).sum();
    let mut exact_num = vec![0u128; legs];
    for a in &atoms {
        let pay = spec.basis(a.world);
        for j in 0..legs {
            exact_num[j] = exact_num[j]
                .checked_add(u128::from(a.weight) * u128::from(pay[j]))
                .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
        }
    }
    let prices_q62 = round_exact_num_to_q62(&exact_num, mass);

    let cert = HullPriceCert {
        prices_q62,
        raw_simplex_q62,
        atoms,
        mass,
        exact_num,
    };
    if !cert.verify_exact(spec) || !cert.verify_q62_ulp(spec) {
        return Err(ScoringDealerError::InvalidHullCertificate);
    }

    Ok(cert)
}

// ============================================================================
// 4. `κG + κ'R` Wash-Invariant Risk-Dispersion Fee (`score_v2_q`)
// ============================================================================

/// Naive gross flow `sum_i a_i` (vulnerable to complete-set wash inflation).
pub fn score_v1(a: &[u64]) -> u128 {
    a.iter().map(|&x| u128::from(x)).sum()
}

/// Wash-invariant quotient score `sum_i (a_i - min(a))` (`PanZk.Zkvm.ScoringDealer.scoreV2Q`).
pub fn score_v2_q(a: &[u64]) -> u128 {
    let Some(&m) = a.iter().min() else {
        return 0;
    };
    a.iter().map(|&x| u128::from(x - m)).sum()
}

/// Exact 256-bit gross directional dispersion `G = floor((1/K) * sum_i |K * dq_i - sum(dq)|)`
/// with zero intermediate `i128`/`u128` overflow for any slice `dq`.
fn gross_dispersion_u256(dq: &[i128]) -> Result<U256, ScoringDealerError> {
    if dq.is_empty() {
        return Ok(U256::ZERO);
    }
    let k_u128 = dq.len() as u128;
    let k_i128 = i128::try_from(k_u128).map_err(|_| ScoringDealerError::ArithmeticOutOfBounds)?;
    let mut sum = I256::ZERO;
    for &d in dq {
        sum = sum
            .checked_add(I256::from_i128(d))
            .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    }
    let mut scaled_l1 = U256::ZERO;
    for &d in dq {
        let kd = I256::mul_i128(k_i128, d).ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
        let diff = kd
            .checked_sub(sum)
            .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
        scaled_l1 = scaled_l1
            .checked_add(diff.abs_u256())
            .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    }
    Ok(scaled_l1.div_u128(k_u128))
}

/// Gross directional dispersion `G = (1/K) * sum_i |K * dq_i - sum(dq)|` (`grossDispersion`).
/// Computes exact 256-bit arithmetic internally and saturates to `u128::MAX` if `G > u128::MAX`
/// (never wraps to `0`).
pub fn gross_dispersion(dq: &[i128]) -> u128 {
    match gross_dispersion_u256(dq) {
        Ok(v) if v.hi == 0 => v.lo,
        _ => u128::MAX,
    }
}

/// Strand residual span `R = max_i dq_i - min_i dq_i` (`strandResidualSpan`).
pub fn strand_residual_span(dq: &[i128]) -> u128 {
    let (Some(&min_d), Some(&max_d)) = (dq.iter().min(), dq.iter().max()) else {
        return 0;
    };
    max_d.abs_diff(min_d)
}

/// Wash-invariant risk-dispersion fee `(kappa * G + kappa_prime * R) / bps_denom` (`dispersionFee`).
/// Uses exact 256-bit arithmetic internally so extreme `i128` leg deltas can never wrap to a `0` fee.
/// Adding any signed complete set `(c, c, ..., c)` to `dq` leaves `fee` identically unchanged.
pub fn dispersion_fee(
    kappa: u64,
    kappa_prime: u64,
    bps_denom: u64,
    dq: &[i128],
) -> Result<u64, ScoringDealerError> {
    if bps_denom == 0 {
        return Err(ScoringDealerError::InvalidParameters);
    }
    let g = gross_dispersion_u256(dq)?;
    let r = U256::from_u128(strand_residual_span(dq));
    let term_g = g
        .checked_mul_u128(u128::from(kappa))
        .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    let term_r = r
        .checked_mul_u128(u128::from(kappa_prime))
        .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    let num = term_g
        .checked_add(term_r)
        .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
    let q = num.div_u128(u128::from(bps_denom));
    if q.hi != 0 {
        return Err(ScoringDealerError::ArithmeticOutOfBounds);
    }
    u64::try_from(q.lo).map_err(|_| ScoringDealerError::ArithmeticOutOfBounds)
}

// ============================================================================
// 5. Keyless `ScoringDealer` State Machine, `DRGRIGHT/v1` Legs & `"SSQMOSVK1"` VK
// ============================================================================

/// Standard categorical basis state table (`K` identity rows with `Q62_ONE` on the diagonal).
pub fn identity_states_q62(outcome_count: usize) -> Vec<Vec<u64>> {
    (0..outcome_count)
        .map(|m| {
            let mut row = vec![0u64; outcome_count];
            row[m] = Q62_ONE;
            row
        })
        .collect()
}

/// Pro-rata failure payoff row `[floor(2^62 / K), ...]` summing identically to `Q62_ONE`.
pub fn even_failure_state_q62(outcome_count: usize) -> Vec<u64> {
    if outcome_count == 0 {
        return Vec::new();
    }
    let k = outcome_count as u64;
    let base = Q62_ONE / k;
    let mut row = vec![base; outcome_count];
    row[0] += Q62_ONE - base * k;
    row
}

/// Explicit Q62 state payoff matrix for a NURBS market evaluated over `sample_states` plus all
/// knot breakpoints in the active domain (and optionally the even pro-rata failure row).
pub fn nurbs_states_q62(
    spec: &NurbsSpec,
    sample_states: &[i64],
    include_failure_state: bool,
) -> Result<Vec<Vec<u64>>, ScoringDealerError> {
    if !spec.sound() {
        return Err(ScoringDealerError::InvalidNurbsSpec);
    }
    if sample_states.is_empty() {
        return Err(ScoringDealerError::InvalidParameters);
    }
    let d = spec.degree as usize;
    let legs = spec.legs();
    let lo = spec.knots[d];
    let hi = spec.knots[legs];
    let mut xs: Vec<i64> = sample_states
        .iter()
        .copied()
        .chain(spec.knots.iter().copied().filter(|&k| k >= lo && k <= hi))
        .map(|x| x.clamp(lo, hi))
        .collect();
    xs.sort_unstable();
    xs.dedup();
    let mut states: Vec<Vec<u64>> = xs.into_iter().map(|x| spec.basis(x)).collect();
    if include_failure_state {
        states.push(even_failure_state_q62(legs));
    }
    Ok(states)
}

/// Keyless bounded-loss `ScoringDealer` state (`PanZk.Zkvm.ScoringDealer.DealerState`),
/// priced strictly over explicit Q62 state payoffs (`hull_lmsr_value`) so smooth degree `>= 2`
/// NURBS legs can never be Dutch-booked by off-hull simplex quotes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScoringDealerState {
    pub b: u64,
    pub cash: i128,
    pub inventory: Vec<u64>,
    /// Explicit Q62 state payoff rows (`M >= 1` rows, each of length `K` summing to `Q62_ONE`).
    pub states: Vec<Vec<u64>>,
    pub kappa_bps: u64,
    pub kappa_prime_bps: u64,
}

/// One proposed dealer fill (`debit > 0` when the dealer pays net pre-fee cash; `fee >= 0` is
/// always collected by the dealer on top of the LMSR potential delta).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScoringDealerFill {
    pub receive: Vec<u64>,
    pub deliver: Vec<u64>,
    pub debit: i128,
    pub fee: u64,
}

impl ScoringDealerFill {
    /// Signed net trader leg deltas `deliver[i] - receive[i]`.
    pub fn net_delta_legs(&self) -> Vec<i128> {
        self.deliver
            .iter()
            .zip(&self.receive)
            .map(|(&del, &rec)| i128::from(del) - i128::from(rec))
            .collect()
    }
}

impl ScoringDealerState {
    /// Found a keyless categorical `ScoringDealer` over `outcome_count` disjoint states
    /// (`states = identity_states_q62(outcome_count)`, exact subsidy `subsidy_of(b, outcome_count)`).
    pub fn founded(
        b: u64,
        deposit: i128,
        outcome_count: usize,
        kappa_bps: u64,
        kappa_prime_bps: u64,
    ) -> Result<Self, ScoringDealerError> {
        if outcome_count == 0 {
            return Err(ScoringDealerError::InvalidParameters);
        }
        Self::founded_with_states(
            b,
            deposit,
            identity_states_q62(outcome_count),
            kappa_bps,
            kappa_prime_bps,
        )
    }

    /// Found a keyless hull-projected `ScoringDealer` over an explicit `M`-state Q62 payoff matrix
    /// (every row must have equal positive length `K` and sum identically to `Q62_ONE`; exact
    /// loss bound is `subsidy_of(b, M)`).
    pub fn founded_with_states(
        b: u64,
        deposit: i128,
        states: Vec<Vec<u64>>,
        kappa_bps: u64,
        kappa_prime_bps: u64,
    ) -> Result<Self, ScoringDealerError> {
        if b == 0 || b > Q62_ONE || states.is_empty() {
            return Err(ScoringDealerError::InvalidParameters);
        }
        let legs = states[0].len();
        if legs == 0 {
            return Err(ScoringDealerError::EmptyInventory);
        }
        for row in &states {
            if row.len() != legs {
                return Err(ScoringDealerError::LengthMismatch {
                    expected: legs,
                    got: row.len(),
                });
            }
            let sum = row
                .iter()
                .try_fold(0u64, |acc, &x| acc.checked_add(x))
                .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
            if sum != Q62_ONE {
                return Err(ScoringDealerError::InvalidParameters);
            }
        }
        let state = Self {
            b,
            cash: deposit,
            inventory: vec![0u64; legs],
            states,
            kappa_bps,
            kappa_prime_bps,
        };
        let pot = state.potential()?;
        if pot < 0 {
            return Err(ScoringDealerError::Insolvent {
                cash: deposit,
                potential: pot,
            });
        }
        Ok(state)
    }

    /// Found a keyless hull-projected `ScoringDealer` directly on a NURBS payoff curve over
    /// `sample_states` (plus knot breakpoints and optional even failure state), closing degree `>= 2`
    /// B-spline Dutch-book arbitrage at the potential layer.
    pub fn founded_nurbs(
        spec: &NurbsSpec,
        b: u64,
        deposit: i128,
        sample_states: &[i64],
        include_failure_state: bool,
        kappa_bps: u64,
        kappa_prime_bps: u64,
    ) -> Result<Self, ScoringDealerError> {
        let states = nurbs_states_q62(spec, sample_states, include_failure_state)?;
        Self::founded_with_states(b, deposit, states, kappa_bps, kappa_prime_bps)
    }

    pub fn leg_count(&self) -> usize {
        self.inventory.len()
    }

    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    /// Exact maximum founding subsidy `ceil(b * L̂(M * 2^62) / 2^62)` for `M = self.states.len()`.
    pub fn subsidy(&self) -> Result<u64, ScoringDealerError> {
        subsidy_of(self.b, self.states.len())
    }

    /// Hull-projected LMSR potential `cash + hull_lmsr_value(b, states, inventory)`.
    pub fn potential(&self) -> Result<i128, ScoringDealerError> {
        self.cash
            .checked_add(hull_lmsr_value(self.b, &self.states, &self.inventory)?)
            .ok_or(ScoringDealerError::ArithmeticOutOfBounds)
    }

    // Quotes and fills must both be representable as cash and as a post-fill potential.
    fn cash_after(&self, debit: i128, fee: u64, cur_pot: i128, w_after: i128) -> Result<i128, ScoringDealerError> {
        let effective = debit.checked_sub(i128::from(fee)).ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
        if effective > self.cash {
            return Err(ScoringDealerError::Insolvent { cash: self.cash, potential: cur_pot });
        }
        let cash = self.cash.checked_sub(effective).ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
        cash.checked_add(w_after).ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
        Ok(cash)
    }

    /// Dealer wealth if categorical leg `leg` pays `1` and all others pay `0`.
    pub fn wealth(&self, leg: usize) -> Result<i128, ScoringDealerError> {
        let held = *self
            .inventory
            .get(leg)
            .ok_or(ScoringDealerError::LengthMismatch {
                expected: self.inventory.len(),
                got: leg + 1,
            })?;
        Ok(self.cash + i128::from(held))
    }

    /// Dealer wealth in explicit hull state `state_idx`.
    pub fn wealth_at_state(&self, state_idx: usize) -> Result<i128, ScoringDealerError> {
        let row = self
            .states
            .get(state_idx)
            .ok_or(ScoringDealerError::LengthMismatch {
                expected: self.states.len(),
                got: state_idx + 1,
            })?;
        Ok(self.cash + i128::from(state_inventory(row, &self.inventory)?))
    }

    /// Dealer wealth at an arbitrary Q62 payoff vector `pay_q62` summing to `Q62_ONE`.
    pub fn wealth_at_payoff(&self, pay_q62: &[u64]) -> Result<i128, ScoringDealerError> {
        Ok(self.cash + i128::from(state_inventory(pay_q62, &self.inventory)?))
    }

    /// Pro-rata failure wealth `cash + floor(sum(inv) / K)` (`failure_wealth_ge_potential`).
    pub fn failure_wealth(&self) -> Result<i128, ScoringDealerError> {
        if self.inventory.is_empty() {
            return Err(ScoringDealerError::EmptyInventory);
        }
        let sum: i128 = self.inventory.iter().map(|&v| i128::from(v)).sum();
        Ok(self.cash + sum.div_euclid(self.inventory.len() as i128))
    }

    /// Compute the exact tightest admissible keyless fill quote for `(receive, deliver)`:
    /// `debit = W_hull(next) - W_hull(cur)` (pre-fee) and `fee = dispersion_fee(...)`.
    pub fn quote_fill(
        &self,
        receive: Vec<u64>,
        deliver: Vec<u64>,
    ) -> Result<ScoringDealerFill, ScoringDealerError> {
        let k = self.inventory.len();
        if receive.len() != k {
            return Err(ScoringDealerError::LengthMismatch {
                expected: k,
                got: receive.len(),
            });
        }
        if deliver.len() != k {
            return Err(ScoringDealerError::LengthMismatch {
                expected: k,
                got: deliver.len(),
            });
        }
        let mut next_inv = Vec::with_capacity(k);
        for i in 0..k {
            let avail = self.inventory[i]
                .checked_add(receive[i])
                .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
            if deliver[i] > avail {
                return Err(ScoringDealerError::InsufficientInventory {
                    leg: i,
                    available: avail,
                    deliver: deliver[i],
                });
            }
            next_inv.push(avail - deliver[i]);
        }
        if !next_inv.contains(&0) {
            return Err(ScoringDealerError::NotNormalized);
        }
        let cur_pot = self.potential()?;
        if cur_pot < 0 {
            return Err(ScoringDealerError::Insolvent {
                cash: self.cash,
                potential: cur_pot,
            });
        }
        let w_before = cur_pot - self.cash;
        let w_after = hull_lmsr_value(self.b, &self.states, &next_inv)?;
        let delta_legs: Vec<i128> = deliver
            .iter()
            .zip(&receive)
            .map(|(&del, &rec)| i128::from(del) - i128::from(rec))
            .collect();
        let fee = dispersion_fee(self.kappa_bps, self.kappa_prime_bps, FEE_BPS_DENOM, &delta_legs)?;
        let debit = w_after - w_before;
        self.cash_after(debit, fee, cur_pot, w_after)?;
        Ok(ScoringDealerFill {
            receive,
            deliver,
            debit,
            fee,
        })
    }

    /// Keyless deterministic transition check (`FillWithFee.admissible` + `solvent`):
    /// verifies inventory deliverability, normalization, `κG + κ'R` fee floor, hull-projected
    /// potential monotonicity (`debit <= W_hull(next) - W_hull(cur)` so the fee is collected
    /// strictly on top of the hull curve and cannot be laundered out of `debit`), and solvency
    /// with zero house signature.
    pub fn apply_fill(&self, fill: &ScoringDealerFill) -> Result<Self, ScoringDealerError> {
        let k = self.inventory.len();
        if fill.receive.len() != k {
            return Err(ScoringDealerError::LengthMismatch {
                expected: k,
                got: fill.receive.len(),
            });
        }
        if fill.deliver.len() != k {
            return Err(ScoringDealerError::LengthMismatch {
                expected: k,
                got: fill.deliver.len(),
            });
        }
        let cur_pot = self.potential()?;
        if cur_pot < 0 {
            return Err(ScoringDealerError::Insolvent {
                cash: self.cash,
                potential: cur_pot,
            });
        }

        let mut next_inv = Vec::with_capacity(k);
        for i in 0..k {
            let avail = self.inventory[i]
                .checked_add(fill.receive[i])
                .ok_or(ScoringDealerError::ArithmeticOutOfBounds)?;
            if fill.deliver[i] > avail {
                return Err(ScoringDealerError::InsufficientInventory {
                    leg: i,
                    available: avail,
                    deliver: fill.deliver[i],
                });
            }
            next_inv.push(avail - fill.deliver[i]);
        }
        if !next_inv.contains(&0) {
            return Err(ScoringDealerError::NotNormalized);
        }

        let req_fee = dispersion_fee(
            self.kappa_bps,
            self.kappa_prime_bps,
            FEE_BPS_DENOM,
            &fill.net_delta_legs(),
        )?;
        if fill.fee < req_fee {
            return Err(ScoringDealerError::InsufficientFee {
                got: fill.fee,
                required: req_fee,
            });
        }

        let w_before = cur_pot - self.cash;
        let w_after = hull_lmsr_value(self.b, &self.states, &next_inv)?;
        if fill.debit > w_after - w_before {
            return Err(ScoringDealerError::PotentialDecreased {
                before: w_before,
                after: w_after,
                effective_debit: fill.debit,
            });
        }
        let next_cash = self.cash_after(fill.debit, fill.fee, cur_pot, w_after)?;
        Ok(Self {
            b: self.b,
            cash: next_cash,
            inventory: next_inv,
            states: self.states.clone(),
            kappa_bps: self.kappa_bps,
            kappa_prime_bps: self.kappa_prime_bps,
        })
    }
}

/// Derive the `"DRGRIGHT/v1"` bearer sub-asset id (`SolanaSquaredL2.subAsset`) for `(home, kind)`.
pub fn derive_drg_right_sub_asset(home: &[u8; 50], kind: u64) -> u64 {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(DRG_RIGHT_TAG);
    ts.absorb(home);
    ts.absorb(&kind.to_le_bytes());
    let mut out = [0u8; 8];
    ts.squeeze(&mut out);
    u64::from_le_bytes(out) | (1u64 << 63)
}

/// Derived `"DRGRIGHT/v1"` bearer sub-asset id for claim leg `leg` of a `ScoringDealer` at `home`.
pub fn dealer_leg_sub_asset(home: &[u8; 50], leg: u64) -> u64 {
    derive_drg_right_sub_asset(home, leg)
}

/// Canonical `"SSQMOSVK1"` Mosaic VK digest (`PanZk.Zkvm.ScoringDealer.mosaicVkDigest`):
/// `TurboSHAKE256(len_le64("SSQMOSVK1") || "SSQMOSVK1" || len_le64(subcube) || subcube || len_le64(gbf) || gbf, 0x1F, 50)`.
pub fn mosaic_vk_digest(mosaic_subcube_desc: &[u8], gbf_structure_root: &[u8]) -> [u8; 50] {
    digest50_framed(MOSAIC_VK_TAG, &[mosaic_subcube_desc, gbf_structure_root])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hull_projection_keeps_small_weights_and_combines_equal_rows() {
        assert_eq!(prices_of(1, Q62_ONE, &[0, 0]), Ok(vec![Q62_ONE / 2; 2]));
        let line = NurbsSpec::clamped(0, 1, &[], 1, None);
        let cert = project_and_certify_hull_prices(&line, 1, &[0, 31], &[0, 1]).unwrap();
        assert_eq!(cert.atoms.len(), 2);
        assert_eq!(cert.prices_q62[1], (1u64 << 31) - 1);
        let constant = NurbsSpec::clamped(0, 4095, &[], 0, None);
        let grid: Vec<_> = (0..4096).collect();
        let cert = project_and_certify_hull_prices(&constant, 1, &[0], &grid).unwrap();
        assert_eq!(cert.atoms, vec![HullAtom { world: 0, weight: 1 }]);
        assert_eq!(cert.prices_q62, [Q62_ONE]);
        assert!(cert.verify_q62_exact(&constant));
    }

    #[test]
    fn quote_and_fill_refuse_unrepresentable_cash_or_potential() {
        let dealer = ScoringDealerState::founded(1, i128::MAX, 2, 0, 100).unwrap();
        let fill = ScoringDealerFill { receive: vec![200, 0], deliver: vec![0, 0], debit: 1, fee: 2 };
        assert_eq!(dealer.quote_fill(fill.receive.clone(), fill.deliver.clone()), Err(ScoringDealerError::ArithmeticOutOfBounds));
        assert_eq!(dealer.apply_fill(&fill), Err(ScoringDealerError::ArithmeticOutOfBounds));
        let mut hull = ScoringDealerState::founded_with_states(1, i128::MAX, vec![vec![Q62_ONE, 0]], 0, 100).unwrap();
        assert_eq!(hull.quote_fill(vec![200, 0], vec![0, 0]), Err(ScoringDealerError::ArithmeticOutOfBounds));
        hull.inventory[0] = 200;
        assert_eq!(hull.potential(), Err(ScoringDealerError::ArithmeticOutOfBounds));
    }

    #[test]
    fn scoring_rule_corpus_matches_lean_bit_for_bit() {
        let b30 = 1u64 << 30;
        assert_eq!(exp2_neg(b30, 0), Q62_ONE);
        assert_eq!(exp2_neg(b30, 1 << 29), 3_260_954_456_333_195_553);
        assert_eq!(exp2_neg(b30, b30 - 1), 2_305_843_010_702_216_160);
        assert_eq!(exp2_neg(b30, 3 * b30 + 7), 576_460_749_698_509_580);
        assert_eq!(exp2_neg(b30, 62 * b30), 1);

        assert_eq!(log2_ceil(u128::from(Q62_ONE)), 128);
        assert_eq!(log2_ceil(2 * u128::from(Q62_ONE)), 4_611_686_018_427_388_032);
        assert_eq!(log2_ceil(5 * u128::from(Q62_ONE)), 10_708_003_330_985_790_334);

        assert_eq!(subsidy_of(b30, 2).unwrap(), 1_073_741_825);
        assert_eq!(subsidy_of(b30, 5).unwrap(), 2_493_151_308);
        assert_eq!(subsidy_of(1 << 20, 3).unwrap(), 1_661_954);

        let inv = [12_345, b30 / 3 + 12_345, 2 * b30 / 3 + 12_345, b30 + 12_345, 4 * b30 / 3 + 12_345];
        assert_eq!(lmsr_value(b30, &inv).unwrap(), -1_859_070_063);
        assert_eq!(
            prices_of(b30, Q62_ONE, &[0, 0]).unwrap(),
            vec![2_305_843_009_213_693_952, 2_305_843_009_213_693_952]
        );
        assert_eq!(
            prices_of(b30, Q62_ONE, &[0, b30]).unwrap(),
            vec![3_074_457_345_618_258_603, 1_537_228_672_809_129_301]
        );
        assert_eq!(
            prices_of(b30, Q62_ONE, &inv).unwrap(),
            vec![
                1_388_848_156_715_294_885,
                1_102_329_512_734_177_518,
                874_919_514_253_179_301,
                694_424_078_357_647_441,
                551_164_756_367_088_759,
            ]
        );
    }

    #[test]
    fn nurbs_degrees_0_to_3_and_interior_multiplicity_partition_of_unity() {
        for deg in 0..=3u32 {
            // Degree 0 supports strictly distinct interior knots (`mult <= deg + 1` -> `<= 1`
            // without dead legs); degrees 1..=3 support double interior knots (`C^0`/`C^1` kinks).
            let interior: &[i64] = if deg == 0 {
                &[30, 50, 75]
            } else {
                &[30, 50, 50, 75]
            };
            let spec = NurbsSpec::clamped(0, 100, interior, deg, None);
            assert!(spec.sound(), "deg {deg} should be sound");
            for x in [0, 15, 30, 49, 50, 51, 75, 100] {
                let b = spec.basis(x);
                assert_eq!(b.len(), spec.legs());
                let sum: u64 = b.iter().sum();
                assert_eq!(sum, Q62_ONE, "partition of unity failed at deg={deg}, x={x}");
            }
        }
        // Degree 0 with repeated interior knot creates a zero-width dead leg and must be rejected.
        assert!(!NurbsSpec::clamped(0, 100, &[30, 50, 50, 75], 0, None).sound());
        // Rational NURBS with non-uniform weights and double interior knot (`C^0` kink at 10)
        let rat = NurbsSpec {
            degree: 2,
            knots: vec![0, 0, 0, 10, 10, 20, 20, 20],
            weights: vec![1, 2, 3, 2, 1],
        };
        assert!(rat.sound());
        for x in 0..=20 {
            assert_eq!(rat.basis(x).iter().sum::<u64>(), Q62_ONE);
        }
    }

    #[test]
    fn deg2_bspline_dutch_book_refused_and_hull_projection_accepted() {
        // Degree-2 Bernstein payoff on [0, 4] (`scale = 16`): `[(4-t)^2, 2t(4-t), t^2]`
        let bernstein2 = |t: &i64, j: usize| -> i128 {
            let t = i128::from(*t);
            match j {
                0 => (4 - t) * (4 - t),
                1 => 2 * t * (4 - t),
                2 => t * t,
                _ => 0,
            }
        };
        // Off-hull simplex price [2, 12, 2] (`sum = 16`): Dutch-book `[1, -1, 1]` costs `-8 < 0`!
        let off_hull = [2i128, 12, 2];
        assert!(!check_hull_price_cert(
            bernstein2,
            &off_hull,
            3,
            &[HullAtom { world: 2, weight: 1 }]
        ));
        // On-hull price [4, 8, 4] at `t = 2` passes!
        assert!(check_hull_price_cert(
            bernstein2,
            &[4i128, 8, 4],
            3,
            &[HullAtom { world: 2, weight: 1 }]
        ));

        // Full NURBS hull projection on degree-2 clamped spline with 3 legs
        let spec = NurbsSpec::clamped(0, 100, &[], 2, None);
        let grid: Vec<i64> = (0..=20).map(|i| i * 5).collect();
        let cert = project_and_certify_hull_prices(&spec, 1 << 20, &[0, 500_000, 0], &grid).unwrap();
        assert_eq!(cert.prices_q62.iter().sum::<u64>(), Q62_ONE);
        assert!(cert.atoms.len() <= spec.legs());
    }

    #[test]
    fn wash_invariant_fee_and_keyless_dealer_bounded_loss() {
        let dq = [500i128, 0, -200, 100];
        let shifted: Vec<i128> = dq.iter().map(|&d| d + 12_345).collect();
        assert_eq!(
            dispersion_fee(12, 18, FEE_BPS_DENOM, &dq).unwrap(),
            dispersion_fee(12, 18, FEE_BPS_DENOM, &shifted).unwrap()
        );
        assert_eq!(dispersion_fee(12, 18, FEE_BPS_DENOM, &[999, 999, 999, 999]).unwrap(), 0);
        assert_eq!(score_v2_q(&[4, 3]), score_v2_q(&[1, 0]));
        assert!(score_v1(&[4, 3]) > score_v1(&[1, 0]));

        let b = 1u64 << 20;
        let sub = subsidy_of(b, 3).unwrap();
        let s0 = ScoringDealerState::founded(b, i128::from(sub), 3, 12, 18).unwrap();
        // Trader buys 1000 units of leg 0: dealer mints 1000 sets (keeps legs 1 & 2, delivers leg 0).
        // By wash invariance, `[1000, 0, 0]` and `[0, -1000, -1000]` have identical `κG + κ'R` fees.
        let fee = dispersion_fee(12, 18, FEE_BPS_DENOM, &[1000i128, 0, 0]).unwrap();
        let fill = s0.quote_fill(vec![0, 1000, 1000], vec![0, 0, 0]).unwrap();
        assert_eq!(fill.fee, fee);
        let s1 = s0.apply_fill(&fill).unwrap();
        assert_eq!(s1.potential().unwrap(), s0.potential().unwrap() + i128::from(fee));
        for leg in 0..3 {
            assert!(i128::from(sub) - s1.wealth(leg).unwrap() <= i128::from(sub));
        }
        assert!(s1.failure_wealth().unwrap() >= s1.potential().unwrap());
    }

    #[test]
    fn hull_backed_nurbs_dealer_kills_deg2_dutch_book_and_handles_large_weights_and_20_legs() {
        // 1. Exact degree-2 B-spline attack: `knots = [0, 0, 0, 4, 4, 4]`, `b = 1 << 20`,
        // buy `1 << 22` of leg 1 (dealer holds `[1 << 22, 0, 1 << 22]`), then attempt
        // `[+1, -1, +1] * (1 << 20)` Dutch-book bundle. Normalized against `1 << 20` complete-set
        // redemptions (`+1 << 20` cash), the dealer delivers `[2 << 20, 0, 2 << 20]`; attempting
        // to extract even 1 atomic unit net of the `1 << 20` redemption (`debit = -(1 << 20) + 1`)
        // MUST be rejected with `PotentialDecreased`!
        let spec = NurbsSpec::clamped(0, 4, &[], 2, None);
        let b = 1u64 << 20;
        let delta = 1u64 << 20;
        let grid = [0i64, 1, 2, 3, 4];
        let states = nurbs_states_q62(&spec, &grid, true).unwrap();
        let sub = subsidy_of(b, states.len()).unwrap();
        // With only `sub` cash, buying `4 * delta` of leg 1 (selling `[4*delta, 0, 4*delta]` to
        // the dealer for cash) exceeds free cash even though dealer value sits in claims ->
        // `quote_fill` must refuse with `Insolvent` so no wallet quotes an unfillable trade!
        let d_min =
            ScoringDealerState::founded_nurbs(&spec, b, i128::from(sub), &grid, true, 12, 18)
                .unwrap();
        assert!(matches!(
            d_min.quote_fill(vec![4 * delta, 0, 4 * delta], vec![0, 0, 0]),
            Err(ScoringDealerError::Insolvent { .. })
        ));

        // Fund with working cash `sub + 4 * delta` to execute the `4 * delta` leg-1 buy:
        let d0 = ScoringDealerState::founded_nurbs(
            &spec,
            b,
            i128::from(sub) + 4 * i128::from(delta),
            &grid,
            true,
            12,
            18,
        )
        .unwrap();

        let leg1_buy = d0
            .quote_fill(vec![4 * delta, 0, 4 * delta], vec![0, 0, 0])
            .unwrap();
        let d1 = d0.apply_fill(&leg1_buy).unwrap();
        assert_eq!(d1.inventory, vec![4 * delta, 0, 4 * delta]);

        // Under unprojected K-leg LMSR, `[+1, -1, +1] * delta` would extract > 600,000 units!
        // Under hull-projected `ScoringDealerState`, even `1` unit net of complete-set redemption
        // is impossible:
        let dutch_req_fee = dispersion_fee(
            12,
            18,
            FEE_BPS_DENOM,
            &[2 * i128::from(delta), 0, 2 * i128::from(delta)],
        )
        .unwrap();
        let dutch_attack = ScoringDealerFill {
            receive: vec![0, 0, 0],
            deliver: vec![2 * delta, 0, 2 * delta],
            debit: -i128::from(delta) + 1,
            fee: dutch_req_fee,
        };
        assert!(matches!(
            d1.apply_fill(&dutch_attack),
            Err(ScoringDealerError::PotentialDecreased { .. })
        ));
        // Honest hull-quoted trade on the same bundle keeps trader payment >= delta (zero profit):
        let honest = d1
            .quote_fill(vec![0, 0, 0], vec![2 * delta, 0, 2 * delta])
            .unwrap();
        assert!(
            honest.debit <= -i128::from(delta),
            "trader must pay >= delta (net >= 0 after complete-set redemption), got debit={}",
            honest.debit
        );
        let d2 = d1.apply_fill(&honest).unwrap();
        for m in 0..d2.state_count() {
            assert!(d2.wealth_at_state(m).unwrap() >= 0);
        }

        // 2. Extreme rational weights near `u64::MAX / 1000` must never overflow `u128`.
        let big_w = u64::MAX / 1000;
        let heavy = NurbsSpec::clamped(0, 100, &[40, 60], 3, Some(vec![big_w; 6]));
        assert!(heavy.sound());
        for x in [0, 25, 40, 50, 60, 85, 100] {
            let basis = heavy.basis(x);
            assert_eq!(basis.iter().sum::<u64>(), Q62_ONE);
        }

        // 3. 20-leg cubic NURBS hull certification must never overflow `i128`.
        let interior: Vec<i64> = (1..=16).map(|i| i * 10).collect();
        let spec20 = NurbsSpec::clamped(0, 170, &interior, 3, None);
        assert_eq!(spec20.legs(), 20);
        assert!(spec20.sound());
        let grid20: Vec<i64> = (0..=34).map(|i| i * 5).collect();
        let mut inv20 = vec![0u64; 20];
        inv20[7] = 250_000;
        inv20[12] = 125_000;
        let cert20 = project_and_certify_hull_prices(&spec20, b, &inv20, &grid20).unwrap();
        assert_eq!(cert20.prices_q62.iter().sum::<u64>(), Q62_ONE);
        assert!(cert20.atoms.len() <= 20);

        // 4. Schoenberg–Whitney & clamped endpoint checks reject degenerate knots.
        assert!(!NurbsSpec {
            degree: 2,
            knots: vec![5, 5, 5, 5, 5, 5],
            weights: vec![1, 1, 1],
        }
        .sound());
        assert!(!NurbsSpec {
            degree: 2,
            knots: vec![0, 0, 0, 5, 5, 5, 5, 10, 10, 10], // d+2 = 4 coincident interior knots -> dead leg
            weights: vec![1; 7],
        }
        .sound());
        assert!(!NurbsSpec {
            degree: 2,
            knots: vec![0, 1, 2, 3, 4, 5], // unclamped
            weights: vec![1, 1, 1],
        }
        .sound());
    }

    #[test]
    fn edge_cases_domain_parity_u256_normalize_hull_cert_and_extreme_dispersion() {
        // 1. Lean/Rust domain parity on `exp2_neg` and `0 < b <= Q62_ONE` enforcement:
        assert_eq!(exp2_neg(0, 0), Q62_ONE);
        assert_eq!(exp2_neg(0, 12345), Q62_ONE);
        assert!(matches!(
            liquidity_cost(Q62_ONE + 1, &[0, 0]),
            Err(ScoringDealerError::InvalidParameters)
        ));
        assert!(matches!(
            prices_of(Q62_ONE + 1, Q62_ONE, &[0, 0]),
            Err(ScoringDealerError::InvalidParameters)
        ));
        assert!(matches!(
            ScoringDealerState::founded(Q62_ONE + 1, 10_000, 2, 0, 0),
            Err(ScoringDealerError::InvalidParameters)
        ));

        // 2. `normalize_to_q62(&[u128::MAX; 3])` must never overflow/underflow or panic:
        let norm_max = normalize_to_q62(&[u128::MAX; 3]);
        assert_eq!(norm_max.len(), 3);
        assert_eq!(norm_max.iter().sum::<u64>(), Q62_ONE);
        assert_eq!(norm_max[1], Q62_ONE / 3);
        assert_eq!(norm_max[2], Q62_ONE / 3);
        assert_eq!(norm_max[0], Q62_ONE - 2 * (Q62_ONE / 3));

        // 3. Reproducer for `project_and_certify_hull_prices` on extreme boundary inventory:
        // zero-quantized tail atoms are dropped and weights gcd-reduced so exposed `prices_q62`
        // pass BOTH exact `check_hull_price_cert` AND `check_hull_price_cert_ulp`!
        let spec = NurbsSpec::clamped(0, 1_000_000, &[], 2, None);
        let cert = project_and_certify_hull_prices(
            &spec,
            1,
            &[0, 100_000_000, 100_000_000],
            &[0, 1, 2, 3, 4],
        )
        .unwrap();
        assert_eq!(cert.prices_q62.iter().sum::<u64>(), Q62_ONE);
        assert!(cert.verify_exact(&spec));
        assert!(cert.verify_q62_ulp(&spec));
        assert!(cert.verify_q62_exact(&spec));

        // 4. Extreme `i128` deltas in `gross_dispersion` / `dispersion_fee` must never wrap to 0:
        let a = 1i128 << 126;
        assert_eq!(gross_dispersion(&[a, -a]), 1u128 << 127);
        assert_eq!(dispersion_fee(1, 0, u64::MAX, &[a, -a]).unwrap(), 1u64 << 63);
        // Saturating/checked behavior on `[i128::MAX, i128::MIN, i128::MAX, i128::MIN]` (`G > u128::MAX`):
        let extreme = [i128::MAX, i128::MIN, i128::MAX, i128::MIN];
        assert_eq!(gross_dispersion(&extreme), u128::MAX);
        assert!(matches!(
            dispersion_fee(1, 0, 1, &extreme),
            Err(ScoringDealerError::ArithmeticOutOfBounds)
        ));

        // 5. Genuine Carathéodory full-domain founding symmetry (zero left-domain collapse!):
        // At `inventory = [0; K]` on symmetric degree-2 and degree-3 B-splines over `[0, 1_000_000]`
        // with 21 symmetric grid points, EVERY leg `0..K-1` (both left-half AND right-half) must
        // receive a strictly positive, symmetric Q62 quote matching the full-grid expectation!
        let sym_grid: Vec<i64> = (0..=20).map(|i| i * 50_000).collect();
        for deg in [2u32, 3u32] {
            let sym_spec =
                NurbsSpec::clamped(0, 1_000_000, &[250_000, 500_000, 750_000], deg, None);
            let k = sym_spec.legs();
            let zero_inv = vec![0u64; k];
            let sym_cert =
                project_and_certify_hull_prices(&sym_spec, 1 << 20, &zero_inv, &sym_grid).unwrap();
            assert!(sym_cert.atoms.len() <= k);
            assert_eq!(sym_cert.prices_q62.iter().sum::<u64>(), Q62_ONE);
            assert!(sym_cert.verify_exact(&sym_spec));
            assert!(sym_cert.verify_q62_ulp(&sym_spec));
            // Compute exact full-grid uniform average across all 21 symmetric points for comparison:
            let mut full_sum = vec![0u128; k];
            for &x in &sym_grid {
                let basis = sym_spec.basis(x);
                for j in 0..k {
                    full_sum[j] += u128::from(basis[j]);
                }
            }
            let full_avg = normalize_to_q62(&full_sum);
            for j in 0..k {
                assert!(
                    sym_cert.prices_q62[j] > 0,
                    "deg={deg} leg={j} collapsed to 0 price!"
                );
                let sym_diff = sym_cert.prices_q62[j].abs_diff(sym_cert.prices_q62[k - 1 - j]);
                assert!(
                    sym_diff <= (Q62_ONE >> 26),
                    "deg={deg} leg={j} asymmetry {sym_diff} exceeds 2^-26 Q62"
                );
                let exp_diff = sym_cert.prices_q62[j].abs_diff(full_avg[j]);
                assert!(
                    exp_diff <= (Q62_ONE >> 26),
                    "deg={deg} leg={j} drifted {exp_diff} from full-grid expectation"
                );
            }
        }
    }
}
