//! Exact integer fixed-point convex risk polytope (`A x' <= b`), slack
//! certificates, Farkas dual consistency checks, and overflow-proof slippage
//! / drawdown arithmetic.

use crate::schema::{BPS_DENOM, MAX_ASSETS, MAX_POLYTOPE_ROWS, PRICE_SCALE};
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// A single linear risk constraint `sum_{j=0..num_assets} coeffs[j] * x'[j] <= rhs`.
///
/// Signed coefficients allow:
/// - Position concentration caps (e.g. `3 * x_sol - x_usdc - x_btc <= 0`),
/// - Minimum stablecoin floors (e.g. `-x_usdc <= -min_usdc`),
/// - Leverage / collateral ratios (e.g. `2 * debt - collateral <= 0`),
/// - Absolute exposure ceilings (e.g. `x_sol <= max_sol`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PolytopeRow {
    pub coeffs: [i64; MAX_ASSETS],
    pub rhs: i128,
}

impl PolytopeRow {
    pub const fn new(coeffs: [i64; MAX_ASSETS], rhs: i128) -> Self {
        Self { coeffs, rhs }
    }

    /// Encode this row in canonical little-endian bytes (`8*8 + 16 = 80` bytes).
    pub fn write_wire(&self, out: &mut Vec<u8>) {
        for c in &self.coeffs {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out.extend_from_slice(&self.rhs.to_le_bytes());
    }
}

/// Convex risk polytope `A x' <= b` over up to `MAX_ASSETS` portfolio assets
/// and up to `MAX_POLYTOPE_ROWS` linear constraints.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RiskPolytope {
    pub num_assets: u8,
    pub rows: Vec<PolytopeRow>,
}

/// Explicit primal slack & Farkas dual consistency witness for `A x' <= b`.
///
/// For every row `i`:
/// - `slacks[i] = b_i - (A x')_i >= 0` (primal feasibility certificate)
///
/// For any non-negative dual weight vector `y >= 0` (`dual_weights`):
/// - `dual_dot_b_minus_s = sum_i y_i * (b_i - slacks[i])`
/// - `dual_dot_at_y_x    = sum_j (sum_i y_i * A_{i,j}) * x'_j`
/// - Exact conservation identity `dual_dot_b_minus_s == dual_dot_at_y_x` holds
///   with zero rounding error in checked `i128` arithmetic.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PolytopeWitness {
    pub post_balances: [u64; MAX_ASSETS],
    pub slacks: Vec<i128>,
    pub dual_weights: Vec<u64>,
    pub dual_dot_b_minus_s: i128,
    pub dual_dot_at_y_x: i128,
}

impl PolytopeWitness {
    /// Deterministic BLAKE3 digest over the full witness (bound into broker
    /// admission receipts and Ed25519 signing payloads).
    pub fn digest(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"keygate-solana-policy/polytope-witness/v1");
        for bal in &self.post_balances {
            h.update(&bal.to_le_bytes());
        }
        h.update(&(self.slacks.len() as u32).to_le_bytes());
        for s in &self.slacks {
            h.update(&s.to_le_bytes());
        }
        h.update(&(self.dual_weights.len() as u32).to_le_bytes());
        for y in &self.dual_weights {
            h.update(&y.to_le_bytes());
        }
        h.update(&self.dual_dot_b_minus_s.to_le_bytes());
        h.update(&self.dual_dot_at_y_x.to_le_bytes());
        *h.finalize().as_bytes()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PolytopeError {
    #[error("invalid polytope asset count {0} (must be 1..={MAX_ASSETS})")]
    InvalidAssetCount(u8),
    #[error("too many polytope rows {0} (max {MAX_POLYTOPE_ROWS})")]
    TooManyRows(usize),
    #[error("polytope row {row} breached: A_i · x' = {lhs} > b_i = {rhs}")]
    RowBreached { row: usize, lhs: i128, rhs: i128 },
    #[error("forged or inconsistent slack witness at row {row}: claimed {claimed}, expected {expected}")]
    SlackMismatch {
        row: usize,
        claimed: i128,
        expected: i128,
    },
    #[error("witness vector length mismatch")]
    WitnessLengthMismatch,
    #[error("dual feasibility identity failed: y^T(b-s)={rhs_dual} != (A^T y)^T x'={lhs_dual}")]
    DualIdentityMismatch { lhs_dual: i128, rhs_dual: i128 },
    #[error("rebalance action requires at least one non-zero dual weight")]
    MissingDualWeight,
    #[error("integer arithmetic overflow in polytope evaluation")]
    ArithmeticOverflow,
}

impl RiskPolytope {
    pub fn validate_shape(&self) -> Result<(), PolytopeError> {
        if self.num_assets == 0 || (self.num_assets as usize) > MAX_ASSETS {
            return Err(PolytopeError::InvalidAssetCount(self.num_assets));
        }
        if self.rows.len() > MAX_POLYTOPE_ROWS {
            return Err(PolytopeError::TooManyRows(self.rows.len()));
        }
        Ok(())
    }

    /// Evaluate `A x' <= b` in exact checked `i128` arithmetic and construct a
    /// [`PolytopeWitness`] with explicit primal slacks and Farkas dual identity.
    ///
    /// When `require_active_dual` is `true` (used for `RebalancePolytope`),
    /// each row receives dual weight `1` (unless custom `dual_weights` are
    /// provided) so the dual conservation check actively constrains every row.
    pub fn prove_feasible(
        &self,
        post_balances: [u64; MAX_ASSETS],
        dual_weights: Option<Vec<u64>>,
        require_active_dual: bool,
    ) -> Result<PolytopeWitness, PolytopeError> {
        self.validate_shape()?;
        let n_assets = self.num_assets as usize;
        let n_rows = self.rows.len();

        let mut slacks = Vec::with_capacity(n_rows);
        for (row_idx, row) in self.rows.iter().enumerate() {
            let lhs = row_dot(&row.coeffs, &post_balances, n_assets)?;
            if lhs > row.rhs {
                return Err(PolytopeError::RowBreached {
                    row: row_idx,
                    lhs,
                    rhs: row.rhs,
                });
            }
            let slack = row
                .rhs
                .checked_sub(lhs)
                .ok_or(PolytopeError::ArithmeticOverflow)?;
            slacks.push(slack);
        }

        let weights = match dual_weights {
            Some(w) => {
                if w.len() != n_rows {
                    return Err(PolytopeError::WitnessLengthMismatch);
                }
                w
            }
            None => vec![1u64; n_rows],
        };

        if require_active_dual && n_rows > 0 && weights.iter().all(|&y| y == 0) {
            return Err(PolytopeError::MissingDualWeight);
        }

        let (lhs_dual, rhs_dual) =
            compute_dual_identity(&self.rows, n_assets, &post_balances, &slacks, &weights)?;
        if lhs_dual != rhs_dual {
            return Err(PolytopeError::DualIdentityMismatch { lhs_dual, rhs_dual });
        }

        Ok(PolytopeWitness {
            post_balances,
            slacks,
            dual_weights: weights,
            dual_dot_b_minus_s: rhs_dual,
            dual_dot_at_y_x: lhs_dual,
        })
    }

    /// Independently verify an existing [`PolytopeWitness`] against `A x' <= b`.
    pub fn verify_witness(
        &self,
        witness: &PolytopeWitness,
        require_active_dual: bool,
    ) -> Result<(), PolytopeError> {
        self.validate_shape()?;
        let n_assets = self.num_assets as usize;
        let n_rows = self.rows.len();
        if witness.slacks.len() != n_rows || witness.dual_weights.len() != n_rows {
            return Err(PolytopeError::WitnessLengthMismatch);
        }
        if require_active_dual && n_rows > 0 && witness.dual_weights.iter().all(|&y| y == 0) {
            return Err(PolytopeError::MissingDualWeight);
        }

        for (row_idx, row) in self.rows.iter().enumerate() {
            let lhs = row_dot(&row.coeffs, &witness.post_balances, n_assets)?;
            if lhs > row.rhs {
                return Err(PolytopeError::RowBreached {
                    row: row_idx,
                    lhs,
                    rhs: row.rhs,
                });
            }
            let expected_slack = row
                .rhs
                .checked_sub(lhs)
                .ok_or(PolytopeError::ArithmeticOverflow)?;
            if expected_slack < 0 {
                return Err(PolytopeError::RowBreached {
                    row: row_idx,
                    lhs,
                    rhs: row.rhs,
                });
            }
            if witness.slacks[row_idx] != expected_slack {
                return Err(PolytopeError::SlackMismatch {
                    row: row_idx,
                    claimed: witness.slacks[row_idx],
                    expected: expected_slack,
                });
            }
        }

        let (lhs_dual, rhs_dual) = compute_dual_identity(
            &self.rows,
            n_assets,
            &witness.post_balances,
            &witness.slacks,
            &witness.dual_weights,
        )?;
        if lhs_dual != rhs_dual
            || witness.dual_dot_at_y_x != lhs_dual
            || witness.dual_dot_b_minus_s != rhs_dual
        {
            return Err(PolytopeError::DualIdentityMismatch { lhs_dual, rhs_dual });
        }
        Ok(())
    }
}

fn row_dot(
    coeffs: &[i64; MAX_ASSETS],
    balances: &[u64; MAX_ASSETS],
    n_assets: usize,
) -> Result<i128, PolytopeError> {
    let mut acc: i128 = 0;
    for j in 0..n_assets {
        let term = (coeffs[j] as i128)
            .checked_mul(balances[j] as i128)
            .ok_or(PolytopeError::ArithmeticOverflow)?;
        acc = acc
            .checked_add(term)
            .ok_or(PolytopeError::ArithmeticOverflow)?;
    }
    Ok(acc)
}

fn compute_dual_identity(
    rows: &[PolytopeRow],
    n_assets: usize,
    balances: &[u64; MAX_ASSETS],
    slacks: &[i128],
    weights: &[u64],
) -> Result<(i128, i128), PolytopeError> {
    let mut rhs_dual: i128 = 0;
    let mut at_y = [0i128; MAX_ASSETS];

    for (i, row) in rows.iter().enumerate() {
        let y = weights[i] as i128;
        if y == 0 {
            continue;
        }
        let b_minus_s = row
            .rhs
            .checked_sub(slacks[i])
            .ok_or(PolytopeError::ArithmeticOverflow)?;
        let rhs_term = y
            .checked_mul(b_minus_s)
            .ok_or(PolytopeError::ArithmeticOverflow)?;
        rhs_dual = rhs_dual
            .checked_add(rhs_term)
            .ok_or(PolytopeError::ArithmeticOverflow)?;

        for (j, slot) in at_y.iter_mut().enumerate().take(n_assets) {
            let a_term = y
                .checked_mul(row.coeffs[j] as i128)
                .ok_or(PolytopeError::ArithmeticOverflow)?;
            *slot = slot
                .checked_add(a_term)
                .ok_or(PolytopeError::ArithmeticOverflow)?;
        }
    }

    let mut lhs_dual: i128 = 0;
    for j in 0..n_assets {
        let term = at_y[j]
            .checked_mul(balances[j] as i128)
            .ok_or(PolytopeError::ArithmeticOverflow)?;
        lhs_dual = lhs_dual
            .checked_add(term)
            .ok_or(PolytopeError::ArithmeticOverflow)?;
    }

    Ok((lhs_dual, rhs_dual))
}

/// Overflow-proof exact ceil-division of `x * (BPS_DENOM - bps) / BPS_DENOM`.
///
/// Works for every `x: u128` and `bps <= BPS_DENOM` without intermediate overflow
/// because `x = q * BPS_DENOM + r` with `r < BPS_DENOM`.
pub fn ceil_bps_floor(x: u128, bps: u16) -> Option<u128> {
    if (bps as u64) > BPS_DENOM {
        return None;
    }
    let keep = (BPS_DENOM - bps as u64) as u128;
    let denom = BPS_DENOM as u128;
    let q = x / denom;
    let r = x % denom;
    let main_part = q.checked_mul(keep)?;
    let rem_num = r.checked_mul(keep)?;
    let rem_ceil = rem_num.checked_add(denom - 1)? / denom;
    main_part.checked_add(rem_ceil)
}

/// Verify exact slippage floor against owner-pinned oracle reference prices:
/// `min_amount_out * price_out >= ceil(amount_in * price_in * (10_000 - max_slippage_bps) / 10_000)`.
pub fn check_slippage_floor(
    amount_in: u64,
    price_in: u64,
    min_amount_out: u64,
    price_out: u64,
    max_slippage_bps: u16,
) -> Option<bool> {
    if price_in == 0 || price_out == 0 {
        return None;
    }
    let in_val = (amount_in as u128).checked_mul(price_in as u128)?;
    let out_val = (min_amount_out as u128).checked_mul(price_out as u128)?;
    let required_out_val = ceil_bps_floor(in_val, max_slippage_bps)?;
    Some(out_val >= required_out_val)
}

/// Compute USD-micro notional `(amount * price) / PRICE_SCALE`, checked into `u64`.
pub fn compute_notional_usd(amount: u64, price_usd_micro: u64) -> Option<u64> {
    let prod = (amount as u128).checked_mul(price_usd_micro as u128)?;
    u64::try_from(prod / PRICE_SCALE).ok()
}

/// Compute total portfolio NAV in USD-micros across `0..num_assets`.
pub fn compute_nav_usd(
    balances: &[u64; MAX_ASSETS],
    prices: &[u64; MAX_ASSETS],
    num_assets: usize,
) -> Option<u64> {
    if num_assets == 0 || num_assets > MAX_ASSETS {
        return None;
    }
    let mut total: u128 = 0;
    for j in 0..num_assets {
        if prices[j] == 0 {
            return None;
        }
        let val = (balances[j] as u128).checked_mul(prices[j] as u128)? / PRICE_SCALE;
        total = total.checked_add(val)?;
    }
    u64::try_from(total).ok()
}

/// Minimum allowed post-trade NAV given `high_water_mark_usd` and `max_drawdown_bps`.
pub fn min_allowed_nav(high_water_mark_usd: u64, max_drawdown_bps: u16) -> Option<u64> {
    let floor = ceil_bps_floor(high_water_mark_usd as u128, max_drawdown_bps)?;
    u64::try_from(floor).ok()
}
