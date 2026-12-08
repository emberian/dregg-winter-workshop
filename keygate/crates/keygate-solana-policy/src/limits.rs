//! Exact integer fixed-point portfolio position limits (`A x' <= b`),
//! headroom checks, and overflow-proof slippage / drawdown arithmetic.

use crate::schema::{BPS_DENOM, MAX_ASSETS, MAX_POSITION_LIMITS, PRICE_SCALE};
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// A single linear portfolio/position guardrail
/// `sum_{j=0..num_assets} coeffs[j] * x'[j] <= max_value`.
///
/// Signed integer coefficients express standard deterministic limits:
/// - Minimum stablecoin floor (e.g. `-x_usdc <= -min_usdc`),
/// - Absolute per-asset exposure cap (e.g. `x_sol <= max_sol`),
/// - Relative concentration ratio (e.g. `3 * x_sol - x_usdc - x_btc <= 0`),
/// - Collateral / leverage bound (e.g. `2 * debt - collateral <= 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PositionLimit {
    pub coeffs: [i64; MAX_ASSETS],
    pub max_value: i128,
}

impl PositionLimit {
    pub const fn new(coeffs: [i64; MAX_ASSETS], max_value: i128) -> Self {
        Self { coeffs, max_value }
    }

    /// Encode this limit row in canonical little-endian bytes (`8*8 + 16 = 80` bytes).
    pub fn write_wire(&self, out: &mut Vec<u8>) {
        for c in &self.coeffs {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out.extend_from_slice(&self.max_value.to_le_bytes());
    }
}

/// Collection of linear portfolio/position guardrails (`A x' <= b`) over up to
/// `MAX_ASSETS` tracked assets and up to `MAX_POSITION_LIMITS` constraints.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PositionLimits {
    pub num_assets: u8,
    pub limits: Vec<PositionLimit>,
}

/// Deterministic post-trade position check result recording post-trade balances
/// and exact non-negative headroom (`max_value - lhs >= 0`) for every limit.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PositionCheckResult {
    pub post_balances: [u64; MAX_ASSETS],
    pub headrooms: Vec<i128>,
}

impl PositionCheckResult {
    /// Deterministic BLAKE3 digest over the post-trade balances and limit headrooms
    /// (bound into broker admission receipts and Ed25519 signing payloads).
    pub fn digest(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"keygate-solana-policy/position-check/v1");
        for bal in &self.post_balances {
            h.update(&bal.to_le_bytes());
        }
        h.update(&(self.headrooms.len() as u32).to_le_bytes());
        for hr in &self.headrooms {
            h.update(&hr.to_le_bytes());
        }
        *h.finalize().as_bytes()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LimitError {
    #[error("invalid tracked asset count {0} (must be 1..={MAX_ASSETS})")]
    InvalidAssetCount(u8),
    #[error("too many position limits {0} (max {MAX_POSITION_LIMITS})")]
    TooManyLimits(usize),
    #[error(
        "position limit {row} has a non-zero coefficient for asset {asset}, \
         which is outside the {num_assets} tracked assets"
    )]
    CoefficientOutsideTrackedAssets {
        row: usize,
        asset: usize,
        num_assets: u8,
    },
    #[error("position limit {row} breached: lhs = {lhs} > max_value = {max_value}")]
    LimitBreached {
        row: usize,
        lhs: i128,
        max_value: i128,
    },
    #[error("inconsistent headroom at limit {row}: claimed {claimed}, expected {expected}")]
    HeadroomMismatch {
        row: usize,
        claimed: i128,
        expected: i128,
    },
    #[error("position check headroom count mismatch")]
    ResultLengthMismatch,
    #[error("integer arithmetic overflow in position limit evaluation")]
    ArithmeticOverflow,
}

impl PositionLimits {
    pub fn validate_shape(&self) -> Result<(), LimitError> {
        if self.num_assets == 0 || (self.num_assets as usize) > MAX_ASSETS {
            return Err(LimitError::InvalidAssetCount(self.num_assets));
        }
        if self.limits.len() > MAX_POSITION_LIMITS {
            return Err(LimitError::TooManyLimits(self.limits.len()));
        }
        // Evaluation reads only the first `num_assets` coefficients, so a term past them
        // would be a limit the signer wrote and the engine never enforced.
        for (row, limit) in self.limits.iter().enumerate() {
            let untracked = &limit.coeffs[self.num_assets as usize..];
            if let Some(offset) = untracked.iter().position(|c| *c != 0) {
                return Err(LimitError::CoefficientOutsideTrackedAssets {
                    row,
                    asset: self.num_assets as usize + offset,
                    num_assets: self.num_assets,
                });
            }
        }
        Ok(())
    }

    /// Evaluate every linear position guardrail `sum_j coeffs[j] * x'[j] <= max_value`
    /// in exact checked `i128` arithmetic and return the non-negative headrooms.
    pub fn check(
        &self,
        post_balances: [u64; MAX_ASSETS],
    ) -> Result<PositionCheckResult, LimitError> {
        self.validate_shape()?;
        let n_assets = self.num_assets as usize;
        let mut headrooms = Vec::with_capacity(self.limits.len());
        for (row_idx, row) in self.limits.iter().enumerate() {
            let lhs = row_dot(&row.coeffs, &post_balances, n_assets)?;
            if lhs > row.max_value {
                return Err(LimitError::LimitBreached {
                    row: row_idx,
                    lhs,
                    max_value: row.max_value,
                });
            }
            let headroom = row
                .max_value
                .checked_sub(lhs)
                .ok_or(LimitError::ArithmeticOverflow)?;
            headrooms.push(headroom);
        }
        Ok(PositionCheckResult {
            post_balances,
            headrooms,
        })
    }

    /// Independently re-check a [`PositionCheckResult`] against every limit.
    pub fn verify_result(&self, result: &PositionCheckResult) -> Result<(), LimitError> {
        self.validate_shape()?;
        let n_assets = self.num_assets as usize;
        if result.headrooms.len() != self.limits.len() {
            return Err(LimitError::ResultLengthMismatch);
        }
        for (row_idx, row) in self.limits.iter().enumerate() {
            let lhs = row_dot(&row.coeffs, &result.post_balances, n_assets)?;
            if lhs > row.max_value {
                return Err(LimitError::LimitBreached {
                    row: row_idx,
                    lhs,
                    max_value: row.max_value,
                });
            }
            let expected_headroom = row
                .max_value
                .checked_sub(lhs)
                .ok_or(LimitError::ArithmeticOverflow)?;
            if expected_headroom < 0 {
                return Err(LimitError::LimitBreached {
                    row: row_idx,
                    lhs,
                    max_value: row.max_value,
                });
            }
            if result.headrooms[row_idx] != expected_headroom {
                return Err(LimitError::HeadroomMismatch {
                    row: row_idx,
                    claimed: result.headrooms[row_idx],
                    expected: expected_headroom,
                });
            }
        }
        Ok(())
    }
}

fn row_dot(
    coeffs: &[i64; MAX_ASSETS],
    balances: &[u64; MAX_ASSETS],
    n_assets: usize,
) -> Result<i128, LimitError> {
    let mut acc: i128 = 0;
    for j in 0..n_assets {
        let term = (coeffs[j] as i128)
            .checked_mul(balances[j] as i128)
            .ok_or(LimitError::ArithmeticOverflow)?;
        acc = acc
            .checked_add(term)
            .ok_or(LimitError::ArithmeticOverflow)?;
    }
    Ok(acc)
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

/// Compute USD-micro notional `ceil((amount * price) / PRICE_SCALE)`, checked into `u64`.
///
/// Rounds up so non-zero dust swaps cannot round down to `0` and bypass
/// per-action, sliding-window, or epoch spend caps.
pub fn compute_notional_usd(amount: u64, price_usd_micro: u64) -> Option<u64> {
    let prod = (amount as u128).checked_mul(price_usd_micro as u128)?;
    u64::try_from(prod.div_ceil(PRICE_SCALE)).ok()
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

#[cfg(test)]
mod tests {
    use super::*;

    /// `3*x_sol - x_usdc - x_btc <= 0` signed with `num_assets = 2` would be enforced as
    /// `3*x_sol - x_usdc <= 0`; the shape check refuses it instead of dropping the BTC term.
    #[test]
    fn a_coefficient_past_num_assets_is_refused_not_ignored() {
        let concentration = PositionLimit::new([3, -1, -1, 0, 0, 0, 0, 0], 0);
        let two = PositionLimits {
            num_assets: 2,
            limits: vec![PositionLimit::new([1, 0, 0, 0, 0, 0, 0, 0], 10), concentration],
        };
        assert_eq!(
            two.validate_shape(),
            Err(LimitError::CoefficientOutsideTrackedAssets {
                row: 1,
                asset: 2,
                num_assets: 2,
            })
        );
        let last = PositionLimits {
            num_assets: (MAX_ASSETS - 1) as u8,
            limits: vec![PositionLimit::new([0, 0, 0, 0, 0, 0, 0, i64::MIN], 0)],
        };
        assert!(matches!(
            last.validate_shape(),
            Err(LimitError::CoefficientOutsideTrackedAssets { row: 0, asset: 7, .. })
        ));
        let three = PositionLimits {
            num_assets: 3,
            limits: vec![concentration],
        };
        assert_eq!(three.validate_shape(), Ok(()));
        let full = PositionLimits {
            num_assets: MAX_ASSETS as u8,
            limits: vec![PositionLimit::new([1; MAX_ASSETS], 0)],
        };
        assert_eq!(full.validate_shape(), Ok(()));
    }
}
