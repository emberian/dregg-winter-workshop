// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real stateful multi-user, multi-asset collateralized lending & constant-product AMM swap
//! contract written in pure zero-boilerplate `no_std` Rust over `rvguests::sdk`.
//!
//! Demonstrates:
//! - Shared protocol cells (`ORACLE: StorageCell<OracleState>`, `POOL: StorageCell<PoolState>`);
//! - Large-scale sparse per-user map (`POSITIONS: StorageMap<Address, Position>`, scales to
//!   `10^5+` to `2^64` positions with fixed O(64) proof openings);
//! - Atomic multi-asset portfolio transactions (`TxMode::Portfolio` / `RightsTx` on ClosingBook
//!   lanes 18 + 19):
//!   - `OP_SET_ORACLE`: Oracle authority updates Asset A / Asset B mark price (Mode 0 Bundle);
//!   - `OP_SEED_LIQUIDITY`: LP deposits initial Asset A & Asset B pool liquidity;
//!   - `OP_DEPOSIT_AND_BORROW`: User deposits Collateral Asset A and borrows Asset B against the
//!     oracle mark price in ONE atomic transaction, strictly enforcing max LTV;
//!   - `OP_REPAY_AND_WITHDRAW`: User repays Asset B and withdraws Collateral Asset A atomically;
//!   - `OP_LIQUIDATE`: Any liquidator repays Asset B on an underwater borrower's position and
//!     seizes discounted Collateral Asset A atomically (enforcing underwater threshold + bonus cap);
//!   - `OP_SWAP`: Atomic Token A ↔ Token B constant-product AMM swap with fee + slippage guard,
//!     priced on the pool's B at hand and on loan, so that a loan does not move the price.

use super::context::{Context, TxMode};
use super::hash::Word256;
use super::storage::{Address, ContractError, KvStorage, StorageCell, StorageMap, ValueCodec};

pub const PRICE_SCALE: u128 = 1_000_000;
pub const BPS_SCALE: u128 = 10_000;
pub const MAX_AMOUNT: u64 = 1 << 60;

pub const OP_SET_ORACLE: u8 = 1;
pub const OP_SEED_LIQUIDITY: u8 = 2;
pub const OP_DEPOSIT_AND_BORROW: u8 = 3;
pub const OP_REPAY_AND_WITHDRAW: u8 = 4;
pub const OP_LIQUIDATE: u8 = 5;
pub const OP_SWAP: u8 = 6;

/// Immutable deployment parameters compiled directly into the ELF's authenticated `.rodata`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LendingConfig {
    pub oracle_authority: Address,
    pub asset_issuer: Address,
    pub collateral_kind: u64,
    pub borrow_kind: u64,
    pub max_ltv_bps: u64,
    pub liq_threshold_bps: u64,
    pub liq_bonus_bps: u64,
    pub swap_fee_bps: u64,
}

/// Canonical deterministic config used by the flagship `ssq_lending_swap` guest binary and tests.
pub const DEMO_CONFIG: LendingConfig = LendingConfig {
    oracle_authority: [0x0A11_CE01, 0x0A11_CE02, 0x0A11_CE03, 0x0A11_CE04],
    asset_issuer: [0x1550_E001, 0x1550_E002, 0x1550_E003, 0x1550_E004],
    collateral_kind: 1, // Asset A (collateral)
    borrow_kind: 2,     // Asset B (borrow / quote)
    max_ltv_bps: 7_500,       // 75.00% max borrow LTV
    liq_threshold_bps: 8_000, // 80.00% liquidation threshold
    liq_bonus_bps: 500,       // 5.00% liquidator bonus
    swap_fee_bps: 30,         // 0.30% AMM swap fee
};

/// Shared oracle mark price cell (`price_a_in_b_e6`: price of 1 unit of Asset A in `10^-6` Asset B).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OracleState {
    pub price_a_in_b_e6: u64,
    pub updated_slot: u64,
    pub max_ltv_bps: u64,
    pub liq_threshold_bps: u64,
}

impl ValueCodec for OracleState {
    fn decode_val([p, s, ltv, liq]: Word256) -> Result<Self, ContractError> {
        if p == 0 || ltv == 0 || liq < ltv || liq > BPS_SCALE as u64 {
            return Err(ContractError::Value);
        }
        Ok(Self {
            price_a_in_b_e6: p,
            updated_slot: s,
            max_ltv_bps: ltv,
            liq_threshold_bps: liq,
        })
    }

    fn encode_val(self) -> Word256 {
        [
            self.price_a_in_b_e6,
            self.updated_slot,
            self.max_ltv_bps,
            self.liq_threshold_bps,
        ]
    }
}

/// Shared pool reserves and lending accounting cell.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PoolState {
    pub reserve_a: u64,
    pub reserve_b: u64,
    pub total_collateral_a: u64,
    pub total_debt_b: u64,
}

impl ValueCodec for PoolState {
    fn decode_val([ra, rb, tc, td]: Word256) -> Result<Self, ContractError> {
        Ok(Self {
            reserve_a: ra,
            reserve_b: rb,
            total_collateral_a: tc,
            total_debt_b: td,
        })
    }

    fn encode_val(self) -> Word256 {
        [
            self.reserve_a,
            self.reserve_b,
            self.total_collateral_a,
            self.total_debt_b,
        ]
    }
}

/// Per-borrower collateralized debt position stored in `POSITIONS: StorageMap<Address, Position>`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Position {
    pub collateral_a: u64,
    pub debt_b: u64,
    pub last_slot: u64,
    pub owner_tag: u64,
}

impl ValueCodec for Position {
    fn decode_val([c, d, s, t]: Word256) -> Result<Self, ContractError> {
        Ok(Self {
            collateral_a: c,
            debt_b: d,
            last_slot: s,
            owner_tag: t,
        })
    }

    fn encode_val(self) -> Word256 {
        [self.collateral_a, self.debt_b, self.last_slot, self.owner_tag]
    }
}

pub const ORACLE: StorageCell<OracleState> = StorageCell::new(*b"LENDORC1");
pub const POOL: StorageCell<PoolState> = StorageCell::new(*b"LENDPOL1");
pub const POSITIONS: StorageMap<Address, Position> = StorageMap::new(*b"LENDPOS1");

/// 56-bit borrower tag packed into `OP_LIQUIDATE`'s `call_arg`.
#[inline(always)]
pub const fn borrower_tag56(borrower: Address) -> u64 {
    borrower[0] & ((1u64 << 56) - 1)
}

#[inline]
fn add_checked(a: u64, b: u64) -> Result<u64, ContractError> {
    a.checked_add(b)
        .filter(|&v| v <= MAX_AMOUNT)
        .ok_or(ContractError::Overflow)
}

#[inline]
fn collateral_value_b(collateral_a: u64, price_a_in_b_e6: u64) -> Result<u128, ContractError> {
    let prod = u128::from(collateral_a)
        .checked_mul(u128::from(price_a_in_b_e6))
        .ok_or(ContractError::Overflow)?;
    Ok(prod / PRICE_SCALE)
}

#[inline]
fn is_healthy(pos: &Position, oracle: &OracleState) -> Result<bool, ContractError> {
    if pos.debt_b == 0 {
        return Ok(true);
    }
    let val_b = collateral_value_b(pos.collateral_a, oracle.price_a_in_b_e6)?;
    let lhs = u128::from(pos.debt_b)
        .checked_mul(BPS_SCALE)
        .ok_or(ContractError::Overflow)?;
    let rhs = val_b
        .checked_mul(u128::from(oracle.max_ltv_bps))
        .ok_or(ContractError::Overflow)?;
    Ok(lhs <= rhs)
}

#[inline]
fn is_underwater(pos: &Position, oracle: &OracleState) -> Result<bool, ContractError> {
    if pos.debt_b == 0 {
        return Ok(false);
    }
    let val_b = collateral_value_b(pos.collateral_a, oracle.price_a_in_b_e6)?;
    let lhs = u128::from(pos.debt_b)
        .checked_mul(BPS_SCALE)
        .ok_or(ContractError::Overflow)?;
    let rhs = val_b
        .checked_mul(u128::from(oracle.liq_threshold_bps))
        .ok_or(ContractError::Overflow)?;
    Ok(lhs > rhs)
}

/// Complete contract entrypoint shared verbatim by the RV64IMC guest binary AND host simulation!
pub fn apply<const MAX_DELTAS: usize, S: KvStorage>(
    cfg: &LendingConfig,
    ctx: &Context<MAX_DELTAS>,
    db: &mut S,
) -> Result<(), ContractError> {
    let kinds = [cfg.collateral_kind, cfg.borrow_kind];
    match ctx.op() {
        OP_SET_ORACLE => {
            if ctx.mode != TxMode::Bundle || ctx.lamports != 0 || ctx.amount != 0 {
                return Err(ContractError::InvalidDelta);
            }
            if ctx.caller != cfg.oracle_authority {
                return Err(ContractError::Unauthorized);
            }
            let price = ctx.arg_u56();
            if price == 0 {
                return Err(ContractError::Value);
            }
            ORACLE.set(
                db,
                OracleState {
                    price_a_in_b_e6: price,
                    updated_slot: ctx.slot,
                    max_ltv_bps: cfg.max_ltv_bps,
                    liq_threshold_bps: cfg.liq_threshold_bps,
                },
            )
        }

        OP_SEED_LIQUIDITY => {
            ctx.require_only_portfolio_assets(cfg.asset_issuer, &kinds)?;
            let da = ctx.delta_of(cfg.asset_issuer, cfg.collateral_kind)?;
            let db_amt = ctx.delta_of(cfg.asset_issuer, cfg.borrow_kind)?;
            if da < 0 || db_amt < 0 || (da == 0 && db_amt == 0) {
                return Err(ContractError::InvalidDelta);
            }
            let mut pool = POOL.get(db)?.unwrap_or_default();
            pool.reserve_a = add_checked(pool.reserve_a, da as u64)?;
            pool.reserve_b = add_checked(pool.reserve_b, db_amt as u64)?;
            POOL.set(db, pool)
        }

        OP_DEPOSIT_AND_BORROW => {
            ctx.require_only_portfolio_assets(cfg.asset_issuer, &kinds)?;
            let da = ctx.delta_of(cfg.asset_issuer, cfg.collateral_kind)?;
            let db_amt = ctx.delta_of(cfg.asset_issuer, cfg.borrow_kind)?;
            if da < 0 || db_amt > 0 || (da == 0 && db_amt == 0) {
                return Err(ContractError::InvalidDelta);
            }
            let dep_a = da as u64;
            let borrow_b = db_amt.unsigned_abs();
            let oracle = ORACLE.get(db)?.ok_or(ContractError::Refused)?;
            let mut pool = POOL.get(db)?.ok_or(ContractError::InsufficientLiquidity)?;
            if borrow_b > pool.reserve_b {
                return Err(ContractError::InsufficientLiquidity);
            }
            let mut pos = POSITIONS.get(db, ctx.caller)?.unwrap_or(Position {
                collateral_a: 0,
                debt_b: 0,
                last_slot: ctx.slot,
                owner_tag: borrower_tag56(ctx.caller),
            });
            pos.collateral_a = add_checked(pos.collateral_a, dep_a)?;
            pos.debt_b = add_checked(pos.debt_b, borrow_b)?;
            pos.last_slot = ctx.slot;
            pos.owner_tag = borrower_tag56(ctx.caller);
            if !is_healthy(&pos, &oracle)? {
                return Err(ContractError::Undercollateralized);
            }
            pool.reserve_b -= borrow_b;
            pool.total_collateral_a = add_checked(pool.total_collateral_a, dep_a)?;
            pool.total_debt_b = add_checked(pool.total_debt_b, borrow_b)?;
            POOL.set(db, pool)?;
            POSITIONS.insert(db, ctx.caller, pos)
        }

        OP_REPAY_AND_WITHDRAW => {
            ctx.require_only_portfolio_assets(cfg.asset_issuer, &kinds)?;
            let da = ctx.delta_of(cfg.asset_issuer, cfg.collateral_kind)?;
            let db_amt = ctx.delta_of(cfg.asset_issuer, cfg.borrow_kind)?;
            if da > 0 || db_amt < 0 || (da == 0 && db_amt == 0) {
                return Err(ContractError::InvalidDelta);
            }
            let withdraw_a = da.unsigned_abs();
            let repay_b = db_amt as u64;
            let oracle = ORACLE.get(db)?.ok_or(ContractError::Refused)?;
            let mut pool = POOL.get(db)?.ok_or(ContractError::Refused)?;
            let mut pos = POSITIONS.get(db, ctx.caller)?.ok_or(ContractError::Refused)?;
            if repay_b > pos.debt_b || withdraw_a > pos.collateral_a {
                return Err(ContractError::InvalidDelta);
            }
            pos.debt_b -= repay_b;
            pos.collateral_a -= withdraw_a;
            pos.last_slot = ctx.slot;
            if !is_healthy(&pos, &oracle)? {
                return Err(ContractError::Undercollateralized);
            }
            pool.reserve_b = add_checked(pool.reserve_b, repay_b)?;
            pool.total_debt_b = pool.total_debt_b.checked_sub(repay_b).ok_or(ContractError::Overflow)?;
            pool.total_collateral_a = pool
                .total_collateral_a
                .checked_sub(withdraw_a)
                .ok_or(ContractError::Overflow)?;
            POOL.set(db, pool)?;
            if pos.collateral_a == 0 && pos.debt_b == 0 {
                POSITIONS.remove(db, ctx.caller)
            } else {
                POSITIONS.insert(db, ctx.caller, pos)
            }
        }

        OP_LIQUIDATE => {
            ctx.require_only_portfolio_assets(cfg.asset_issuer, &kinds)?;
            let da = ctx.delta_of(cfg.asset_issuer, cfg.collateral_kind)?;
            let db_amt = ctx.delta_of(cfg.asset_issuer, cfg.borrow_kind)?;
            // Liquidator repays Asset B (+db_amt > 0) and seizes Collateral Asset A (-seize_a < 0).
            if da >= 0 || db_amt <= 0 {
                return Err(ContractError::InvalidDelta);
            }
            let seize_a = da.unsigned_abs();
            let repay_b = db_amt as u64;
            let oracle = ORACLE.get(db)?.ok_or(ContractError::Refused)?;
            let mut pool = POOL.get(db)?.ok_or(ContractError::Refused)?;
            let target_tag = ctx.arg_u56();
            let target = db.find_key_by_tag56(POSITIONS.namespace(), target_tag)?;
            if target == ctx.caller {
                return Err(ContractError::Unauthorized);
            }
            let mut pos = POSITIONS.get(db, target)?.ok_or(ContractError::Refused)?;
            if pos.owner_tag != target_tag {
                return Err(ContractError::Unauthorized);
            }
            if !is_underwater(&pos, &oracle)? {
                return Err(ContractError::NotUnderwater);
            }
            if repay_b > pos.debt_b || seize_a > pos.collateral_a {
                return Err(ContractError::SeizureExceedsCap);
            }
            // max_seize_a = floor(repay_b * PRICE_SCALE * (BPS_SCALE + liq_bonus_bps) / (price * BPS_SCALE))
            let num = u128::from(repay_b)
                .checked_mul(PRICE_SCALE)
                .and_then(|x| x.checked_mul(BPS_SCALE + u128::from(cfg.liq_bonus_bps)))
                .ok_or(ContractError::Overflow)?;
            let den = u128::from(oracle.price_a_in_b_e6)
                .checked_mul(BPS_SCALE)
                .ok_or(ContractError::Overflow)?;
            let max_seize_a = num / den;
            if u128::from(seize_a) > max_seize_a {
                return Err(ContractError::SeizureExceedsCap);
            }
            pos.debt_b -= repay_b;
            pos.collateral_a -= seize_a;
            pos.last_slot = ctx.slot;
            pool.reserve_b = add_checked(pool.reserve_b, repay_b)?;
            pool.total_debt_b = pool.total_debt_b.checked_sub(repay_b).ok_or(ContractError::Overflow)?;
            pool.total_collateral_a = pool
                .total_collateral_a
                .checked_sub(seize_a)
                .ok_or(ContractError::Overflow)?;
            POOL.set(db, pool)?;
            if pos.collateral_a == 0 && pos.debt_b == 0 {
                POSITIONS.remove(db, target)
            } else {
                POSITIONS.insert(db, target, pos)
            }
        }

        OP_SWAP => {
            ctx.require_only_portfolio_assets(cfg.asset_issuer, &kinds)?;
            let da = ctx.delta_of(cfg.asset_issuer, cfg.collateral_kind)?;
            let db_amt = ctx.delta_of(cfg.asset_issuer, cfg.borrow_kind)?;
            let min_out = ctx.arg_u56();
            let mut pool = POOL.get(db)?.ok_or(ContractError::InsufficientLiquidity)?;
            // The pool also owns the B it has lent. Priced on the B at hand alone, a borrower could empty that side with
            // a loan and buy A for next to nothing. What is paid out is still bounded by the B at hand.
            let owned_b = add_checked(pool.reserve_b, pool.total_debt_b)?;
            if pool.reserve_a == 0 || owned_b == 0 {
                return Err(ContractError::InsufficientLiquidity);
            }
            let fee_keep = BPS_SCALE
                .checked_sub(u128::from(cfg.swap_fee_bps))
                .ok_or(ContractError::Overflow)?;
            if da > 0 && db_amt < 0 {
                // Swap Asset A in -> Asset B out
                let in_a = da as u64;
                let out_b = db_amt.unsigned_abs();
                if out_b == 0 || out_b >= pool.reserve_b {
                    return Err(ContractError::InsufficientLiquidity);
                }
                if out_b < min_out {
                    return Err(ContractError::SlippageExceeded);
                }
                let in_eff = u128::from(in_a).checked_mul(fee_keep).ok_or(ContractError::Overflow)?;
                let lhs = u128::from(out_b)
                    .checked_mul(
                        u128::from(pool.reserve_a)
                            .checked_mul(BPS_SCALE)
                            .and_then(|x| x.checked_add(in_eff))
                            .ok_or(ContractError::Overflow)?,
                    )
                    .ok_or(ContractError::Overflow)?;
                let rhs = u128::from(owned_b)
                    .checked_mul(in_eff)
                    .ok_or(ContractError::Overflow)?;
                if lhs > rhs {
                    return Err(ContractError::Refused);
                }
                pool.reserve_a = add_checked(pool.reserve_a, in_a)?;
                pool.reserve_b -= out_b;
            } else if db_amt > 0 && da < 0 {
                // Swap Asset B in -> Asset A out
                let in_b = db_amt as u64;
                let out_a = da.unsigned_abs();
                if out_a == 0 || out_a >= pool.reserve_a {
                    return Err(ContractError::InsufficientLiquidity);
                }
                if out_a < min_out {
                    return Err(ContractError::SlippageExceeded);
                }
                let in_eff = u128::from(in_b).checked_mul(fee_keep).ok_or(ContractError::Overflow)?;
                let lhs = u128::from(out_a)
                    .checked_mul(
                        u128::from(owned_b)
                            .checked_mul(BPS_SCALE)
                            .and_then(|x| x.checked_add(in_eff))
                            .ok_or(ContractError::Overflow)?,
                    )
                    .ok_or(ContractError::Overflow)?;
                let rhs = u128::from(pool.reserve_a)
                    .checked_mul(in_eff)
                    .ok_or(ContractError::Overflow)?;
                if lhs > rhs {
                    return Err(ContractError::Refused);
                }
                pool.reserve_b = add_checked(pool.reserve_b, in_b)?;
                pool.reserve_a -= out_a;
            } else {
                return Err(ContractError::InvalidDelta);
            }
            POOL.set(db, pool)
        }

        _ => Err(ContractError::InvalidOp),
    }
}
