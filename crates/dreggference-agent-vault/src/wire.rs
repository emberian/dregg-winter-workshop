// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Closed binary instruction codecs, custom errors, and exact `i128`/`u128`
//! risk-polytope, Farkas dual witness, slippage, and drawdown arithmetic.

use alloc::vec::Vec;
use pinocchio::error::ProgramError;

use crate::state::{
    PinnedPoolEntry, PolytopeRowEntry, BPS_DENOM, MAX_ASSETS, MAX_PINNED_POOLS, MAX_POLYTOPE_ROWS,
    PRICE_SCALE,
};

/// Instruction discriminators.
pub const IX_INIT_VAULT: u8 = 0;
pub const IX_UPDATE_POLICY: u8 = 1;
pub const IX_EXECUTE_TYPED_ACTION: u8 = 2;

/// Closed typed action tags (matching `keygate-solana-policy`).
pub const ACTION_SWAP_PINNED: u8 = 0;
pub const ACTION_REBALANCE_POLYTOPE: u8 = 1;
pub const ACTION_EMERGENCY_PAUSE: u8 = 2;

/// Custom program errors (`ProgramError::Custom(code)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum VaultError {
    InvalidInstruction = 6000,
    InvalidPda = 6001,
    AlreadyInitialized = 6002,
    InvalidAccountData = 6003,
    UnauthorizedOwner = 6004,
    UnauthorizedBroker = 6005,
    VaultPaused = 6006,
    InvalidPolicyConfig = 6007,
    StaleNonce = 6008,
    DeadlineExpired = 6009,
    PoolNotPinned = 6010,
    PoolAssetMismatch = 6011,
    InvalidTradeAmounts = 6012,
    InsufficientBalance = 6013,
    SlippageCapExceeded = 6014,
    OracleSlippageFloorBreached = 6015,
    EpochSpendCapExceeded = 6016,
    CumulativeDrawdownBreached = 6017,
    PolytopeBreached = 6018,
    ForgedSlackWitness = 6019,
    ForgedDualWitness = 6020,
    ArithmeticOverflow = 6021,
    PreBalancesMismatch = 6022,
    InvalidOraclePrice = 6023,
    MissingDualWeight = 6024,
}

#[inline]
pub fn vault_err(e: VaultError) -> ProgramError {
    ProgramError::Custom(e as u32)
}

/// Arguments for `IX_INIT_VAULT`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitVaultArgs {
    pub vault_seed: u64,
    pub broker_signer: [u8; 32],
    pub num_assets: u8,
    pub high_water_mark_usd: u64,
    pub max_drawdown_bps: u16,
    pub epoch_spend_cap: u64,
    pub initial_balances: [u64; MAX_ASSETS],
    pub pinned_pools: Vec<PinnedPoolEntry>,
    pub risk_polytope: Vec<PolytopeRowEntry>,
}

impl InitVaultArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            1 + 8
                + 32
                + 1
                + 8
                + 2
                + 8
                + MAX_ASSETS * 8
                + 2
                + self.pinned_pools.len() * PinnedPoolEntry::LEN
                + self.risk_polytope.len() * PolytopeRowEntry::LEN,
        );
        out.push(IX_INIT_VAULT);
        out.extend_from_slice(&self.vault_seed.to_le_bytes());
        out.extend_from_slice(&self.broker_signer);
        out.push(self.num_assets);
        out.extend_from_slice(&self.high_water_mark_usd.to_le_bytes());
        out.extend_from_slice(&self.max_drawdown_bps.to_le_bytes());
        out.extend_from_slice(&self.epoch_spend_cap.to_le_bytes());
        for bal in &self.initial_balances {
            out.extend_from_slice(&bal.to_le_bytes());
        }
        out.push(self.pinned_pools.len() as u8);
        for p in &self.pinned_pools {
            let mut buf = [0u8; PinnedPoolEntry::LEN];
            p.write_to(&mut buf);
            out.extend_from_slice(&buf);
        }
        out.push(self.risk_polytope.len() as u8);
        for r in &self.risk_polytope {
            let mut buf = [0u8; PolytopeRowEntry::LEN];
            r.write_to(&mut buf);
            out.extend_from_slice(&buf);
        }
        out
    }

    pub fn decode(mut cur: &[u8]) -> Option<Self> {
        let vault_seed = take_u64(&mut cur)?;
        let broker_signer = take_32(&mut cur)?;
        let num_assets = take_u8(&mut cur)?;
        let high_water_mark_usd = take_u64(&mut cur)?;
        let max_drawdown_bps = take_u16(&mut cur)?;
        let epoch_spend_cap = take_u64(&mut cur)?;
        let mut initial_balances = [0u64; MAX_ASSETS];
        for slot in &mut initial_balances {
            *slot = take_u64(&mut cur)?;
        }
        let num_pools = take_u8(&mut cur)? as usize;
        if num_pools > MAX_PINNED_POOLS {
            return None;
        }
        let mut pinned_pools = Vec::with_capacity(num_pools);
        for _ in 0..num_pools {
            let raw = take_slice(&mut cur, PinnedPoolEntry::LEN)?;
            pinned_pools.push(PinnedPoolEntry::read_from(raw)?);
        }
        let num_rows = take_u8(&mut cur)? as usize;
        if num_rows > MAX_POLYTOPE_ROWS {
            return None;
        }
        let mut risk_polytope = Vec::with_capacity(num_rows);
        for _ in 0..num_rows {
            let raw = take_slice(&mut cur, PolytopeRowEntry::LEN)?;
            risk_polytope.push(PolytopeRowEntry::read_from(raw)?);
        }
        if !cur.is_empty() {
            return None;
        }
        Some(Self {
            vault_seed,
            broker_signer,
            num_assets,
            high_water_mark_usd,
            max_drawdown_bps,
            epoch_spend_cap,
            initial_balances,
            pinned_pools,
            risk_polytope,
        })
    }
}

/// Arguments for `IX_UPDATE_POLICY` (owner-signed only).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UpdatePolicyArgs {
    pub broker_signer: [u8; 32],
    pub max_drawdown_bps: u16,
    pub epoch_spend_cap: u64,
    pub paused: u8,
    /// Zero preserves the current mark. A nonzero value may only raise it.
    pub reset_high_water_mark_usd: u64,
    pub pinned_pools: Vec<PinnedPoolEntry>,
    pub risk_polytope: Vec<PolytopeRowEntry>,
}

impl UpdatePolicyArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            1 + 32
                + 2
                + 8
                + 1
                + 8
                + 2
                + self.pinned_pools.len() * PinnedPoolEntry::LEN
                + self.risk_polytope.len() * PolytopeRowEntry::LEN,
        );
        out.push(IX_UPDATE_POLICY);
        out.extend_from_slice(&self.broker_signer);
        out.extend_from_slice(&self.max_drawdown_bps.to_le_bytes());
        out.extend_from_slice(&self.epoch_spend_cap.to_le_bytes());
        out.push(self.paused);
        out.extend_from_slice(&self.reset_high_water_mark_usd.to_le_bytes());
        out.push(self.pinned_pools.len() as u8);
        for p in &self.pinned_pools {
            let mut buf = [0u8; PinnedPoolEntry::LEN];
            p.write_to(&mut buf);
            out.extend_from_slice(&buf);
        }
        out.push(self.risk_polytope.len() as u8);
        for r in &self.risk_polytope {
            let mut buf = [0u8; PolytopeRowEntry::LEN];
            r.write_to(&mut buf);
            out.extend_from_slice(&buf);
        }
        out
    }

    pub fn decode(mut cur: &[u8]) -> Option<Self> {
        let broker_signer = take_32(&mut cur)?;
        let max_drawdown_bps = take_u16(&mut cur)?;
        let epoch_spend_cap = take_u64(&mut cur)?;
        let paused = take_u8(&mut cur)?;
        if paused > 1 {
            return None;
        }
        let reset_high_water_mark_usd = take_u64(&mut cur)?;
        let num_pools = take_u8(&mut cur)? as usize;
        if num_pools > MAX_PINNED_POOLS {
            return None;
        }
        let mut pinned_pools = Vec::with_capacity(num_pools);
        for _ in 0..num_pools {
            let raw = take_slice(&mut cur, PinnedPoolEntry::LEN)?;
            pinned_pools.push(PinnedPoolEntry::read_from(raw)?);
        }
        let num_rows = take_u8(&mut cur)? as usize;
        if num_rows > MAX_POLYTOPE_ROWS {
            return None;
        }
        let mut risk_polytope = Vec::with_capacity(num_rows);
        for _ in 0..num_rows {
            let raw = take_slice(&mut cur, PolytopeRowEntry::LEN)?;
            risk_polytope.push(PolytopeRowEntry::read_from(raw)?);
        }
        if !cur.is_empty() {
            return None;
        }
        Some(Self {
            broker_signer,
            max_drawdown_bps,
            epoch_spend_cap,
            paused,
            reset_high_water_mark_usd,
            pinned_pools,
            risk_polytope,
        })
    }
}

/// Closed typed action + oracle reference prices + Farkas/slack certificate
/// submitted by the broker signer to `IX_EXECUTE_TYPED_ACTION`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecuteTypedActionArgs {
    pub action_kind: u8,
    pub pool_idx: u8,
    pub in_asset: u8,
    pub out_asset: u8,
    pub amount_in: u64,
    pub min_amount_out: u64,
    pub executed_amount_out: u64,
    pub max_slippage_bps: u16,
    pub deadline_slot: u64,
    pub nonce: u64,
    pub pool_id: [u8; 32],
    pub pre_balances: [u64; MAX_ASSETS],
    pub oracle_prices: [u64; MAX_ASSETS],
    pub slacks: Vec<i128>,
    pub dual_weights: Vec<u64>,
    pub dual_dot_b_minus_s: i128,
    pub dual_dot_at_y_x: i128,
}

impl ExecuteTypedActionArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            1 + 4
                + 24
                + 2
                + 16
                + 32
                + MAX_ASSETS * 16
                + 1
                + self.slacks.len() * 16
                + self.dual_weights.len() * 8
                + 32,
        );
        out.push(IX_EXECUTE_TYPED_ACTION);
        out.push(self.action_kind);
        out.push(self.pool_idx);
        out.push(self.in_asset);
        out.push(self.out_asset);
        out.extend_from_slice(&self.amount_in.to_le_bytes());
        out.extend_from_slice(&self.min_amount_out.to_le_bytes());
        out.extend_from_slice(&self.executed_amount_out.to_le_bytes());
        out.extend_from_slice(&self.max_slippage_bps.to_le_bytes());
        out.extend_from_slice(&self.deadline_slot.to_le_bytes());
        out.extend_from_slice(&self.nonce.to_le_bytes());
        out.extend_from_slice(&self.pool_id);
        for b in &self.pre_balances {
            out.extend_from_slice(&b.to_le_bytes());
        }
        for p in &self.oracle_prices {
            out.extend_from_slice(&p.to_le_bytes());
        }
        out.push(self.slacks.len() as u8);
        for s in &self.slacks {
            out.extend_from_slice(&s.to_le_bytes());
        }
        for y in &self.dual_weights {
            out.extend_from_slice(&y.to_le_bytes());
        }
        out.extend_from_slice(&self.dual_dot_b_minus_s.to_le_bytes());
        out.extend_from_slice(&self.dual_dot_at_y_x.to_le_bytes());
        out
    }

    pub fn decode(mut cur: &[u8]) -> Option<Self> {
        let action_kind = take_u8(&mut cur)?;
        if action_kind > ACTION_EMERGENCY_PAUSE {
            return None;
        }
        let pool_idx = take_u8(&mut cur)?;
        let in_asset = take_u8(&mut cur)?;
        let out_asset = take_u8(&mut cur)?;
        let amount_in = take_u64(&mut cur)?;
        let min_amount_out = take_u64(&mut cur)?;
        let executed_amount_out = take_u64(&mut cur)?;
        let max_slippage_bps = take_u16(&mut cur)?;
        let deadline_slot = take_u64(&mut cur)?;
        let nonce = take_u64(&mut cur)?;
        let pool_id = take_32(&mut cur)?;
        let mut pre_balances = [0u64; MAX_ASSETS];
        for slot in &mut pre_balances {
            *slot = take_u64(&mut cur)?;
        }
        let mut oracle_prices = [0u64; MAX_ASSETS];
        for slot in &mut oracle_prices {
            *slot = take_u64(&mut cur)?;
        }
        let num_rows = take_u8(&mut cur)? as usize;
        if num_rows > MAX_POLYTOPE_ROWS {
            return None;
        }
        let mut slacks = Vec::with_capacity(num_rows);
        for _ in 0..num_rows {
            slacks.push(take_i128(&mut cur)?);
        }
        let mut dual_weights = Vec::with_capacity(num_rows);
        for _ in 0..num_rows {
            dual_weights.push(take_u64(&mut cur)?);
        }
        let dual_dot_b_minus_s = take_i128(&mut cur)?;
        let dual_dot_at_y_x = take_i128(&mut cur)?;
        if !cur.is_empty() {
            return None;
        }
        Some(Self {
            action_kind,
            pool_idx,
            in_asset,
            out_asset,
            amount_in,
            min_amount_out,
            executed_amount_out,
            max_slippage_bps,
            deadline_slot,
            nonce,
            pool_id,
            pre_balances,
            oracle_prices,
            slacks,
            dual_weights,
            dual_dot_b_minus_s,
            dual_dot_at_y_x,
        })
    }
}

/// Overflow-proof exact ceil-division of `x * (BPS_DENOM - bps) / BPS_DENOM`.
#[inline]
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

/// Exact slippage floor check against reference oracle prices.
#[inline]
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
    let req = ceil_bps_floor(in_val, max_slippage_bps)?;
    Some(out_val >= req)
}

/// Spend charged to the cap, rounded up to a whole USD-micro.
#[inline]
pub fn compute_notional_usd(amount: u64, price_usd_micro: u64) -> Option<u64> {
    let prod = (amount as u128).checked_mul(price_usd_micro as u128)?;
    if price_usd_micro == 0 {
        return None;
    }
    u64::try_from(prod.div_ceil(PRICE_SCALE)).ok()
}

/// Exact total portfolio NAV in USD-micros across `0..num_assets`.
#[inline]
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

/// Minimum allowed post-trade NAV given high-water mark and `max_drawdown_bps`.
#[inline]
pub fn min_allowed_nav(high_water_mark_usd: u64, max_drawdown_bps: u16) -> Option<u64> {
    let floor = ceil_bps_floor(high_water_mark_usd as u128, max_drawdown_bps)?;
    u64::try_from(floor).ok()
}

/// Checked `i128` dot product `sum_{j=0..num_assets} coeffs[j] * x[j]`.
#[inline]
pub fn row_dot_checked(
    coeffs: &[i64; MAX_ASSETS],
    balances: &[u64; MAX_ASSETS],
    num_assets: usize,
) -> Option<i128> {
    if !(1..=MAX_ASSETS).contains(&num_assets) {
        return None;
    }
    let mut acc: i128 = 0;
    for j in 0..num_assets {
        let term = (coeffs[j] as i128).checked_mul(balances[j] as i128)?;
        acc = acc.checked_add(term)?;
    }
    Some(acc)
}

/// Build an honest slack + Farkas dual witness for `rows[0..num_rows]` over `x_prime`.
pub fn build_polytope_witness(
    rows: &[PolytopeRowEntry],
    num_assets: usize,
    x_prime: &[u64; MAX_ASSETS],
    dual_weights: &[u64],
) -> Result<(Vec<i128>, i128, i128), VaultError> {
    if !(1..=MAX_ASSETS).contains(&num_assets) {
        return Err(VaultError::InvalidPolicyConfig);
    }
    if dual_weights.len() != rows.len() {
        return Err(VaultError::ForgedDualWitness);
    }
    let mut slacks = Vec::with_capacity(rows.len());
    let mut rhs_dual: i128 = 0;
    let mut at_y = [0i128; MAX_ASSETS];

    for (i, row) in rows.iter().enumerate() {
        let lhs = row_dot_checked(&row.coeffs, x_prime, num_assets)
            .ok_or(VaultError::ArithmeticOverflow)?;
        if lhs > row.rhs {
            return Err(VaultError::PolytopeBreached);
        }
        let slack = row
            .rhs
            .checked_sub(lhs)
            .ok_or(VaultError::ArithmeticOverflow)?;
        slacks.push(slack);

        let y = dual_weights[i] as i128;
        if y != 0 {
            let b_minus_s = row
                .rhs
                .checked_sub(slack)
                .ok_or(VaultError::ArithmeticOverflow)?;
            let rhs_term = y
                .checked_mul(b_minus_s)
                .ok_or(VaultError::ArithmeticOverflow)?;
            rhs_dual = rhs_dual
                .checked_add(rhs_term)
                .ok_or(VaultError::ArithmeticOverflow)?;
            for (j, slot) in at_y.iter_mut().enumerate().take(num_assets) {
                let term = y
                    .checked_mul(row.coeffs[j] as i128)
                    .ok_or(VaultError::ArithmeticOverflow)?;
                *slot = slot
                    .checked_add(term)
                    .ok_or(VaultError::ArithmeticOverflow)?;
            }
        }
    }

    let mut lhs_dual: i128 = 0;
    for j in 0..num_assets {
        let term = at_y[j]
            .checked_mul(x_prime[j] as i128)
            .ok_or(VaultError::ArithmeticOverflow)?;
        lhs_dual = lhs_dual
            .checked_add(term)
            .ok_or(VaultError::ArithmeticOverflow)?;
    }

    if lhs_dual != rhs_dual {
        return Err(VaultError::ForgedDualWitness);
    }
    Ok((slacks, rhs_dual, lhs_dual))
}

fn take_slice<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if cur.len() < n {
        return None;
    }
    let (head, tail) = cur.split_at(n);
    *cur = tail;
    Some(head)
}

fn take_u8(cur: &mut &[u8]) -> Option<u8> {
    Some(take_slice(cur, 1)?[0])
}

fn take_u16(cur: &mut &[u8]) -> Option<u16> {
    let b = take_slice(cur, 2)?;
    Some(u16::from_le_bytes([b[0], b[1]]))
}

fn take_u64(cur: &mut &[u8]) -> Option<u64> {
    let b = take_slice(cur, 8)?;
    let mut a = [0u8; 8];
    a.copy_from_slice(b);
    Some(u64::from_le_bytes(a))
}

fn take_i128(cur: &mut &[u8]) -> Option<i128> {
    let b = take_slice(cur, 16)?;
    let mut a = [0u8; 16];
    a.copy_from_slice(b);
    Some(i128::from_le_bytes(a))
}

fn take_32(cur: &mut &[u8]) -> Option<[u8; 32]> {
    let b = take_slice(cur, 32)?;
    let mut a = [0u8; 32];
    a.copy_from_slice(b);
    Some(a)
}
