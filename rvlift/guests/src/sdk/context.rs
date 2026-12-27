// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed transaction & multi-asset portfolio context for `ssq_rvcfg_portfolio_kv_leg_v1` guests.
//!
//! Wire layout immediately after `rows[MAX_SLOTS]` in stdin:
//! - `place[14]`:  `tx[4], nonce, slot, account[4], instance[4]`
//! - `caller[4]`:  authenticated counterparty account address
//! - `params[4]`:  `asset, lamports, amount, call_arg`
//! - `meta[4]`:    `tx_mode, num_deltas, active_rows, reserved_zero`
//! - `deltas[MAX_DELTAS]`: `6 * MAX_DELTAS` words (`[home[4], kind, signed_delta]` each)
//!
//! All deltas are signed from the **contract's** perspective:
//! `+n` means the contract receives `n` units; `-n` means the contract pays out `n` units.

use super::hash::{Word256, ZERO};
use super::storage::{Address, ContractError};

pub const PLACE_WORDS: usize = 14;
pub const HEADER_SUFFIX_WORDS: usize = 12; // caller[4] + params[4] + meta[4]
pub const DELTA_WORDS: usize = 6;          // home[4] + kind + signed_delta
pub const MAX_DELTAS_LIMIT: usize = 8;

/// Transaction authentication mode checked by `PortfolioKvLeg.check`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum TxMode {
    /// Mode 0: `"SSQPKTX1"` bundle (zero bearer deltas; SOL + optional single ordinary token).
    Bundle = 0,
    /// Mode 1: `SignedRights.RightsTx` multi-asset bearer portfolio (1..=MAX_DELTAS `OwingPort` deltas).
    Portfolio = 1,
}

/// One authenticated `OwingPort` multi-asset movement of this contract in a `RightsTx`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PortfolioDelta {
    pub home: Address,
    pub kind: u64,
    /// Signed from the contract's perspective (`+` = contract receives, `-` = contract pays).
    pub delta: i64,
}

impl PortfolioDelta {
    pub const EMPTY: Self = Self { home: ZERO, kind: 0, delta: 0 };

    pub fn encode_words(self) -> [u64; DELTA_WORDS] {
        [
            self.home[0],
            self.home[1],
            self.home[2],
            self.home[3],
            self.kind,
            self.delta as u64,
        ]
    }

    pub fn decode_words(w: &[u64; DELTA_WORDS]) -> Self {
        Self {
            home: [w[0], w[1], w[2], w[3]],
            kind: w[4],
            delta: w[5] as i64,
        }
    }
}

/// Full authenticated contract invocation context bound by `ClosingBook` lane 18 (+ lane 19 in
/// `TxMode::Portfolio`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context<const MAX_DELTAS: usize> {
    pub tx: Word256,
    pub nonce: u64,
    pub slot: u64,
    pub account: Address,
    pub instance: Word256,
    pub caller: Address,
    pub asset: u64,
    pub lamports: i64,
    pub amount: i64,
    /// Signed 64-bit call argument (`Bundle` intent argument in Mode 0; `RightsTx.number` in Mode 1).
    pub call_arg: u64,
    pub mode: TxMode,
    pub num_deltas: usize,
    pub active_rows: usize,
    pub deltas_buf: [PortfolioDelta; MAX_DELTAS],
}

impl<const MAX_DELTAS: usize> Context<MAX_DELTAS> {
    /// Total number of u64 words after `rows[MAX_SLOTS]` in stdin.
    pub const fn tail_words() -> usize {
        PLACE_WORDS + HEADER_SUFFIX_WORDS + DELTA_WORDS * MAX_DELTAS
    }

    /// Decode directly from fixed-size `head[26]` (`place[14] ++ caller[4] ++ params[4] ++ meta[4]`)
    /// and `deltas[MAX_DELTAS][6]` arrays without requiring `generic_const_exprs` in `no_std` guests.
    pub fn decode_parts(
        head: &[u64; PLACE_WORDS + HEADER_SUFFIX_WORDS],
        raw_deltas: &[[u64; DELTA_WORDS]; MAX_DELTAS],
    ) -> Result<Self, ContractError> {
        if MAX_DELTAS == 0 || MAX_DELTAS > MAX_DELTAS_LIMIT {
            return Err(ContractError::Layout);
        }
        let read4 = |i: usize| [head[i], head[i + 1], head[i + 2], head[i + 3]];
        let tx = read4(0);
        let nonce = head[4];
        let slot = head[5];
        let account = read4(6);
        let instance = read4(10);
        let caller = read4(14);
        let asset = head[18];
        let lamports = head[19] as i64;
        let amount = head[20] as i64;
        let call_arg = head[21];
        let mode = match head[22] {
            0 => TxMode::Bundle,
            1 => TxMode::Portfolio,
            _ => return Err(ContractError::Layout),
        };
        let num_deltas = usize::try_from(head[23]).map_err(|_| ContractError::Layout)?;
        let active_rows = usize::try_from(head[24]).map_err(|_| ContractError::Layout)?;
        let reserved = head[25];
        if reserved != 0 || num_deltas > MAX_DELTAS || active_rows == 0 {
            return Err(ContractError::Layout);
        }
        if (mode == TxMode::Bundle && num_deltas != 0)
            || (mode == TxMode::Portfolio && num_deltas == 0)
        {
            return Err(ContractError::Layout);
        }
        let mut deltas_buf = [PortfolioDelta::EMPTY; MAX_DELTAS];
        for j in 0..MAX_DELTAS {
            let raw = raw_deltas[j];
            let d = PortfolioDelta::decode_words(&raw);
            if j < num_deltas {
                if d.delta == 0 {
                    return Err(ContractError::InvalidDelta);
                }
            } else if raw.iter().any(|&x| x != 0) {
                return Err(ContractError::Layout);
            }
            deltas_buf[j] = d;
        }
        Ok(Self {
            tx,
            nonce,
            slot,
            account,
            instance,
            caller,
            asset,
            lamports,
            amount,
            call_arg,
            mode,
            num_deltas,
            active_rows,
            deltas_buf,
        })
    }

    /// Decode `place ++ caller ++ params ++ meta ++ deltas` from a flat stdin tail slice.
    pub fn decode_tail(w: &[u64]) -> Result<Self, ContractError> {
        if w.len() != Self::tail_words() {
            return Err(ContractError::Layout);
        }
        let head: &[u64; PLACE_WORDS + HEADER_SUFFIX_WORDS] =
            w[..PLACE_WORDS + HEADER_SUFFIX_WORDS].try_into().map_err(|_| ContractError::Layout)?;
        let mut raw_deltas = [[0u64; DELTA_WORDS]; MAX_DELTAS];
        for j in 0..MAX_DELTAS {
            let base = PLACE_WORDS + HEADER_SUFFIX_WORDS + DELTA_WORDS * j;
            raw_deltas[j].copy_from_slice(&w[base..base + DELTA_WORDS]);
        }
        Self::decode_parts(head, &raw_deltas)
    }

    /// Low 8 bits of `call_arg`: canonical operation / method selector.
    #[inline(always)]
    pub const fn op(&self) -> u8 {
        (self.call_arg & 0xFF) as u8
    }

    /// High 56 bits of `call_arg`: signed method parameter (price, slippage floor, or target tag).
    #[inline(always)]
    pub const fn arg_u56(&self) -> u64 {
        self.call_arg >> 8
    }

    /// Pack `(op, arg_u56)` into a single signed `call_arg` (`arg_u56` must fit in 56 bits).
    #[inline(always)]
    pub const fn pack_call_arg(op: u8, arg_u56: u64) -> Result<u64, ContractError> {
        if (arg_u56 >> 56) != 0 {
            return Err(ContractError::Overflow);
        }
        Ok((arg_u56 << 8) | (op as u64))
    }

    /// Slice of all active multi-asset `OwingPort` bearer deltas in this transaction.
    #[inline(always)]
    pub fn portfolio_deltas(&self) -> &[PortfolioDelta] {
        &self.deltas_buf[..self.num_deltas]
    }

    /// Return the exact signed delta for `(home, kind)` (or `0` if absent). Refuses duplicate
    /// `(home, kind)` entries in `portfolio_deltas`.
    pub fn delta_of(&self, home: Address, kind: u64) -> Result<i64, ContractError> {
        let mut found: Option<i64> = None;
        for d in self.portfolio_deltas() {
            if d.home == home && d.kind == kind {
                if found.is_some() {
                    return Err(ContractError::InvalidDelta);
                }
                found = Some(d.delta);
            }
        }
        Ok(found.unwrap_or(0))
    }

    /// Verify that EVERY active portfolio delta belongs strictly to `expected_home` and one of
    /// `allowed_kinds`, with no duplicates and no unexpected ordinary SOL/SPL movements.
    pub fn require_only_portfolio_assets(
        &self,
        expected_home: Address,
        allowed_kinds: &[u64],
    ) -> Result<(), ContractError> {
        if self.mode != TxMode::Portfolio || self.lamports != 0 || self.amount != 0 {
            return Err(ContractError::InvalidDelta);
        }
        let ds = self.portfolio_deltas();
        for (i, d) in ds.iter().enumerate() {
            if d.home != expected_home || !allowed_kinds.contains(&d.kind) {
                return Err(ContractError::InvalidDelta);
            }
            for other in &ds[..i] {
                if other.home == d.home && other.kind == d.kind {
                    return Err(ContractError::InvalidDelta);
                }
            }
        }
        Ok(())
    }

    /// Ordinary `(lamports, amount)` gain words echoed to stdout for `ClosingBook` lane 18.
    #[inline(always)]
    pub const fn gains(&self) -> [u64; 2] {
        [self.lamports as u64, self.amount as u64]
    }
}
