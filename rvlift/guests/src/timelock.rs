// SPDX-License-Identifier: AGPL-3.0-or-later
//! One timed position per slot, scoped to the opening caller. A deposit may
//! extend the lock. After maturity the owner may withdraw either balance in
//! part or in full. Closing a position releases its slot.

use super::kv_sdk::{ContractCtx, Error, KvStore, Map, Value, Word256};

#[derive(Default)]
struct Position {
    cash: u64,
    tokens: u64,
    unlock: u64,
    asset: u64,
}

impl Value for Position {
    fn decode([cash, tokens, unlock, asset]: Word256) -> Result<Self, Error> {
        Ok(Self { cash, tokens, unlock, asset })
    }
    fn encode(self) -> Word256 {
        [self.cash, self.tokens, self.unlock, self.asset]
    }
}

const POSITIONS: Map<u32, Position> = Map::new();

/// High 32 bits of the signed argument are the minimum unlock slot, low 32
/// bits select the position. A withdrawal specifies zero as the minimum.
pub fn apply(ctx: &ContractCtx, db: &mut KvStore<'_>) -> Result<(), Error> {
    let id = ctx.argument as u32;
    let until = ctx.argument >> 32;
    let mut p = POSITIONS.get(db, id)?.unwrap_or(Position { asset: ctx.asset, ..Position::default() });
    if p.asset != ctx.asset || (ctx.amount == 0 && ctx.lamports == 0) {
        return Err(Error::Refused);
    }
    if ctx.amount < 0 || ctx.lamports < 0 {
        if ctx.lamports > 0 || ctx.amount > 0 || ctx.slot < p.unlock || until != 0 {
            return Err(Error::Refused);
        }
    } else {
        if until <= ctx.slot || until < p.unlock { return Err(Error::Refused); }
        p.unlock = until;
    }
    let adjust = |n: u64, d| n.checked_add_signed(d).filter(|&x| x < 1 << 62).ok_or(Error::Refused);
    p.cash = adjust(p.cash, ctx.lamports)?;
    p.tokens = adjust(p.tokens, ctx.amount)?;
    if p.tokens | p.cash == 0 { POSITIONS.remove(db, id) } else { POSITIONS.insert(db, id, p) }
}

/// Split half of a caller-owned token position from `src = argument as u32` into
/// `dst = (argument >> 32) as u32` (`src != dst`) with zero net vault movement,
/// preserving asset and never shortening the unlock slot (`dst.unlock >= src.unlock`).
pub fn split_move(ctx: &ContractCtx, db: &mut KvStore<'_>) -> Result<(), Error> {
    if ctx.lamports != 0 || ctx.amount != 0 {
        return Err(Error::Refused);
    }
    let src_id = ctx.argument as u32;
    let dst_id = (ctx.argument >> 32) as u32;
    if src_id == dst_id {
        return Err(Error::Refused);
    }
    let mut src = POSITIONS.get(db, src_id)?.ok_or(Error::Refused)?;
    if src.asset != ctx.asset || src.tokens < 2 {
        return Err(Error::Refused);
    }
    let move_tokens = src.tokens / 2;
    let mut dst = POSITIONS.get(db, dst_id)?.unwrap_or(Position {
        cash: 0,
        tokens: 0,
        unlock: src.unlock,
        asset: ctx.asset,
    });
    if dst.asset != ctx.asset || dst.unlock < src.unlock {
        return Err(Error::Refused);
    }
    src.tokens -= move_tokens;
    dst.tokens = dst.tokens.checked_add(move_tokens).filter(|&x| x < 1 << 62).ok_or(Error::Refused)?;
    if src.tokens | src.cash == 0 {
        POSITIONS.remove(db, src_id)?;
    } else {
        POSITIONS.insert(db, src_id, src)?;
    }
    POSITIONS.insert(db, dst_id, dst)
}
