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
