// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state of a wallet, and the floor under what it holds: of each asset, what left in the last window and every
//! allowance still live are together within a cap.

use std::collections::BTreeSet;

use crate::effect::{Asset, Party, SemanticEffect};
use crate::policy::{AssetLimit, Charter, Keys, Limits};
use crate::recovery::Seat;
use crate::wire::Wire;
use crate::{Digest, Refusal};

const BPS: u128 = 10_000;

/// `ceil(x * (10_000 - bps) / 10_000)`, the one rounding of the slippage and drawdown floors: what is
/// left of `x` after a loss of `bps`, rounded against the spender. Exact for every `x`, since the
/// quotient and the remainder of `x` are scaled apart. `None` for `bps` over 10,000.
fn ceil_bps_floor(x: u128, bps: u16) -> Option<u128> {
    let keep = BPS.checked_sub(bps.into())?;
    let whole = (x / BPS).checked_mul(keep)?;
    whole.checked_add((x % BPS * keep).div_ceil(BPS))
}

/// Which gate signed a spend. A cold one is under no cap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tier {
    Hot,
    Standard,
    Cold,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outflow {
    pub time: u64,
    pub asset: Asset,
    pub amount: u128,
}

/// An allowance that may still be pulled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Grant {
    pub asset: Asset,
    pub source: Party,
    pub spender: Party,
    pub left: u128,
    pub redeemable_until: u64,
}

/// An exit the cold gate asked for without witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QueuedExit {
    pub payloads: Digest,
    pub ready: u64,
}

/// What the wallet holds and what it is worth, as the signers of a turn say.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quote(pub Vec<Holding>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Holding {
    pub asset: Asset,
    pub balance: u128,
    /// Of one whole unit, in millionths of a dollar.
    pub price: u64,
}

impl Quote {
    pub(crate) fn write(&self, w: &mut Wire) {
        w.list(&self.0, |w, h| {
            h.asset.write(w);
            w.u128(h.balance).u64(h.price);
        });
    }

    /// The value of `amount`, rounded up for what goes and down for what comes.
    fn value(&self, limits: &Limits, asset: &Asset, amount: u128, up: bool) -> Result<u128, Refusal> {
        let h = self.0.iter().find(|h| h.asset == *asset && h.price > 0).ok_or(Refusal::Unquoted)?;
        let unit = 10u128.pow(limits.asset(asset)?.decimals as u32);
        let whole = amount.checked_mul(h.price as u128).ok_or(Refusal::Overflow)?;
        Ok(if up { whole.div_ceil(unit) } else { whole / unit })
    }

    /// Of every asset with a limit; one that is not quoted is an error and not worth nothing.
    fn total(&self, limits: &Limits) -> Result<u128, Refusal> {
        if self.0.len() != limits.assets.len() {
            return Err(Refusal::Unquoted);
        }
        limits.assets.iter().try_fold(0u128, |sum, l| {
            let h = self.0.iter().find(|h| h.asset == l.asset).ok_or(Refusal::Unquoted)?;
            sum.checked_add(self.value(limits, &l.asset, h.balance, false)?).ok_or(Refusal::Overflow)
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub keys: Keys,
    pub limits: Limits,
    pub key_epoch: u64,
    pub freeze_epoch: u64,
    /// Of spends. Cold turns have their own number, so nobody below the cold gate makes a cold approval stale.
    pub nonce: u64,
    pub cold_nonce: u64,
    pub frozen_until: u64,
    /// The last time that the clock authorities said.
    pub clock: u64,
    /// The outflows of the last window.
    pub log: Vec<Outflow>,
    pub grants: Vec<Grant>,
    pub seats: Vec<Seat>,
    /// Anonymous guardian nullifiers, ordered by recovery request and then by tag.
    pub spent_recovery_nullifiers: BTreeSet<(u64, [u8; 32])>,
    /// Vetoes used in this key epoch, by device.
    pub vetoed: Vec<u8>,
    pub exit: Option<QueuedExit>,
    /// The highest value a standard turn was quoted at.
    pub high_water: u128,
    /// How many turns there were, and the hash chain of them.
    pub turns: u64,
    pub history: Digest,
}

impl State {
    /// A new wallet under `charter`. It does not depend on the charter's Solana address, which on a ledger is derived from it.
    pub fn genesis(charter: &Charter, keys: Keys, limits: Limits, clock: u64) -> Result<Self, Refusal> {
        charter.validate()?;
        keys.validate()?;
        limits.validate()?;
        Ok(State {
            vetoed: vec![0; keys.devices.len()],
            keys,
            limits,
            key_epoch: 0,
            freeze_epoch: 0,
            nonce: 0,
            cold_nonce: 0,
            frozen_until: 0,
            clock,
            log: Vec::new(),
            grants: Vec::new(),
            seats: vec![Seat::default(); charter.recovery.posters.len()],
            spent_recovery_nullifiers: BTreeSet::new(),
            exit: None,
            high_water: 0,
            turns: 0,
            history: charter.ledger_key(),
        })
    }

    /// What a ledger keeps of the wallet.
    pub fn commitment(&self) -> Digest {
        let mut w = Wire::default();
        self.keys.write(&mut w);
        w.raw(&self.limits.digest());
        [self.key_epoch, self.freeze_epoch, self.nonce, self.cold_nonce, self.frozen_until, self.clock].iter().for_each(|&v| {
            w.u64(v);
        });
        w.list(&self.log, |w, o| {
            o.asset.write(w.u64(o.time));
            w.u128(o.amount);
        });
        w.list(&self.grants, |w, g| {
            g.asset.write(w);
            g.source.write(w);
            g.spender.write(w);
            w.u128(g.left).u64(g.redeemable_until);
        });
        w.list(&self.seats, |w, s| s.write(w)).bytes(&self.vetoed);
        w.option(self.exit.as_ref(), |w, e| {
            w.raw(&e.payloads).u64(e.ready);
        });
        w.u128(self.high_water).u64(self.turns).raw(&self.history);
        // Retain the original commitment until the first anonymous opening.
        if !self.spent_recovery_nullifiers.is_empty() {
            w.u64(self.spent_recovery_nullifiers.len() as u64);
            for (lane, tag) in &self.spent_recovery_nullifiers {
                w.u64(*lane).raw(tag);
            }
            return w.digest(b"wallet-authority.state-anonymous/v1");
        }
        w.digest(b"wallet-authority.state/v1")
    }

    /// Of `asset`: what left in the window that ends now, and what allowances may still take.
    pub fn exposure(&self, window: u64, asset: &Asset) -> Result<u128, Refusal> {
        let recent = self.log.iter().filter(|o| o.asset == *asset && self.clock < o.time.saturating_add(window)).map(|o| o.amount);
        let live = self.grants.iter().filter(|g| g.asset == *asset).map(|g| g.left);
        recent.chain(live).try_fold(0u128, |a, b| a.checked_add(b)).ok_or(Refusal::Overflow)
    }

    fn charge(&mut self, asset: Asset, amount: u128) -> Result<(), Refusal> {
        let time = self.clock;
        match self.log.iter_mut().find(|o| o.time == time && o.asset == asset) {
            Some(o) => o.amount = o.amount.checked_add(amount).ok_or(Refusal::Overflow)?,
            None if amount > 0 => self.log.push(Outflow { time, asset, amount }),
            None => {}
        }
        Ok(())
    }

    /// Forget outflows that no window from now on holds.
    pub(crate) fn prune(&mut self, window: u64) {
        let now = self.clock;
        self.log.retain(|o| now < o.time.saturating_add(window));
    }

    /// Take `amount` out of an allowance for `asset` that `spender` has, and count it as gone.
    pub(crate) fn pull(&mut self, asset: Asset, spender: &Party, amount: u128, counted: bool) -> Result<(), Refusal> {
        let g = self.grants.iter_mut().find(|g| g.asset == asset && g.spender == *spender && g.left >= amount).ok_or(Refusal::NoAllowance)?;
        g.left -= amount;
        self.grants.retain(|g| g.left > 0 || g.redeemable_until > 0);
        if counted { self.charge(asset, amount) } else { Ok(()) }
    }

    /// The effects of one transaction, in order. Whatever is refused refuses it whole, since `self` is then dropped.
    pub(crate) fn spend(&mut self, charter: &Charter, tier: Tier, effects: &[SemanticEffect], quote: Option<&Quote>) -> Result<(), Refusal> {
        let limits = self.limits.clone();
        let hot = tier == Tier::Hot;
        let pinned = |p: &Party| if hot && !limits.pinned.contains(p) { Err(Refusal::NotPinned) } else { Ok(()) };
        // What the transaction uses of each asset with a limit, and whether any of it was not exposed before, as the input of
        // a swap through an allowance was.
        let mut used: Vec<(AssetLimit, u128, bool)> = Vec::new();
        let mut expose = |asset: &Asset, amount: u128, new: bool| -> Result<(), Refusal> {
            let l = *limits.asset(asset)?;
            match used.iter_mut().find(|f| f.0.asset == *asset) {
                Some(f) => (f.1, f.2) = (f.1.checked_add(amount).ok_or(Refusal::Overflow)?, f.2 || new),
                None => used.push((l, amount, new)),
            }
            Ok(())
        };
        let (mut gone, mut come) = (Vec::new(), 0u128);
        for e in effects {
            match e {
                SemanticEffect::Transfer { asset, amount, .. } | SemanticEffect::Fee { asset, amount } => {
                    if let SemanticEffect::Transfer { to, .. } = e {
                        pinned(to)?;
                    }
                    if tier != Tier::Cold {
                        expose(asset, *amount, true)?;
                        self.charge(*asset, *amount)?;
                        gone.push((*asset, *amount));
                    }
                }
                SemanticEffect::Swap { venue, sell, amount_in, buy, min_out, through_allowance } => {
                    pinned(venue)?;
                    let q = quote.ok_or(Refusal::Unquoted)?;
                    let least = ceil_bps_floor(q.value(&limits, sell, *amount_in, true)?, limits.max_slippage_bps).ok_or(Refusal::Overflow)?;
                    let back = q.value(&limits, buy, *min_out, false)?;
                    if back < least {
                        return Err(Refusal::Slippage);
                    }
                    if *through_allowance {
                        expose(sell, *amount_in, false)?;
                        self.pull(*sell, venue, *amount_in, tier != Tier::Cold)?;
                    } else if tier != Tier::Cold {
                        expose(sell, *amount_in, true)?;
                        self.charge(*sell, *amount_in)?;
                    }
                    gone.push((*sell, *amount_in));
                    come = come.checked_add(back).ok_or(Refusal::Overflow)?;
                }
                SemanticEffect::Approve { asset, source, spender, amount, redeemable_until } => {
                    if tier == Tier::Cold {
                        return Err(Refusal::Unknown("an allowance at the cold tier: it is counted, so it is a standard spend"));
                    }
                    pinned(spender)?;
                    // A token account on Solana has one delegate. On an EVM chain a new amount in place of a live one lets the
                    // spender take both.
                    let there = |g: &&Grant| g.source == *source && g.asset == *asset && (g.spender == *spender || matches!(source, Party::Solana(_)));
                    if self.grants.iter().any(|g| there(&g)) {
                        return Err(Refusal::AllowanceLive);
                    }
                    expose(asset, *amount, true)?;
                    self.grants.push(Grant { asset: *asset, source: *source, spender: *spender, left: *amount, redeemable_until: *redeemable_until });
                }
                SemanticEffect::Revoke { asset, source, spender } => {
                    let named = |g: &Grant| g.asset == *asset && g.source == *source && spender.is_none_or(|s| s == g.spender);
                    let now = self.clock;
                    if let Some(g) = self.grants.iter().find(|g| named(g) && g.redeemable_until >= now && g.redeemable_until > 0) {
                        return Err(Refusal::PermitRedeemable(g.redeemable_until));
                    }
                    // Until the revocation lands the spender can still pull, so what was left counts as gone.
                    let left = self.grants.iter().filter(|g| named(g)).try_fold(0u128, |a, g| a.checked_add(g.left)).ok_or(Refusal::Overflow)?;
                    self.grants.retain(|g| !named(g));
                    self.charge(*asset, left)?;
                }
                SemanticEffect::AuthorityChange { .. } if tier == Tier::Cold => {}
                SemanticEffect::AuthorityChange { .. } => return Err(Refusal::AuthorityChange),
                SemanticEffect::Call { contract, .. } => pinned(contract)?,
            }
        }
        for (l, amount, new) in &used {
            if hot && *amount > l.tx_cap {
                return Err(Refusal::TxCap { got: *amount, cap: l.tx_cap });
            }
            let (got, cap) = (self.exposure(charter.window, &l.asset)?, if hot { l.hot_cap } else { l.cap });
            if *new && got > cap {
                return Err(Refusal::WindowCap { got, cap });
            }
        }
        if tier == Tier::Standard {
            let q = quote.ok_or(Refusal::Unquoted)?;
            let held = q.total(&limits)?;
            self.high_water = self.high_water.max(held);
            let gone = gone.iter().try_fold(0u128, |sum, (a, n)| sum.checked_add(q.value(&limits, a, *n, true)?).ok_or(Refusal::Overflow))?;
            let left = held.checked_add(come).ok_or(Refusal::Overflow)?.saturating_sub(gone);
            let floor = ceil_bps_floor(self.high_water, limits.max_drawdown_bps).ok_or(Refusal::Overflow)?;
            if left < floor {
                return Err(Refusal::Drawdown { left, floor });
            }
        }
        Ok(())
    }

    /// New limits, which cover what is exposed already.
    pub(crate) fn set_limits(&mut self, charter: &Charter, limits: Limits) -> Result<(), Refusal> {
        limits.validate()?;
        self.prune(charter.window);
        for a in self.log.iter().map(|o| o.asset).chain(self.grants.iter().map(|g| g.asset)) {
            let (got, cap) = (self.exposure(charter.window, &a)?, limits.asset(&a)?.cap);
            if got > cap {
                return Err(Refusal::WindowCap { got, cap });
            }
        }
        (self.limits, self.high_water) = (limits, 0);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::ceil_bps_floor;

    #[test]
    fn a_floor_rounds_up_and_does_not_overflow() {
        assert_eq!(ceil_bps_floor(1_000_000, 50), Some(995_000));
        assert_eq!(ceil_bps_floor(1, 1), Some(1));
        assert_eq!(ceil_bps_floor(10_001, 1), Some(10_000));
        assert_eq!(ceil_bps_floor(u128::MAX, 0), Some(u128::MAX));
        assert_eq!(ceil_bps_floor(u128::MAX, 10_000), Some(0));
        assert_eq!(ceil_bps_floor(7, 10_001), None);
    }
}
