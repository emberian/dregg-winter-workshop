// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public opening behind a venue commitment, and quotes for the next batch.
//! Keep only a TickGauge template. A claim's evidence and its payer are not part
//! of the snapshot. The ledger, not the caller, selects the state and the clock.

use super::*;
use panzk_zkvm::solana_squared::autopoietic_venue::{
    AutopoieticLeg, AutopoieticMove, AutopoieticVenue, DependencyKind, VenueKey, lp_sub_asset,
};
use panzk_zkvm::solana_squared::market_evidence::Seen;
use panzk_zkvm::solana_squared::market_rule::Feed;
use std::sync::Arc;

pub type Openings = BTreeMap<Root, Arc<AutopoieticLeg>>;

pub(super) fn read(e: &MarketsEnv, r: &mut BinReader<'_>) -> Option<Openings> {
    let mut all = Openings::new();
    for _ in 0..r.u32()? {
        let leg = AutopoieticLeg::from_bytes(r.slice(MOST)?)?;
        let home = super::bearer::lp_home(e, &leg);
        if leg.action != AutopoieticMove::TickGauge || !leg.key.sound()
            || leg.before.gauge.heads.len() != leg.key.feeds.len()
            || all.last_key_value().is_some_and(|(k, _)| k >= &home)
        {
            return None;
        }
        all.insert(home, Arc::new(leg));
    }
    (!all.is_empty()).then_some(all)
}

pub(super) fn backed(ledger: &Ledger, home: &Root, leg: &AutopoieticLeg) -> bool {
    ledger.get(home).and_then(Account::as_vk).is_some_and(|v| {
        v.vk == wide(&short(&leg.key.digest())) && v.commitment == wide(&short(&leg.before.commitment()))
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Position {
    pub epoch: u64,
    pub shares: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Tip {
    pub feed: u32,
    pub block: u64,
}

// A Q62 accumulator has 128 bits. Rescale without losing its top two bits.
fn x64(q62: u128) -> String {
    match q62.checked_mul(4) {
        Some(n) => n.to_string(),
        None => format!("{}{}", (q62 / 10) * 4 + (q62 % 10) * 4 / 10, (q62 % 10) * 4 % 10),
    }
}

pub(super) fn summary(env: &Env, ledger: &Ledger, (home, leg): (&Root, &Arc<AutopoieticLeg>)) -> Value {
    let (k, v, g) = (&leg.key, &leg.before.vault, &leg.before.gauge);
    // The patronage asset can also be the base or the quote. Include reserves
    // once, not just the unspent endowment. Never infer a ticker from an id.
    let held = ledger.get(home).map(Account::holds).unwrap_or_default();
    json!({
        "proofMode": super::ProofMode::lp(env, ledger, home, leg),
        "l1Proved": env.proved,
        "frozenExit": "At freeze the vault pays only your share of lamports. Token reserves and rewards paid in tokens stay locked.",
        "address": hex::encode(address_of(home)), "base": dec(k.base), "lotSize": dec(k.lot_size),
        "quote": dec(k.quote), "reward": dec(k.reward), "lockedReward": net(&held, k.reward).to_string(),
        "dreggAsset": dec(env.dregg_asset), "lockedDregg": net(&held, env.dregg_asset).to_string(),
        "totalShares": dec(v.depth()), "lastSlot": dec(g.last_slot),
        "feePerShareQ62": v.cum_fee.to_string(), "rewardPerShareQ62": v.cum_inc.to_string(),
        "reward_per_share_x64": x64(v.cum_inc),
    })
}

/// Same roots as claims::follow at the start of the next slot. The environment
/// of a node serving a snapshot can be a batch behind or ahead of it.
pub(crate) fn seen(m: &Markets, ledger: &Ledger, inst: Root) -> Result<Seen, String> {
    let mut seen = Seen::default();
    let mut watched = m.watched.clone();
    watched.follow(ledger, None)?;
    seen.ledgers.insert(inst, watched.0);
    m.chains.seen(&mut seen);
    Ok(seen)
}

fn source(feed: &Feed) -> Value {
    match feed {
        Feed::Ledger { inst, key, block, way } => json!({
            "kind": "Ledger", "chain": hex::encode(address_of(inst)), "account": hex::encode(address_of(key)), "block": block, "way": way,
        }),
        Feed::Solana { chain, address, offset } => json!({
            "kind": "Solana", "chain": hex::encode(chain), "account": hex::encode(address), "offset": offset,
        }),
        Feed::Evm { chain, account, slot } => json!({
            "kind": "EVM", "chain": dec(*chain), "account": hex::encode(account), "slot": hex::encode(slot),
        }),
    }
}

fn redemption(k: &VenueKey, next: &AutopoieticVenue, p: &Position, here: &Root, seen: &Seen) -> Result<Value, String> {
    let Position { epoch, shares } = *p;
    if shares == 0 || !next.vault.cohorts.iter().any(|c| c.epoch == epoch && c.shares >= shares) {
        return Err("enter a positive share count within an existing cohort".into());
    }
    let unlocked = epoch < next.gauge.epoch;
    // worth alone also prices immature shares. Check the actual burn before
    // advertising any amount as claimable.
    if unlocked {
        next.step(k, next.gauge.last_slot, &AutopoieticMove::BurnShieldedLp { epoch, shares }, here, seen)?;
    }
    let x = next.vault.worth(epoch, shares)?;
    Ok(json!({
        "epoch": dec(epoch), "shares": dec(shares), "unlocked": unlocked,
        "baseLots": dec(x.base_lots), "quote": dec(x.quote), "fees": dec(x.fees), "patronage": dec(x.patronage),
        "claimableFees": dec(if unlocked { x.fees } else { 0 }),
        "claimableReward": dec(if unlocked { x.patronage } else { 0 }),
        "claims": k.dealer.iter().flat_map(|d| &d.claims).zip(x.claims).map(|(a, n)|
            json!({"asset": dec(*a), "amount": dec(n)})).collect::<Vec<_>>(),
    }))
}

pub(super) fn quote(env: &Env, m: &Markets, ledger: &Ledger, address: &str, position: Option<&Position>, tip: Option<&Tip>, opening: bool) -> Result<Value, String> {
    let home = key_of(&decode_hex_exact("a venue", address)?);
    let leg = m.venues.get(&home).ok_or("no such autopoietic venue")?;
    if !backed(ledger, &home, leg) && super::ProofMode::lp(env, ledger, &home, leg) != super::ProofMode::L1Proof {
        return Err("stale venue opening".into());
    }
    let k = &leg.key;
    let slot = ledger.slot.checked_add(1).ok_or("slot overflow")?;
    let seen = seen(m, ledger, env.inst)?;
    // Every move first resets the epoch if needed and pays the liquidity stream.
    let next = leg.before.step(k, slot, &AutopoieticMove::TickGauge, &env.inst, &seen)?.after;
    let (v, g) = (&next.vault, &next.gauge);
    let bid = |what| dec(next.quote(k, slot, what));
    let position = position.map(|p| redemption(k, &next, p, &env.inst, &seen)).transpose()?;
    let mut relay = None;
    let mut feeds = Vec::new();
    for (i, (f, h)) in k.feeds.iter().zip(&g.heads).enumerate() {
        let stale = slot.saturating_sub(h.clock);
        let finalized = seen.finalized_tip(&f.feed, &env.inst);
        let amount = finalized.and_then(|b| next.relayer_quote(k, i, b, &env.inst, &seen).ok()).map(|(_, n)| n);
        if let Some(t) = tip.filter(|t| t.feed as usize == i) {
            let (_, pay) = next.relayer_quote(k, i, t.block, &env.inst, &seen)?;
            relay = Some(json!({ "feed": i, "block": dec(t.block), "amount": dec(pay) }));
        }
        feeds.push(json!({
            "source": source(&f.feed), "block": dec(h.block), "clock": dec(h.clock), "stale": dec(stale),
            "grace": dec(f.curve.grace), "perSlot": dec(f.curve.per_slot), "cap": dec(f.curve.cap),
            "slotsPerBlock": dec(f.slots_per_block), "fullRefresh": bid(DependencyKind::FinalityRelayer { feed: i }),
            "finalizedTip": finalized.map(dec), "claimable": amount.map(dec),
        }));
    }
    if tip.is_some() && relay.is_none() {
        return Err("no such feed".into());
    }
    let cohorts = v.cohorts.iter().map(|c| json!({
        "epoch": dec(c.epoch), "shares": dec(c.shares), "asset": dec(lp_sub_asset(&wide(&home), c.epoch)),
        "feeStartQ62": c.fee_start.to_string(), "rewardStartQ62": c.inc_start.to_string(),
    })).collect::<Vec<_>>();
    Ok(json!({
        "slot": dec(ledger.slot), "venue": summary(env, ledger, (&home, leg)), "opening": opening.then(|| hex::encode(leg.to_bytes())), "quoteSlot": dec(slot),
        "epoch": dec(g.epoch), "epochSlots": dec(k.epoch_slots), "spent": dec(g.spent), "epochCap": dec(k.epoch_cap),
        "reserveFloor": dec(k.reserve_floor), "endowment": dec(g.endowment), "room": dec(g.room(k)),
        "rewardPerShareQ62": v.cum_inc.to_string(), "reward_per_share_x64": x64(v.cum_inc),
        "feePot": dec(v.fee_pot), "rewardPot": dec(v.inc_pot), "cohorts": cohorts,
        "liquidityPerSlot": bid(DependencyKind::ShieldedLiquidity), "target": dec(k.liquidity.target),
        "proverPerWeight": bid(DependencyKind::CircuitSupercompile), "proverPot": dec(g.kernel.bounty),
        "keeperCap": bid(DependencyKind::BatchKeeper), "keeperPot": dec(g.keeper_pot),
        "compileBps": dec(k.compile_bps), "keeperBps": dec(k.keeper_bps),
        "feeds": feeds, "position": position, "relayer": relay,
    }))
}
