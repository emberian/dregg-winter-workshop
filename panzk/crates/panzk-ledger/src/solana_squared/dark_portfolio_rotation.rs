// SPDX-License-Identifier: AGPL-3.0-or-later
//! One locked, fill-or-kill portfolio against 2..=8 SOL books. Private
//! post-opening witnesses only. The caller authenticates the escrow set and
//! book snapshots, and commits the entire result or none of it.
//!
//! Each leg is a fixed number of lots. Conditional on inclusion, the markets
//! are independent. Clear them WITH the legs, then test the joint predicate.
//! Exclusion is absorbing for this batch. There is no sequence of indicative
//! prices, no independent cash escrow per buy and no intermediate cash note.
#![forbid(unsafe_code)]

use super::compact_dark_order::{BatchBorder, CompactMarket, Hash, MAX_ORDER_LOTS, OrderStatus, OrderTerms};
use super::flow_curve::{AggregateExcessDemand, FLOW_TICKS, FlowSide};
use super::flow_keeper::{FlowClear, FlowLadder, GRAINS};
use super::shielded_note::hash32;
use dreggference_wire::pool5::DrgPool5Note;
use std::collections::BTreeSet;

pub const MAX_LEGS: usize = 8;
pub const OUTPUTS: usize = MAX_LEGS + 1;
const NATIVE_SOL_MINT: Hash = [0; 32];
const SPOT: usize = FLOW_TICKS / 2;
const OVERFLOW: &str = "rotation amount out of range";

#[derive(Clone, Copy)]
pub struct Leg {
    pub market: CompactMarket,
    pub side: FlowSide,
    pub lots: u64,
    pub limit_tick: u8,
}

#[derive(Clone, Copy)]
pub struct CrossRate {
    pub source: usize,
    pub target: usize,
    pub numerator: u64,
    pub denominator: u64,
}

impl CrossRate {
    /// x/y >= n/d iff x/n >= y/d. Compare quotient, then remainders,
    /// avoiding a possibly 192-bit product. Price is per grain.
    fn accepts(self, sell: FlowClear, buy: FlowClear) -> bool {
        if self.numerator == 0 {
            return true;
        }
        let x = u128::from(sell.price) * u128::from(buy.size);
        let y = u128::from(buy.price) * u128::from(sell.size);
        let (n, d) = (u128::from(self.numerator), u128::from(self.denominator));
        (x / n, (x % n) * d) >= (y / d, (y % d) * n)
    }
}

/// Funding notes all have the same application tag, committing the complete
/// portfolio, including the original principals and fresh payout capabilities.
/// No independent authority to redirect a refund is given to the keeper.
#[derive(Clone)]
pub struct DarkPortfolioIntent {
    pub batch_id: Hash,
    pub legs: Vec<Leg>,
    pub inputs: Vec<DrgPool5Note>,
    pub cross: CrossRate,
    pub min_sol_change: u64,
    pub owner_root: Hash,
    pub salts: [[u8; 24]; OUTPUTS],
}

impl DarkPortfolioIntent {
    /// Set this as each note's app_tag BEFORE funding. Canonical fixed-width
    /// fields and counts, omitting only the tags themselves to avoid a cycle.
    pub fn escrow_tag(&self) -> Hash {
        let mut body = Vec::new();
        body.extend(self.batch_id);
        body.extend(self.owner_root);
        body.extend(self.salts.as_flattened());
        for n in [
            self.cross.source as u64,
            self.cross.target as u64,
            self.cross.numerator,
            self.cross.denominator,
            self.min_sol_change,
            self.legs.len() as u64,
            self.inputs.len() as u64,
        ] {
            body.extend(n.to_le_bytes());
        }
        for l in &self.legs {
            body.extend(l.market.digest());
            body.extend([l.side as u8, l.limit_tick]);
            body.extend(l.lots.to_le_bytes());
        }
        for n in &self.inputs {
            body.extend(n.asset_id);
            body.extend(n.amount.to_le_bytes());
            body.extend(n.owner_root);
            body.extend(n.salt);
        }
        hash32(b"DRGROTATE/v1", &[&body])
    }

    fn principals(&self, books: &[RotationBook<'_>]) -> Result<[u64; OUTPUTS], String> {
        let r = self.cross;
        if !(2..=MAX_LEGS).contains(&self.legs.len())
            || books.len() != self.legs.len()
            || !(1..=MAX_LEGS).contains(&self.inputs.len())
            || r.denominator == 0
            || self.legs.get(r.source).map(|l| l.side) != Some(FlowSide::Sell)
            || self.legs.get(r.target).map(|l| l.side) != Some(FlowSide::Buy)
            || self.salts.iter().collect::<BTreeSet<_>>().len() != OUTPUTS
        {
            return Err("invalid portfolio shape or rate".into());
        }
        for (i, (l, b)) in self.legs.iter().zip(books).enumerate() {
            if l.market != b.market()
                || l.market.money != NATIVE_SOL_MINT
                || l.market.check().is_err()
                || !(1..=MAX_ORDER_LOTS).contains(&l.lots)
                || usize::from(l.limit_tick) >= FLOW_TICKS
                || self.legs[..i]
                    .iter()
                    .any(|p| p.market.goods == l.market.goods || p.market.venue == l.market.venue)
            {
                return Err("aliased or invalid portfolio market".into());
            }
        }
        let tag = self.escrow_tag();
        let mut amounts = [0u64; OUTPUTS];
        let mut seen = BTreeSet::new();
        for n in &self.inputs {
            if n.amount == 0 || tag == [0; 32] || n.app_tag != tag || !seen.insert(n.commitment()) {
                return Err("unbound or repeated portfolio input".into());
            }
            let i = if n.asset_id == NATIVE_SOL_MINT {
                MAX_LEGS
            } else {
                self.legs
                    .iter()
                    .position(|l| l.market.goods == n.asset_id)
                    .ok_or("unrelated input asset")?
            };
            amounts[i] = amounts[i].checked_add(n.amount).ok_or(OVERFLOW)?;
        }
        Ok(amounts)
    }

    fn emit(&self, amounts: [u64; OUTPUTS]) -> [DrgPool5Note; OUTPUTS] {
        std::array::from_fn(|i| {
            let asset = if i == MAX_LEGS && amounts[i] != 0 {
                NATIVE_SOL_MINT
            } else {
                // A missing slot, including zero SOL change, is a blinded
                // zero of the source asset. Never emit a transit SOL note.
                self.legs.get(i).unwrap_or(&self.legs[self.cross.source]).market.goods
            };
            DrgPool5Note::standard(asset, amounts[i], self.owner_root, self.salts[i])
        })
    }
}

/// A launch tick in DF1 units. Each grain is exactly one token atom.
#[derive(Clone, Copy, Default)]
pub struct CurveBorder {
    pub price: u64,
    pub capacity: BatchBorder,
}

pub struct LaunchSnapshot {
    pub market: CompactMarket,
    pub batch_id: Hash,
    pub sol_reserve: u64,
    pub token_reserve: u64,
    pub ticks: [CurveBorder; FLOW_TICKS],
}

/// Adapter boundary for a live launch. A transition builds a replacement
/// off to the side, including any graduation. It may never mutate the
/// source. The runtime installs replacements after all checks pass.
pub trait LaunchAccount: Sized {
    fn snapshot(&self) -> Result<LaunchSnapshot, String>;
    fn after_rotation(&self, epoch: u64, leg: &Leg, fill: &VenueFill) -> Result<Self, String>;
}

pub enum RotationBook<'a> {
    /// Admitted active peers from the locked compact window.
    Compact {
        market: CompactMarket,
        ladder: FlowLadder,
        peers: &'a [OrderTerms],
    },
    /// A reserved DF1 rotation window with only the curve as counterparty.
    Launch(Box<LaunchSnapshot>),
}

pub struct VenueFill {
    pub clear: FlowClear,
    pub border: BatchBorder,
    pub grains: u64,
    pub launch_batch: Option<Hash>,
}

pub struct PortfolioSettlement {
    /// None means zero grains on every leg. Peer escrows and curves stay put.
    pub fills: Option<Vec<VenueFill>>,
    pub notes: [DrgPool5Note; OUTPUTS],
    pub peers: Vec<PeerSettlement>,
}

pub struct PeerSettlement {
    pub escrow: Hash,
    pub payouts: [DrgPool5Note; 2],
}

impl RotationBook<'_> {
    pub fn market(&self) -> CompactMarket {
        match self {
            Self::Compact { market, .. } => *market,
            Self::Launch(s) => s.market,
        }
    }

    fn quote(&self, leg: Leg) -> Result<Option<VenueFill>, String> {
        let grains = leg.lots * GRAINS; // checked at admission, at most 2^38
        match self {
            Self::Compact { market, ladder, peers } => {
                if ladder.price(127).is_none() || ladder.price(0).is_none() {
                    return Err("invalid rotation ladder".into());
                }
                let mut agg = AggregateExcessDemand {
                    venue_id: market.venue,
                    log_seq: 0,
                    buy_demand_by_tick: [0; FLOW_TICKS],
                    sell_supply_by_tick: [0; FLOW_TICKS],
                };
                let buy = &mut agg.buy_demand_by_tick;
                let sell = &mut agg.sell_supply_by_tick;
                let mut add = |side, tick: u8, lots| -> Result<(), String> {
                    let bin = match side {
                        FlowSide::Buy => &mut buy[usize::from(tick)],
                        FlowSide::Sell => &mut sell[usize::from(tick)],
                    };
                    *bin = bin.checked_add(lots).ok_or(OVERFLOW)?;
                    Ok(())
                };
                add(leg.side, leg.limit_tick, leg.lots)?;
                for t in *peers {
                    t.check_well_funded(ladder, MAX_ORDER_LOTS)
                        .map_err(|e| format!("compact admission: {e:?}"))?;
                    add(t.witness.side, t.witness.limit_tick, t.witness.lots)?;
                }
                for i in 1..FLOW_TICKS {
                    let j = FLOW_TICKS - 1 - i;
                    buy[j] = buy[j].checked_add(buy[j + 1]).ok_or(OVERFLOW)?;
                    sell[i] = sell[i].checked_add(sell[i - 1]).ok_or(OVERFLOW)?;
                }
                // No invisible reserve for division dust. The two sides
                // must cross exactly, including all marginal rations.
                Ok(FlowClear::clearings(ladder, &agg)
                    .into_iter()
                    .find(|c| c.share(leg.side, leg.limit_tick) == GRAINS && c.bought(&agg) == c.sold(&agg))
                    .map(|clear| VenueFill {
                        clear,
                        border: BatchBorder::default(),
                        grains,
                        launch_batch: None,
                    }))
            }
            Self::Launch(s) => {
                // With a single active order DF1 maximizes fill then
                // minimizes distance to spot, breaking ties downwards.
                let mut best = None;
                for (i, t) in s.ticks.iter().enumerate() {
                    let cost = u128::from(grains) * u128::from(t.price);
                    let ok = match leg.side {
                        FlowSide::Buy => {
                            i <= usize::from(leg.limit_tick)
                                && grains <= t.capacity.into
                                && grains < s.token_reserve
                                && cost + u128::from(s.sol_reserve) <= u128::from(u64::MAX)
                        }
                        FlowSide::Sell => {
                            i >= usize::from(leg.limit_tick)
                                && grains <= t.capacity.out
                                && cost <= u128::from(s.sol_reserve)
                                && s.token_reserve.checked_add(grains).is_some()
                        }
                    };
                    if t.price == 0 || (i > 0 && s.ticks[i - 1].price > t.price) {
                        return Err("invalid launch price schedule".into());
                    }
                    if ok && best.is_none_or(|old: usize| i.abs_diff(SPOT) < old.abs_diff(SPOT)) {
                        best = Some(i);
                    }
                }
                Ok(best.map(|i| VenueFill {
                    clear: FlowClear {
                        tick: i as u8,
                        price: s.ticks[i].price,
                        size: 1,
                        k_buy: GRAINS,
                        k_sell: GRAINS,
                    },
                    border: match leg.side {
                        FlowSide::Buy => BatchBorder { into: grains, out: 0 },
                        FlowSide::Sell => BatchBorder { into: 0, out: grains },
                    },
                    grains,
                    launch_batch: Some(s.batch_id),
                }))
            }
        }
    }
}

/// Greatest fixed point of joint admission for one fill-or-kill intent.
/// At the top (all legs present), compute actual uniform rations and costs.
/// A failed component removes the entire intent. The bottom (all legs
/// absent, no portfolio batch) is absorbing. O(128 * m + peer orders).
pub fn solve_coupled_multi_venue_clearing(
    intent: &DarkPortfolioIntent,
    books: &[RotationBook<'_>],
) -> Result<PortfolioSettlement, String> {
    let principal = intent.principals(books)?;
    let refund = || {
        Ok(PortfolioSettlement {
            fills: None,
            notes: intent.emit(principal),
            peers: Vec::new(),
        })
    };
    let mut fills = Vec::with_capacity(books.len());
    let mut amounts = principal;
    let mut available = u128::from(principal[MAX_LEGS]);
    let mut due = 0u128;
    for (i, (leg, book)) in intent.legs.iter().zip(books).enumerate() {
        let Some(fill) = book.quote(*leg)? else { return refund() };
        let cash = u128::from(fill.grains) * u128::from(fill.clear.price);
        let Some(goods) = fill.grains.checked_mul(fill.clear.size) else {
            return refund();
        };
        // No prefix has to fund another prefix. Eight legs * 2^38
        // grains * a 64-bit price fits in u128 for either side.
        let balance = match leg.side {
            FlowSide::Sell => {
                available += cash;
                amounts[i].checked_sub(goods)
            }
            FlowSide::Buy => {
                due += cash;
                amounts[i].checked_add(goods)
            }
        };
        let Some(balance) = balance else { return refund() };
        amounts[i] = balance;
        fills.push(fill);
    }
    let r = intent.cross;
    if !r.accepts(fills[r.source].clear, fills[r.target].clear) || available < due + u128::from(intent.min_sol_change) {
        return refund();
    }
    let Ok(change) = u64::try_from(available - due) else {
        return refund();
    };
    amounts[MAX_LEGS] = change;

    let mut settled = Vec::new();
    let mut seen: BTreeSet<_> = intent.inputs.iter().map(DrgPool5Note::commitment).collect();
    for (book, fill) in books.iter().zip(&fills) {
        if let RotationBook::Compact { market, peers, .. } = book {
            for t in *peers {
                let escrow = t.escrow_note(market).commitment();
                if !seen.insert(escrow) {
                    return Err("duplicate rotation escrow".into());
                }
                let Ok((_, money, goods)) = t.compute_settlement(&fill.clear, OrderStatus::Active) else {
                    return refund();
                };
                settled.push(PeerSettlement {
                    escrow,
                    payouts: [t.money_note(market, money), t.goods_note(market, goods)],
                });
            }
        }
    }
    let notes = intent.emit(amounts);
    for n in notes.iter().chain(settled.iter().flat_map(|p| &p.payouts)) {
        if !seen.insert(n.commitment()) {
            return Err("reused rotation payout".into());
        }
    }
    Ok(PortfolioSettlement {
        fills: Some(fills),
        notes,
        peers: settled,
    })
}

#[cfg(test)]
mod tests {
    use super::super::compact_dark_order::{KeeperMintCap, OrderWitness};
    use super::*;
    use FlowSide::{Buy, Sell};

    fn market(id: u8) -> CompactMarket {
        CompactMarket {
            venue: [id + 32; 32],
            money: NATIVE_SOL_MINT,
            goods: [id; 32],
        }
    }

    fn leg(id: u8, side: FlowSide, lots: u64) -> Leg {
        Leg {
            market: market(id),
            side,
            lots,
            limit_tick: if side == Sell { 0 } else { 127 },
        }
    }

    fn bind(p: &mut DarkPortfolioIntent) {
        let tag = p.escrow_tag();
        for n in &mut p.inputs {
            n.app_tag = tag;
        }
    }

    fn portfolio(legs: Vec<Leg>, inputs: &[(Hash, u64)]) -> DarkPortfolioIntent {
        let mut p = DarkPortfolioIntent {
            legs,
            batch_id: [20; 32],
            cross: CrossRate {
                source: 0,
                target: 1,
                numerator: 2,
                denominator: 1,
            },
            min_sol_change: 0,
            owner_root: [91; 32],
            salts: std::array::from_fn(|i| [i as u8 + 10; 24]),
            inputs: inputs
                .iter()
                .enumerate()
                .map(|(i, &(asset, amount))| DrgPool5Note::standard(asset, amount, [91; 32], [i as u8 + 1; 24]))
                .collect(),
        };
        bind(&mut p);
        p
    }

    fn curve(id: u8, price: u64) -> RotationBook<'static> {
        let ticks = std::array::from_fn(|i| CurveBorder {
            price,
            capacity: if i < SPOT {
                BatchBorder { into: 0, out: 10000 }
            } else {
                BatchBorder { into: 10000, out: 0 }
            },
        });
        RotationBook::Launch(Box::new(LaunchSnapshot {
            market: market(id),
            batch_id: [id; 32],
            sol_reserve: 1_000_000,
            token_reserve: 1_000_000,
            ticks,
        }))
    }

    fn pair() -> DarkPortfolioIntent {
        portfolio(vec![leg(1, Sell, 1), leg(2, Buy, 2)], &[(market(1).goods, GRAINS)])
    }

    #[test]
    fn meme_a_to_b_no_intermediate_sol() {
        let p = pair();
        let s = solve_coupled_multi_venue_clearing(&p, &[curve(1, 14), curve(2, 7)]).unwrap();
        let fills = s.fills.unwrap();
        assert_eq!(fills[0].grains, 256);
        assert_eq!(fills[1].grains, 512);
        assert_eq!(
            fills[0].border.out * fills[0].clear.price,
            fills[1].border.into * fills[1].clear.price
        );
        assert_eq!(s.notes[1], DrgPool5Note::standard(market(2).goods, 512, p.owner_root, p.salts[1]));
        assert!(s.notes.iter().all(|n| n.asset_id != NATIVE_SOL_MINT));
        assert_eq!(s.notes.iter().map(|n| n.amount).sum::<u64>(), 512);
    }

    #[test]
    fn solvent_cross_rate_miss_returns_all_original_notes() {
        let mut p = pair();
        p.cross.numerator = 3;
        bind(&mut p);
        let s = solve_coupled_multi_venue_clearing(&p, &[curve(1, 15), curve(2, 7)]).unwrap();
        assert!(s.fills.is_none() && s.peers.is_empty());
        assert_eq!(s.notes.len(), OUTPUTS);
        assert_eq!(s.notes[0], DrgPool5Note::standard(market(1).goods, 256, p.owner_root, p.salts[0]));
        assert!(s.notes[1..].iter().all(|n| n.amount == 0 && n.asset_id != NATIVE_SOL_MINT));
    }

    #[test]
    fn three_asset_basket_conserves_each_atom_and_pools_fragmented_inputs() {
        let mut p = portfolio(
            vec![leg(1, Sell, 1), leg(2, Buy, 3)],
            &[
                (market(1).goods, 200),
                (market(1).goods, 100),
                (market(2).goods, 37),
                (NATIVE_SOL_MINT, 1800),
            ],
        );
        p.min_sol_change = 8;
        bind(&mut p);
        let s = solve_coupled_multi_venue_clearing(&p, &[curve(1, 14), curve(2, 7)]).unwrap();
        let f = s.fills.unwrap();
        assert_eq!(s.notes[0].amount + f[0].border.out, 300);
        assert_eq!(s.notes[1].amount, 37 + f[1].border.into);
        assert_eq!(s.notes[MAX_LEGS].asset_id, NATIVE_SOL_MINT);
        assert_eq!(s.notes[MAX_LEGS].amount, 8);
        assert_eq!(s.notes[MAX_LEGS].amount + f[1].border.into * 7, 1800 + f[0].border.out * 14);
        p.min_sol_change += 1;
        bind(&mut p);
        let r = solve_coupled_multi_venue_clearing(&p, &[curve(1, 14), curve(2, 7)]).unwrap();
        assert!(r.fills.is_none());
        assert_eq!((r.notes[0].amount, r.notes[1].amount, r.notes[MAX_LEGS].amount), (300, 37, 1800));
    }

    fn peer(id: u8, side: FlowSide, lots: u64, tick: u8, ladder: FlowLadder) -> OrderTerms {
        let unit = ladder.collateral(side, tick).unwrap();
        OrderTerms {
            witness: OrderWitness {
                side,
                lots,
                limit_tick: tick,
                blinding: [id; 32],
                flags: 0,
            },
            cap: KeeperMintCap {
                collateral_per_lot: unit,
                escrow_amount: lots * unit,
                fee_cm: [0; 32],
                money_owner: [71; 32],
                goods_owner: [72; 32],
                salt_out: [id; 24],
                escrow_owner: [73; 32],
                salt_in: [id + 1; 24],
            },
        }
    }

    #[test]
    fn compact_marginal_leg_cancels_the_whole_batch() {
        let ladder = FlowLadder { base: 7, step: 0, size: 1 };
        let supply = [peer(44, Sell, 1, 3, ladder)];
        let books = [
            curve(1, 14),
            RotationBook::Compact {
                market: market(2),
                ladder,
                peers: &supply,
            },
        ];
        let s = solve_coupled_multi_venue_clearing(&pair(), &books).unwrap();
        assert!(s.fills.is_none() && s.peers.is_empty());
        assert_eq!(s.notes[0].amount, 256);
    }

    #[test]
    fn compact_peer_notes_cross_at_the_actual_inclusive_tick() {
        let ladder = FlowLadder { base: 4, step: 1, size: 1 };
        let supply = [peer(44, Sell, 2, 3, ladder)];
        let books = [
            curve(1, 14),
            RotationBook::Compact {
                market: market(2),
                ladder,
                peers: &supply,
            },
        ];
        let s = solve_coupled_multi_venue_clearing(&pair(), &books).unwrap();
        assert_eq!(s.fills.unwrap()[1].clear.tick, 3);
        assert_eq!(s.peers[0].escrow, supply[0].escrow_note(&market(2)).commitment());
        assert_eq!(s.peers[0].payouts[0].amount, 512 * 7);
        assert_eq!(s.notes[1].amount + s.peers[0].payouts[1].amount, 512);
    }

    #[test]
    fn reject_repeated_escrow_unbound_limit_and_aliased_venue() {
        let mut p = pair();
        let solve = |p: &DarkPortfolioIntent| solve_coupled_multi_venue_clearing(p, &[curve(1, 14), curve(2, 7)]);
        p.cross.numerator = 1;
        assert!(solve(&p).is_err());
        p.inputs.push(p.inputs[0]);
        bind(&mut p);
        assert!(solve(&p).is_err());
        p.inputs.pop();
        p.legs[1].market = market(1);
        bind(&mut p);
        assert!(solve_coupled_multi_venue_clearing(&p, &[curve(1, 14), curve(1, 7)]).is_err());
    }

    #[test]
    fn first_leg_can_be_a_buy_and_one_lamport_short_refunds_both_assets() {
        let mut p = portfolio(
            vec![leg(2, Buy, 2), leg(1, Sell, 1)],
            &[(market(1).goods, 256), (NATIVE_SOL_MINT, 255)],
        );
        p.cross = CrossRate {
            source: 1,
            target: 0,
            numerator: 1,
            denominator: 1,
        };
        bind(&mut p);
        let books = [curve(2, 7), curve(1, 13)];
        let miss = solve_coupled_multi_venue_clearing(&p, &books).unwrap();
        assert!(miss.fills.is_none());
        assert_eq!((miss.notes[0].amount, miss.notes[1].amount, miss.notes[8].amount), (0, 256, 255));
        p.inputs[1].amount += 1;
        bind(&mut p);
        let hit = solve_coupled_multi_venue_clearing(&p, &books).unwrap();
        assert!(hit.fills.is_some());
        assert_eq!(hit.notes[0].amount, 512);
        assert!(hit.notes[1..].iter().all(|n| n.asset_id == market(1).goods && n.amount == 0));
    }

    #[test]
    fn rate_is_per_atom_and_never_wraps() {
        let mut r = pair().cross;
        let a = FlowClear {
            price: u64::MAX,
            size: u64::MAX,
            tick: 0,
            k_buy: 256,
            k_sell: 256,
        };
        let b = FlowClear { size: u64::MAX / 2, ..a };
        assert!(!r.accepts(a, b));
        assert!(r.accepts(b, a));
        r.numerator = u64::MAX;
        r.denominator = u64::MAX;
        assert!(r.accepts(a, a));
        assert!(!r.accepts(a, b));
    }

    #[test]
    fn eight_books_buy_before_sell_and_timing() {
        let mut legs = vec![leg(1, Sell, 1), leg(2, Buy, 2)];
        let mut inputs = vec![(market(1).goods, GRAINS)];
        for i in 3..=8 {
            legs.push(leg(i, if i % 2 == 1 { Buy } else { Sell }, 1));
            if i % 2 == 0 {
                inputs.push((market(i).goods, GRAINS));
            }
        }
        let p = portfolio(legs, &inputs);
        let books: Vec<_> = (1..=8).map(|id| curve(id, if id == 1 { 14 } else { 7 })).collect();
        let start = std::time::Instant::now();
        for _ in 0..128 {
            let s = solve_coupled_multi_venue_clearing(std::hint::black_box(&p), &books).unwrap();
            assert_eq!(s.fills.unwrap().len(), 8);
            assert_eq!(s.notes[MAX_LEGS].amount, 0);
        }
        eprintln!("rotation 8 x 128 ticks, mean of 128 runs: {:?}", start.elapsed() / 128);
        let ladder = |i: usize| FlowLadder {
            base: if i == 0 { 14 } else { 7 },
            step: 0,
            size: 1,
        };
        let peers: Vec<_> = p
            .legs
            .iter()
            .enumerate()
            .map(|(i, l)| {
                let (side, limit) = if l.side == Buy { (Sell, 0) } else { (Buy, 127) };
                [peer(41 + i as u8, side, l.lots, limit, ladder(i))]
            })
            .collect();
        let compact: Vec<_> = p
            .legs
            .iter()
            .enumerate()
            .map(|(i, l)| RotationBook::Compact {
                market: l.market,
                ladder: ladder(i),
                peers: &peers[i],
            })
            .collect();
        let start = std::time::Instant::now();
        for _ in 0..128 {
            let s = solve_coupled_multi_venue_clearing(std::hint::black_box(&p), &compact).unwrap();
            assert_eq!(s.peers.len(), 8);
            assert_eq!(s.notes[MAX_LEGS].amount, 0);
        }
        eprintln!(
            "rotation 8 compact books with a peer each, mean of 128 runs: {:?}",
            start.elapsed() / 128
        );
    }
}
