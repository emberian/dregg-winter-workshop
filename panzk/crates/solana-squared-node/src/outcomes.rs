// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the markets of claims of a network come to: a price of the network's own pool over some of its batches, read under the roots of the ledger
//! ([`panzk_zkvm::solana_squared::market_rule`], [`market_evidence`]).
//!
//! **Nobody says the number.** A market's key has a [`Rule`] on the pool's account. When a batch begins, every node has the ledger that the last one left. It keeps that ledger's root
//! ([`Watched::follow`]), and for each market that asks for that slot the pool's price opened under it. The first batch in which that is enough for a market's rule settles it, by itself: whoever
//! makes the batch and whoever checks it find the same number, from the same states, and no key has a part in it. A market whose window nobody could show ends at its deadline.
//!
//! The price at a slot is known when a later slot is settled, so a market settles one batch after the last slot that it needs. One on whether a level was touched needs the first that did.

use panzk_zkvm::solana_squared::fission_clmm::ranges::Ranged;
use panzk_zkvm::solana_squared::market_evidence::{Settled, Shown, show_ledger};
use panzk_zkvm::solana_squared::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window, cell};
use panzk_zkvm::solana_squared::step::{Ledger, Root};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::dec;
use crate::chains::Pins;
use crate::wire::{BinReader, BinWriter};

/// Samples of a market here at most: each is an opening of the ledger in the state of every node.
pub const MOST_SAMPLES: u32 = 64;
/// Slots whose roots a node still has when no market asks for them, for legs that are still to be checked.
const KEPT: u64 = 1 << 12;
/// What one token is, in base units, and one SOL in lamports.
const TOKEN: u64 = 1_000_000;
const SOL: u64 = 1_000_000_000;

/// The price that a market is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Reads {
    /// Base units of the token for one SOL.
    TokensForSol,
    /// Lamports for one token.
    LamportsForToken,
}

/// What is asked of its samples.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "of", rename_all = "snake_case")]
pub enum Asks {
    Last,
    Mean,
    Least,
    Most,
    /// 1 when some sample is at `level` or past it, and 0 when none is.
    Touches { up: bool, level: u64 },
    /// How many samples are from `lo` to `hi`.
    Within { lo: u64, hi: u64 },
}

/// The slots `from`, `from + every`, …, `count` of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Watch {
    pub from: u64,
    pub every: u64,
    pub count: u32,
    #[serde(flatten)]
    pub asks: Asks,
}

/// Another question, whose answer a market is on condition of: the market pays by its own number where the other is in the cell `row` of `cuts`, and its last leg where not.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Given {
    pub watch: Watch,
    pub cuts: Vec<u64>,
    pub row: u32,
}

impl Reads {
    /// The number in the block that has the root of the price ([`Ranged::SPOT`]): lamports for a base unit of the token, the root with 64 bits after the point.
    fn read(self) -> Read {
        let a = Bits { lo: 0, n: 128 };
        match self {
            Reads::LamportsForToken => Read::Square { a, cut: 32, shift: 64, unit: TOKEN },
            Reads::TokensForSol => Read::Inverse { a, cut: 32, shift: 64, unit: SOL },
        }
    }

    /// The number at the pool's price now.
    pub fn of(self, p: &Ranged) -> u64 {
        self.read().of(&[p.pool.sqrt_price as u64, (p.pool.sqrt_price >> 64) as u64, 0, 0])
    }
}

impl Watch {
    pub fn end(&self) -> u64 {
        self.from.saturating_add(u64::from(self.count.saturating_sub(1)).saturating_mul(self.every))
    }

    /// The path of the price `reads` of the pool at `pool`, in the ledger that the market is in.
    fn path(&self, reads: Reads, pool: Root, fixed: bool) -> Path {
        let stat = match self.asks {
            Asks::Last => Stat::Last,
            Asks::Mean => Stat::Mean,
            Asks::Least => Stat::Least,
            Asks::Most => Stat::Most,
            Asks::Touches { up, level } => Stat::Touches { up, level },
            Asks::Within { lo, hi } => Stat::Within { lo, hi },
        };
        let feed = Feed::Ledger { inst: Feed::HERE, key: pool, block: 4, way: spot_path(fixed) };
        Path { feed, read: reads.read(), window: Window { start: self.from, every: self.every, count: self.count }, stat }
    }
}

/// The rule of a market on the price `reads` of the pool at `pool`: what `watch` asks of it, among `cuts` on condition of `given` if there is one.
pub fn rule(reads: Reads, watch: &Watch, given: Option<(&Given, &[u64])>, pool: Root) -> Result<Rule, String> {
    pool_rule(reads, watch, given, pool, false)
}

pub(crate) fn spot_path(fixed: bool) -> Vec<bool> {
    if fixed { panzk_zkvm::solana_squared::fission_clmm::ClmmPool::SPOT.to_vec() } else { Ranged::SPOT.to_vec() }
}

pub(crate) fn pool_rule(reads: Reads, watch: &Watch, given: Option<(&Given, &[u64])>, pool: Root, fixed: bool) -> Result<Rule, String> {
    let own = Rule::Path(watch.path(reads, pool, fixed));
    let rule = match given {
        None => own,
        Some((g, cuts)) => Rule::Given { a: Box::new(Rule::Path(g.watch.path(reads, pool, fixed))), cuts: g.cuts.clone(), row: g.row, b: Box::new(own), then: cuts.to_vec() },
    };
    let samples: u32 = rule.paths().iter().map(|p| p.window.count.min(MOST_SAMPLES + 1)).sum();
    if rule.sound() && samples <= MOST_SAMPLES { Ok(rule) } else { Err(format!("not a question about the pool's price, or one of over {MOST_SAMPLES} samples")) }
}

/// What a node has followed of its own ledger for the markets of claims.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Watched(pub Settled);

impl Watched {
    /// The ledger as the last batch left it. `first`: the earliest slot that a market without an outcome asks for.
    pub fn follow(&mut self, l: &Ledger, first: Option<u64>) -> Result<(), String> {
        self.0.push(l.slot, l.root())?;
        self.0.forget(first.unwrap_or(l.slot).min(l.slot.saturating_sub(KEPT)));
        Ok(())
    }

    pub fn write(&self, w: &mut BinWriter) {
        let all: Vec<_> = self.0.iter().collect();
        w.u32(all.len() as u32);
        for (slot, root) in all {
            w.u64(slot);
            w.root(root);
        }
    }

    pub fn read(r: &mut BinReader<'_>) -> Option<Self> {
        let mut all = Settled::default();
        for _ in 0..r.u32()? {
            all.push(r.u64()?, r.root()?).ok()?;
        }
        Some(Watched(all))
    }
}

/// What the ledger says after the slot that it is at, for each feed of `rule` that asks for it. `sides`: of the account at a key, the two sides of a digest that its commitment is of.
pub fn sample(rule: &Rule, l: &Ledger, sides: &dyn Fn(&Root, &Root) -> Option<[Root; 2]>) -> Vec<Shown> {
    let mut feeds: Vec<&Feed> = rule.paths().into_iter().map(|p| &p.feed).filter(|f| rule.asks(f, l.slot)).collect();
    feeds.sort();
    feeds.dedup();
    let shows = |f: &Feed| match f {
        Feed::Ledger { key, .. } => show_ledger(f, l.slot, l, &|x| sides(key, x)),
        Feed::Solana { .. } | Feed::Evm { .. } => None,
    };
    feeds.into_iter().filter_map(shows).collect()
}

/// A rule in the bytes that a market's key has it in, where somebody can show all that it asks: the ledger's own states, at slots of `watch`, and those of chains that the network follows
/// ([`Pins::admits`]). Of any other chain nobody could show anything, and at the deadline each leg would be paid an even part.
pub fn own(bytes: &[u8], watch: &Watch, pins: &Pins) -> Result<Rule, String> {
    let mut rest = bytes;
    let rule = Rule::read(&mut rest).filter(|r| rest.is_empty() && r.sound()).ok_or("not a rule of a market")?;
    pins.admits(&rule)?;
    let paths = rule.paths();
    // The windows of another chain are in its own blocks or slots, and no slots of the ledger.
    let mut here = paths.iter().filter(|p| matches!(p.feed, Feed::Ledger { inst: Feed::HERE, .. }));
    if !here.all(|p| p.window.start >= watch.from && p.window.end() <= watch.end()) || paths.iter().map(|p| u64::from(p.window.count)).sum::<u64>() > MOST_SAMPLES.into() {
        return Err(format!("a rule on slots that the market does not say it looks at, or one of over {MOST_SAMPLES} samples"));
    }
    Ok(rule)
}

/// What of `shown` a rule needs: one sample where that is enough, as it is where a level was touched, and else all.
pub fn enough(shown: &[Shown], says: impl Fn(&[Shown]) -> bool) -> Option<Vec<Shown>> {
    let one = shown.iter().find(|s| says(std::slice::from_ref(s))).map(|s| vec![s.clone()]);
    one.or_else(|| says(shown).then(|| shown.to_vec()))
}

/// What a market asks, for whoever looks at it.
pub fn view(watch: &Watch, given: Option<&Given>, slot: u64) -> Value {
    let one = |w: &Watch| json!({ "from": dec(w.from), "every": dec(w.every), "count": w.count, "until": dec(w.end()), "asks": w.asks });
    let taken = |w: &Watch| if slot < w.from { 0 } else { ((slot - w.from) / w.every.max(1) + 1).min(w.count.into()) };
    let mut v = one(watch);
    v["taken"] = json!(taken(watch));
    v["given"] = given.map_or(Value::Null, |g| json!({ "watch": one(&g.watch), "taken": taken(&g.watch), "cuts": g.cuts.iter().map(|c| dec(*c)).collect::<Vec<_>>(), "row": g.row }));
    v
}

/// Which cell of `given` a number of its watch is in, for tests and quotes.
pub fn holds(given: &Given, x: u64) -> bool {
    cell(&given.cuts, x) == u64::from(given.row)
}
