// SPDX-License-Identifier: AGPL-3.0-or-later
//! The markets of [`canonical_markets`] as a network has them: which of them it can open, and what the others wait for.
//!
//! A market is settled by whoever shows the state of a chain, and a receiver takes that where it has followed the chain itself ([`Seen`]). A node follows its own ledger, and the chains that its
//! network's configuration names checkpoints of ([`crate::chains`]): what is under a checkpoint comes in batches, and every receiver checks it alike. A market on any other chain could be opened
//! and paid for, and nobody could settle it, so that at its deadline each leg would be paid an even part, whatever the price did. So it is not opened ([`crate::outcomes::own`] refuses it, whoever sends
//! it), and [`Plan::waits`] says which chains it is for. Nobody's word is taken in the chain's place.
//!
//! When a receiver follows one of them, [`needs`] has it in what it was given, and [`settle`] makes the move from the same evidence as the ledger's own markets are settled by.

use std::collections::BTreeSet;

use panzk_zkvm::solana_squared::canonical_markets::{
    BASE, Canonical, ETHEREUM, OwnPool, ROBINHOOD, SOLANA, Times,
    base_weth_usdc, circuit_cost, collar, eth_density, eth_touches, robinhood_equity, rolling_loan, stake_given_lending,
};
#[cfg(test)]
use panzk_zkvm::solana_squared::fission_clmm::ranges::Ranged;
use panzk_zkvm::solana_squared::market_evidence::{Seen, Shown, Slots, number};
use panzk_zkvm::solana_squared::market_rule::{Feed, Rule, Window};
use panzk_zkvm::solana_squared::partition_market::{Market, Move};
use panzk_zkvm::solana_squared::step::Root;

use crate::chain_heads::{ForkConfig, Layout, LightConfig, PERIOD};
use crate::chain_relayer::{EthereumSource, RelayerConfig, SolanaSource};
use crate::chains::{ChainsConfig, EthereumConfig, Pins, SolanaConfig};
use crate::claims::{ClaimsConfig, Shape};
use crate::outcomes::{Asks, Reads, Watch};

/// A chain that a rule reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Chain {
    /// By its chain id.
    Ethereum(u64),
    /// By its genesis hash.
    Solana([u8; 32]),
    /// A ledger beside this one, by its instance.
    Ledger(Root),
}

/// The chains that `rule` reads beside the ledger its market is in, and that a receiver who has `seen` this much does not follow.
pub fn needs(rule: &Rule, seen: &Seen) -> BTreeSet<Chain> {
    let of = |f: &Feed| match f {
        Feed::Ledger { inst: Feed::HERE, .. } => None,
        Feed::Ledger { inst, .. } => (!seen.ledgers.contains_key(inst)).then_some(Chain::Ledger(*inst)),
        Feed::Solana { chain, .. } => (!seen.solana.contains_key(chain)).then_some(Chain::Solana(*chain)),
        Feed::Evm { chain, .. } => (!seen.evm.contains_key(chain)).then_some(Chain::Ethereum(*chain)),
    };
    rule.paths().iter().filter_map(|p| of(&p.feed)).collect()
}

/// What the numbers of the markets were when they were chosen: each market is about them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Now {
    /// Dollars for an ETH and for a SOL, six places.
    pub eth: u64,
    pub sol: u64,
    /// Lamports for a share of the stake pool, nine places.
    pub share: u64,
    /// What lending ETH pays a year, in hundredths of a percent.
    pub lending: u64,
    /// The ledger's pool of SOL and dollars.
    pub pool: OwnPool,
    /// A contract of the ledger, and the rows that its circuit costs.
    pub contract: Option<(Root, u64)>,
}

/// The canonical markets about `now`, over the windows of `t`.
pub fn cohort(now: &Now, t: &Times) -> Option<Vec<Canonical>> {
    let part = |n: u64, percent: u64| n / 100 * percent;
    let mut all = vec![
        eth_density(now.eth, t)?,
        eth_touches(false, part(now.eth, 90), t)?,
        stake_given_lending(part(100 * now.lending, 80) / 100, part(100 * now.lending, 120) / 100, [now.share + now.share / 10_000, now.share + now.share / 2_000], t)?,
        collar(part(now.sol, 90), part(now.sol, 110), &now.pool, t)?,
    ];
    all.extend(rolling_loan(part(now.sol, 70), part(now.sol, 1), 3, &now.pool, t)?);
    if let Some((contract, rows)) = now.contract {
        all.push(circuit_cost(contract, rows, t)?);
    }
    Some(all)
}

/// Which markets a network opens, and which wait, with the chains they wait for.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Plan {
    pub opens: Vec<ClaimsConfig>,
    pub waits: Vec<(Canonical, BTreeSet<Chain>)>,
}

impl Plan {
    /// In a network whose configuration names the checkpoints `pins`.
    pub fn of(all: Vec<Canonical>, pins: &Pins) -> Result<Self, String> {
        let mut plan = Plan::default();
        for c in all {
            // Somebody can show the ledger's own states and those of a chain that the network follows, and of no other.
            let lacks = pins.lacks(&c.key.rule);
            match lacks.is_empty() {
                true => plan.opens.push(config(&c)?),
                false => plan.waits.push((c, lacks)),
            }
        }
        Ok(plan)
    }
}

/// `c` as a node has it. It looks at the ledger in the slots that its rule asks of the ledger, and from when it opens where it asks other chains alone: their windows are in their own time.
pub fn config(c: &Canonical) -> Result<ClaimsConfig, String> {
    let k = &c.key;
    let mut rule = vec![];
    k.rule.write(&mut rule);
    let paths = k.rule.paths();
    if paths.is_empty() {
        return Err("a rule of nothing".into());
    }
    let here = || paths.iter().filter(|p| matches!(p.feed, Feed::Ledger { inst: Feed::HERE, .. }));
    let from = here().map(|p| p.window.start).min().unwrap_or(k.opens);
    let end = here().map(|p| p.window.end()).max().unwrap_or(from);
    let count = u32::try_from(end - from + 1).map_err(|_| "a window")?;
    Ok(ClaimsConfig {
        name: c.name.clone(),
        reads: Reads::TokensForSol,
        shape: Shape::of(&k.basis).ok_or("a basis that no configuration has")?,
        legs: c.legs.clone(),
        q: k.q,
        watch: Watch { from, every: 1, count, asks: Asks::Last },
        given: None,
        rule_hex: Some(hex::encode(rule)),
        deadline: k.deadline,
        dealer: None,
    })
}

/// The move that settles `m`, of the ledger `here`, by some of `shown`: one piece where that is enough. `None` where a receiver who has `seen` this much would not take any.
pub fn settle(m: &Market, shown: &[Shown], here: &Root, seen: &Seen) -> Option<Move> {
    let resolve = |s: &[Shown]| {
        number(&m.key.rule, s, here, seen).ok().map(|number| Move::Resolve { number, shown: s.to_vec() })
    };
    if shown.len() > 1 {
        for one in shown {
            if let Some(action) = resolve(std::slice::from_ref(one)) {
                return Some(action);
            }
        }
    }
    resolve(shown)
}

/// Real Ethereum mainnet Fulu sync-committee bootstrap (`slot 15,867,904`) + finalized Ethereum block `26,711,054`
/// checkpoint + Base (`8453`) & Robinhood Chain (`4663`) rollups, and of Solana's mainnet the slots whose anchors are given. None is written here: an anchor is of a slot that is over, and a market
/// reads slots about the time it is opened, so whoever starts the network has to have fresh ones.
pub fn demo_chains(anchors: Option<&Slots>) -> ChainsConfig {
    let light = LightConfig {
        slot: 15_867_904,
        committee_root_hex: "53a9a535d36835f90e6d0d3a77d9aad3390215c174b1d6b0eff909f728673e67".into(),
        genesis_validators_root_hex: "4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95".into(),
        window: 2 * PERIOD,
        forks: vec![ForkConfig { slot: 13_164_544, version_hex: "06000000".into(), layout: Layout::Fulu }],
    };
    ChainsConfig {
        ethereum: vec![EthereumConfig {
            chain_id: ETHEREUM,
            final_blocks_hex: vec!["b47f261fda59eaff2b692753cb598c8287c85dd970f86c8b8a191174a0bc6935".into()],
            light: Some(light),
        }],
        solana: anchors.map(|s| SolanaConfig::of(&SOLANA, s)).into_iter().collect(),
        rollups: vec![BASE, ROBINHOOD],
    }
}

/// Slots of Solana from the first sample of the demo's market on SOL to its last.
pub const DEMO_SLOTS: u64 = 64;

/// When the demo's market on SOL reads another chain: ten samples from `start` over [`DEMO_SLOTS`].
const fn samples(start: u64) -> Window {
    Window { start, every: 7, count: 10 }
}

/// When it reads Solana: in the last slots that there are `anchors` of.
pub fn demo_window(anchors: &Slots) -> Result<Window, String> {
    match anchors.span() {
        Some((first, last)) if last - first >= DEMO_SLOTS - 1 => Ok(samples(last - (DEMO_SLOTS - 1))),
        _ => Err(format!("the market on SOL reads {DEMO_SLOTS} slots of Solana in a row, and fewer anchors were given")),
    }
}

/// Live zero-signer canonical markets for a fresh deployed demo cohort, using [`demo_chains`] checkpoints: `ETH/USD` on Ethereum `1`, `Base 8453` WETH/USDC, a Robinhood `equity` where the
/// operator supplies its contract and storage slot, and `SOL/USD` across Ethereum `1`, Solana and the own pool.
///
/// The last needs three pools of Solana at once, so it is opened on the last [`DEMO_SLOTS`] slots of `anchors` and not at all without them. Those slots are over, and whoever reads Solana knows its
/// pools' prices then.
pub fn demo_cohort_markets(clmm: Root, price: [u64; 2], equity: Option<([u8; 20], [u8; 32])>, anchors: Option<&Slots>) -> Result<(ChainsConfig, Vec<ClaimsConfig>), String> {
    cohort_with_spot(clmm, price, equity, anchors, false)
}

pub(crate) fn cohort_with_spot(clmm: Root, price: [u64; 2], equity: Option<([u8; 20], [u8; 32])>, anchors: Option<&Slots>, fixed: bool) -> Result<(ChainsConfig, Vec<ClaimsConfig>), String> {
    let chains = demo_chains(anchors);
    let pins = Pins::of(&chains)?;
    let sol_usd = ((1_000_000_000u128 * u128::from(price[1])) / u128::from(price[0].max(1))) as u64;
    let sol_usd = sol_usd.max(10_000_000);
    let eth_usd = 2_500_000_000u64;
    let hood_usd = 48_000_000u64;
    let own = OwnPool { key: clmm, way: crate::outcomes::spot_path(fixed) };
    let ethereum = Window { start: 26_720_000, every: 1, count: 64 };
    // The markets on Ethereum alone ask nothing of Solana's times.
    let t = Times { ethereum, solana: ethereum, ledger: Window { start: 50, every: 1, count: 8 }, opens: 20, deadline: 100_000 };
    let base_window = Window { start: 73_200_000, every: 1, count: 64 };
    let hood_window = Window { start: 0x0876_0000, every: 1, count: 1 };
    let part = |n: u64, pct: u64| n / 100 * pct;
    let mut all = vec![
        eth_density(eth_usd, &t).ok_or("demo ETH/USD density market")?,
        eth_touches(false, part(eth_usd, 90), &t).ok_or("demo ETH/USD barrier market")?,
        base_weth_usdc(eth_usd, base_window, t.opens, t.deadline).ok_or("demo Base 8453 WETH/USDC market")?,
    ];
    if let Some(slots) = anchors {
        // Four external paths of ten observations span the same 63 intervals, plus eight local samples.
        let solana = demo_window(slots)?;
        let t = Times { ethereum: samples(ethereum.start), solana, ..t };
        all.push(collar(part(sol_usd, 90), part(sol_usd, 110), &own, &t).ok_or("demo SOL/USD collar market")?);
    }
    if let Some((oracle, slot)) = equity {
        all.push(robinhood_equity("HOOD", oracle, slot, hood_usd, hood_window, t.opens, t.deadline)
            .ok_or("demo Robinhood 4663 equity market")?);
    }
    let plan = Plan::of(all, &pins)?;
    if !plan.waits.is_empty() {
        return Err(format!("demo cohort chains lack checkpoints for {} canonical markets", plan.waits.len()));
    }
    for c in &plan.opens {
        c.key(clmm, &pins)?;
    }
    Ok((chains, plan.opens))
}

/// Build a `[relayer]` config for a demo cohort from explicit RPC URLs or `SSQ_*` environment variables.
/// Returns `None` if no external RPC endpoint is supplied.
pub fn demo_relayer_config(
    node_url: Option<String>,
    eth_rpc_url: Option<String>,
    eth_beacon_url: Option<String>,
    base_rpc_url: Option<String>,
    robinhood_rpc_url: Option<String>,
    solana_anchors_url: Option<String>,
) -> Option<RelayerConfig> {
    let env_or = |v: Option<String>, key: &str| v.or_else(|| std::env::var(key).ok().filter(|s| !s.trim().is_empty()));
    let eth_rpc = env_or(eth_rpc_url, "SSQ_ETH_RPC_URL");
    let eth_beacon = env_or(eth_beacon_url, "SSQ_ETH_BEACON_URL");
    let base_rpc = env_or(base_rpc_url, "SSQ_BASE_RPC_URL");
    let hood_rpc = env_or(robinhood_rpc_url, "SSQ_ROBINHOOD_RPC_URL");
    let sol_anchors = env_or(solana_anchors_url, "SSQ_SOLANA_ANCHORS_URL");

    let mut ethereum = Vec::new();
    if let Some(rpc_url) = eth_rpc {
        ethereum.push(EthereumSource { chain_id: ETHEREUM, rpc_url, beacon_url: eth_beacon });
        if let Some(rpc_url) = base_rpc {
            ethereum.push(EthereumSource { chain_id: BASE, rpc_url, beacon_url: None });
        }
        if let Some(rpc_url) = hood_rpc {
            ethereum.push(EthereumSource { chain_id: ROBINHOOD, rpc_url, beacon_url: None });
        }
    }
    let solana = sol_anchors
        .into_iter()
        .map(|anchors_url| SolanaSource { genesis_hex: hex::encode(SOLANA), anchors_url })
        .collect::<Vec<_>>();
    if ethereum.is_empty() && solana.is_empty() {
        return None;
    }
    Some(RelayerConfig {
        node_url,
        poll_interval_ms: 12_000,
        most_wait_ms: 600_000,
        most_bytes: 4 << 20,
        ethereum,
        solana,
    })
}

#[cfg(test)]
#[path = "cohort_feeds_tests.rs"]
pub(crate) mod tests;
