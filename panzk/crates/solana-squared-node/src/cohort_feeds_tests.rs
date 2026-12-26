// SPDX-License-Identifier: AGPL-3.0-or-later
//! Which canonical markets a node opens, and that those it opens it can settle by itself.

use panzk_zkvm::solana_squared::canonical_markets::{ETHEREUM, SOLANA};
use panzk_zkvm::solana_squared::fission_clmm::ranges::Ranged;
use panzk_zkvm::solana_squared::market_evidence::{Blocks, Slots};
use panzk_zkvm::solana_squared::market_rule::Window;

use super::*;
use crate::chains::{ChainsConfig, EthereumConfig};

const CONTRACT: Root = [2, 7, 1, 8];

fn now() -> Now {
    Now {
        eth: 1_589_000_000,
        sol: 61_340_000,
        share: 1_318_625_648,
        lending: 132,
        pool: OwnPool { key: [3, 1, 4, 1], way: Ranged::SPOT.to_vec() },
        contract: Some((CONTRACT, 800)),
    }
}

fn times() -> Times {
    let w = |start, count| Window { start, every: 1, count };
    Times { ethereum: w(26_700_000, 64), solana: w(486_000_000, 64), ledger: w(20, 8), opens: 20, deadline: 2_000 }
}

/// Nobody could settle a market on a chain that no receiver follows, so it waits, and says for which.
#[test]
fn a_market_waits_for_its_chains() {
    let all = cohort(&now(), &times()).unwrap();
    assert_eq!(all.len(), 8);
    let plan = Plan::of(all.clone(), &Pins::default()).unwrap();
    assert_eq!(plan.opens.iter().map(|c| c.name.as_str()).collect::<Vec<_>>(), ["What a circuit will cost"]);
    let (eth, sol) = (Chain::Ethereum(ETHEREUM), Chain::Solana(SOLANA));
    let waits: Vec<_> = plan.waits.iter().map(|w| w.1.iter().copied().collect::<Vec<_>>()).collect();
    assert_eq!(waits, [vec![eth], vec![eth], vec![eth, sol], vec![eth, sol], vec![eth, sol], vec![eth, sol], vec![eth, sol]]);
    // Whoever follows one of them waits for the other alone.
    let seen = Seen { evm: [(ETHEREUM, Blocks::default())].into(), ..Seen::default() };
    assert_eq!(needs(&plan.waits[2].0.key.rule, &seen), [sol].into());
    let seen = Seen { solana: [(SOLANA, Slots::default())].into(), ..seen };
    assert!(all.iter().all(|c| needs(&c.key.rule, &seen).is_empty()));
}

/// What a node opens has the terms of the canonical market, and is refused where it would look at slots that it does not say.
#[test]
fn what_a_node_opens_is_the_market() {
    let c = circuit_cost(CONTRACT, 800, &times()).unwrap();
    let of = config(&c).unwrap();
    let k = of.key([9; 4], &Pins::default()).unwrap();
    assert_eq!((&k.rule, &k.basis, k.q, k.deadline), (&c.key.rule, &c.key.basis, c.key.q, c.key.deadline));
    assert_eq!(of.asks(), (20, 27));
    // Through the configuration's own bytes.
    let back: ClaimsConfig = serde_json::from_str(&serde_json::to_string(&of).unwrap()).unwrap();
    assert_eq!(back, of);
    let other = ClaimsConfig { watch: Watch { from: 21, ..of.watch }, ..of.clone() };
    assert!(other.key([9; 4], &Pins::default()).unwrap_err().starts_with("a rule on slots that the market does not say it looks at"));
    let foreign = config(&cohort(&now(), &times()).unwrap()[0]).unwrap();
    assert_eq!(foreign.key([9; 4], &Pins::default()).unwrap_err(), "this network does not follow Ethereum's chain 1: its configuration names no checkpoint of it");
    // A network whose configuration names a checkpoint of Ethereum opens it, on the canonical market's own terms and from the slot that it opens in.
    let pins = Pins::of(&ChainsConfig { ethereum: vec![EthereumConfig { chain_id: ETHEREUM, final_blocks_hex: vec![hex::encode([7; 32])], light: None }], ..ChainsConfig::default() }).unwrap();
    let canonical = &cohort(&now(), &times()).unwrap()[0];
    let k = foreign.key([9; 4], &pins).unwrap();
    assert_eq!((&k.rule, &k.basis, k.q, k.opens, k.deadline), (&canonical.key.rule, &canonical.key.basis, canonical.key.q, canonical.key.opens, canonical.key.deadline));
    assert_eq!(Plan::of(cohort(&now(), &times()).unwrap(), &pins).unwrap().opens.len(), 3);
    let more = ClaimsConfig { rule_hex: of.rule_hex.as_ref().map(|r| format!("{r}00")), ..of };
    assert_eq!(more.key([9; 4], &Pins::default()).unwrap_err(), "not a rule of a market");
}

/// A fresh demo cohort opens zero-signer canonical markets across Ethereum 1, Solana, Base 8453, and Robinhood 4663
/// with zero waiting chains and valid relayer configuration.
#[test]
fn demo_cohort_seeds_eth_sol_base_and_robinhood_markets_with_checkpoints() {
    let clmm = [3, 1, 4, 1];
    let (chains, claims) = demo_cohort_markets(clmm, [400_000_000_000, 90_000_000_000]).unwrap();
    let pins = Pins::of(&chains).unwrap();
    assert!(pins.follows(&Chain::Ethereum(ETHEREUM)));
    assert!(pins.follows(&Chain::Ethereum(BASE)));
    assert!(pins.follows(&Chain::Ethereum(ROBINHOOD)));
    assert!(pins.follows(&Chain::Solana(SOLANA)));
    assert_eq!(claims.len(), 4);
    assert!(!claims.iter().any(|c| c.name.contains("Robinhood")));
    let (_, claims) = demo_cohort_with_equity(clmm, [400_000_000_000, 90_000_000_000], Some(([42; 20], [3; 32]))).unwrap();
    assert_eq!(claims.len(), 5);
    assert!(claims.iter().any(|c| c.name.contains("ETH") && !c.name.contains("Base")));
    assert!(claims.iter().any(|c| c.name.contains("SOL")));
    assert!(claims.iter().any(|c| c.name.contains("Base")));
    assert!(claims.iter().any(|c| c.name.contains("Robinhood")));
    for c in &claims {
        assert!(c.key(clmm, &pins).is_ok(), "demo claim failed key check: {}", c.name);
    }
    let relayer = demo_relayer_config(
        Some("http://127.0.0.1:18999".into()),
        Some("http://127.0.0.1:8545".into()),
        Some("http://127.0.0.1:5052".into()),
        Some("http://127.0.0.1:9545".into()),
        Some("http://127.0.0.1:9645".into()),
        Some("http://127.0.0.1:9745".into()),
    )
    .expect("relayer config");
    relayer.check(&pins).unwrap();
    assert_eq!(relayer.ethereum.len(), 3);
    assert_eq!(relayer.solana.len(), 1);
}
