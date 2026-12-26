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

/// `n` slots of Solana in a row up to `last`, in each of which nothing is known but its number.
pub(crate) fn numbered_slots(last: u64, n: u64) -> Slots {
    use panzk_zkvm::solana_squared::canonical_markets::fixtures::Solana;
    let mut one = Solana::new(3);
    one.slot(last, &[]);
    let one = one.followed().iter().next().unwrap().clone();
    let mut slots = Slots::default();
    for slot in last + 1 - n..=last {
        slots.push(panzk_zkvm::solana_slot::account_proof::LightClientSlotAnchor { slot, ..one.clone() }).unwrap();
    }
    slots
}

/// The slots that a configuration names of Solana are in a row, each once, and a market reads those alone.
#[test]
fn a_market_on_solana_is_opened_on_slots_that_the_configuration_names() {
    let slots = numbered_slots(486_000_063, 64);
    let named = SolanaConfig::of(&SOLANA, &slots);
    let of = |s: SolanaConfig| Pins::of(&ChainsConfig { solana: vec![s], ethereum: demo_chains(None).ethereum, rollups: vec![] });
    let pins = of(named.clone()).unwrap();
    let on = |start, count| collar(55_000_000, 67_000_000, &now().pool, &Times { solana: Window { start, every: 1, count }, ..times() }).unwrap();
    assert_eq!(pins.admits(&on(486_000_000, 64).key.rule), Ok(()));
    for (start, count) in [(485_999_999, 64), (486_000_001, 64), (486_000_064, 1), (1, 1)] {
        let c = on(start, count);
        assert!(pins.admits(&c.key.rule).unwrap_err().to_string().contains(&format!("nobody could show slots {start} to {}", start + u64::from(count) - 1)));
        assert_eq!(pins.lacks(&c.key.rule), [Chain::Solana(SOLANA)].into());
        assert!(Plan::of(vec![c], &pins).unwrap().opens.is_empty());
    }
    let mut gap = named.clone();
    gap.slot_anchors.remove(7);
    assert!(of(gap).unwrap_err().contains("one left out"));
    let mut two = named;
    two.slot_anchors.push(crate::chains::SlotConfig { anchor_hex: "07".repeat(32), ..two.slot_anchors[0].clone() });
    assert!(of(two).unwrap_err().contains("two anchors of slot 486000000"));
}

/// A demo network's market on SOL, in a node: the slots of Solana that its operator had anchors of are brought, the pools' prices are shown, and it is settled at their middle.
#[cfg(feature = "litesvm-backend")]
fn the_demos_market_on_sol_settles_at_the_price_that_is_shown() {
    use crate::chains::Anchor;
    use crate::claims::Act;
    use crate::markets::{MarketAct, MarketsConfig, tests::Net};
    use panzk_zkvm::solana_squared::canonical_markets::{SOL_USDC, SOL_USDT, fixtures};
    use panzk_zkvm::solana_squared::partition_market::Outcome;

    // The root of units of a dollar for a lamport, with so many bits after the point.
    let root = |dollars: f64, bits: i32| ((dollars / 1e3).sqrt() * 2f64.powi(bits)) as u128;
    let first = 486_000_000;
    let mut solana = fixtures::Solana::new(9);
    for i in 0..DEMO_SLOTS {
        // Each pool is written where the market samples it.
        let pools: Vec<_> = SOL_USDC.iter().zip([61.35, 61.32, 61.33]).filter(|_| i % 7 == 0).map(|((address, at), dollars)| {
            let mut data = vec![9; 700];
            data[*at as usize..][..32].copy_from_slice(&[root(dollars, 64).to_le_bytes(), [0; 16]].concat());
            (*address, data)
        }).collect();
        solana.slot(first + i, &pools);
    }
    let slots = solana.followed();
    let mut ethereum = fixtures::Ethereum::default();
    for number in 26_720_000..26_720_064 {
        let mut word = [0; 32];
        word[16..].copy_from_slice(&root(95.76, 96).to_be_bytes());
        ethereum.block(number, &[(SOL_USDT, [0; 32], word)]);
    }
    let head = fixtures::keccak(&ethereum.headers[0]);
    let mut market = None;
    let mut n = Net::with(|c| {
        let house = crate::config::decode_hex_exact("house", &c.house_pubkey_hex).unwrap();
        let demo = MarketsConfig::demo_cohort(c.asset, c.price, house, Some(&slots)).unwrap();
        c.chains = demo.chains;
        // Nobody can sign for the committee of the mainnet, so the last of the blocks made up is a checkpoint.
        c.chains.ethereum[0].final_blocks_hex.push(hex::encode(head));
        market = demo.claims.into_iter().find(|c| c.name.contains("collar on SOL"));
    });
    let act = |of| MarketAct::Claims { of };
    let opened = n.act(vec![act(Act::Open { of: market.expect("the demo's market on SOL") })]);
    let at = panzk_zkvm::solana_squared::step::claims::key_of(&crate::config::decode_hex_exact("address", opened[0]["address_hex"].as_str().unwrap()).unwrap());
    let rule = n.m().claims[&at].market.key.rule.clone();
    n.act(vec![act(Act::Follow { of: Anchor::Ethereum { chain_id: ETHEREUM, under_hex: hex::encode(head), headers_hex: ethereum.headers.iter().map(hex::encode).collect() } })]);
    for some in slots.iter().collect::<Vec<_>>().chunks(16) {
        n.act(some.iter().map(|a| act(Act::Follow { of: Anchor::Solana { genesis_hex: hex::encode(SOLANA), anchor_hex: hex::encode(a.to_bytes()) } })).collect());
    }
    let mut shown = vec![];
    for p in rule.paths() {
        match &p.feed {
            Feed::Evm { .. } => shown.extend(p.window.times().map(|t| fixtures::shows(&ethereum.tries, &p.feed, t, &ethereum.states[&t]).unwrap())),
            Feed::Solana { .. } => shown.extend(p.window.times().map(|t| solana.shows(&p.feed, t, t).unwrap())),
            // The ledger's own states nobody has to show.
            Feed::Ledger { .. } => {}
        }
    }
    let show = |s: &Shown| {
        let mut b = vec![];
        s.write(&mut b);
        act(Act::Show { market: at, shown_hex: hex::encode(b) })
    };
    let (last, before) = shown.split_last().unwrap();
    for some in before.chunks(8) {
        n.act(some.iter().map(show).collect());
    }
    // With the ledger's own samples all there, one observation short is no number.
    while n.slot() < 62 {
        n.batch(&[], vec![]);
    }
    assert_eq!(n.m().claims[&at].market.state.outcome, None);
    n.act(vec![show(last)]);
    n.batch(&[], vec![]);
    let Some(Outcome::Valid(x)) = n.m().claims[&at].market.state.outcome else { panic!("{:?}", n.m().claims[&at].market.state.outcome) };
    // The ledger's own pool says over 200 dollars and Ethereum's 95.76: the middle of the five is the highest of Solana's three.
    assert!((x as f64 / 61_350_000.0 - 1.0).abs() < 1e-4, "{x}");
    let k = &n.m().claims[&at].market.key;
    let pays = k.pays(&Outcome::Valid(x)).unwrap();
    println!("the demo's market on SOL is settled at {x}, and pays {pays:?} of {}", k.q);
    assert_eq!(pays.iter().sum::<u64>(), k.q);
}

/// A fresh demo cohort opens zero-signer canonical markets across Ethereum 1, Base 8453, and Robinhood 4663 with zero waiting chains and valid relayer configuration, and one on SOL where it
/// has the anchors of enough slots of Solana. That one settles at the price that is shown.
#[test]
fn demo_cohort_seeds_eth_sol_base_and_robinhood_markets_with_checkpoints() {
    let clmm = [3, 1, 4, 1];
    let price = [400_000_000_000, 90_000_000_000];
    // Without anchors nothing of Solana is pinned, and nothing is opened that reads it.
    let (chains, claims) = demo_cohort_markets(clmm, price, None, None).unwrap();
    assert!(chains.solana.is_empty() && !Pins::of(&chains).unwrap().follows(&Chain::Solana(SOLANA)));
    assert_eq!(claims.len(), 3);
    assert!(!claims.iter().any(|c| c.name.contains("SOL")));
    assert!(demo_cohort_markets(clmm, price, None, Some(&numbered_slots(486_000_062, 63))).unwrap_err().contains("fewer anchors"));

    // The window is of the last slots that there are anchors of.
    let slots = numbered_slots(486_000_099, 100);
    let (chains, claims) = demo_cohort_markets(clmm, price, None, Some(&slots)).unwrap();
    assert_eq!(chains.solana[0].slot_anchors.len(), 100);
    let pins = Pins::of(&chains).unwrap();
    assert!(pins.follows(&Chain::Ethereum(ETHEREUM)));
    assert!(pins.follows(&Chain::Ethereum(BASE)));
    assert!(pins.follows(&Chain::Ethereum(ROBINHOOD)));
    assert!(pins.follows(&Chain::Solana(SOLANA)));
    assert_eq!(claims.len(), 4);
    assert!(!claims.iter().any(|c| c.name.contains("Robinhood")));
    let (_, claims) = demo_cohort_markets(clmm, price, Some(([42; 20], [3; 32])), Some(&slots)).unwrap();
    assert_eq!(claims.len(), 5);
    assert!(claims.iter().any(|c| c.name.contains("ETH") && !c.name.contains("Base")));
    assert!(claims.iter().any(|c| c.name.contains("SOL")));
    assert!(claims.iter().any(|c| c.name.contains("Base")));
    assert!(claims.iter().any(|c| c.name.contains("Robinhood")));
    for c in &claims {
        let key = c.key(clmm, &pins).unwrap_or_else(|e| panic!("{}: {e}", c.name));
        for p in key.rule.paths().iter().filter(|p| matches!(p.feed, Feed::Solana { .. })) {
            assert_eq!((p.window.start, p.window.end()), (486_000_036, 486_000_099));
        }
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
    #[cfg(feature = "litesvm-backend")]
    the_demos_market_on_sol_settles_at_the_price_that_is_shown();
}
