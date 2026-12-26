// SPDX-License-Identifier: AGPL-3.0-or-later
//! Markets on Ethereum and on Solana through a node: the network's configuration names checkpoints, somebody brings what is under them and shows the states that the markets ask, and the next
//! batch settles each by itself. A member that proves nothing makes the same batches ([`Net::batch`]), and what is forged, or under no checkpoint, is refused for its reason.
//!
//! Ethereum is the mainnet as it was recorded at block 26,651,203 (`consensus/ethcap`): the checkpoint is that block's hash, and the number is a price of Uniswap's pool of USDC and WETH in
//! its state and in the state of the block before. The slots of Solana are made up ([`Solana`]): their tables and openings are those of a real slot, and the anchors are the configuration's word.

use std::path::PathBuf;

use panzk_zkvm::solana_squared::canonical_markets::USDC_WETH;
use panzk_zkvm::solana_squared::canonical_markets::fixtures::{Solana, Tries, items, keccak, shows, text};
use panzk_zkvm::solana_squared::market_evidence::{Seen, number};
use panzk_zkvm::solana_squared::market_rule::{Bits, Path, Read, Stat, Window};
use panzk_zkvm::solana_squared::partition_market::Outcome;
use panzk_zkvm::solana_squared::step::claims::key_of;

use super::*;
use crate::claims::{Act, ClaimsConfig, Shape};
use crate::markets::MarketAct;
use crate::markets::tests::Net;
use crate::outcomes::{Asks, Reads, Watch};

const MAINNET: u64 = 1;
const BLOCK: u64 = 26_651_203;
/// A chain of Solana that never was, and an account of it.
const GENESIS: [u8; 32] = [0x53; 32];
const ACCOUNT: [u8; 32] = [0x77; 32];
const SLOT: u64 = 482_000_000;

fn after<'a>(text: &'a str, name: &str) -> &'a str {
    &text[text.find(&format!("\"{name}\":")).unwrap() + name.len() + 3..]
}

fn unhex(s: &str) -> Vec<u8> {
    hex::decode(s.trim_start_matches("0x")).unwrap()
}

/// The recorded block: the nodes of its state and of the state before it, its hash, and the headers from it back.
fn mainnet() -> (Tries, [u8; 32], Vec<Vec<u8>>) {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../../consensus/ethcap/mainnet/{BLOCK}"));
    let mut tries = Tries::default();
    ["pre.nodes", "post.nodes"].iter().for_each(|f| tries.take(&std::fs::read(dir.join(f)).unwrap()));
    let block = std::fs::read_to_string(dir.join("block.json")).unwrap();
    let l = after(&block, "headers");
    let mut headers: Vec<Vec<u8>> = l[..l.find(']').unwrap()].split('"').filter(|x| x.starts_with("0x")).map(unhex).collect();
    headers.reverse();
    let hash = unhex(after(&block, "hash").split('"').find(|x| x.starts_with("0x")).unwrap()).try_into().unwrap();
    (tries, hash, headers)
}

/// Dollars for an ETH, six places, as the pool has it after the two last blocks: their mean.
fn price() -> (Feed, Rule) {
    let feed = Feed::Evm { chain: MAINNET, account: USDC_WETH, slot: [0; 32] };
    let read = Read::Inverse { a: Bits { lo: 0, n: 160 }, cut: 80, shift: 32, unit: 1_000_000_000_000_000_000 };
    (feed.clone(), Rule::Path(Path { feed, read, window: Window { start: BLOCK - 1, every: 1, count: 2 }, stat: Stat::Mean }))
}

/// The first eight bytes of the account's data, as the slots `SLOT + 1` and `SLOT + 2` left them: the last.
fn word() -> (Feed, Rule) {
    let feed = Feed::Solana { chain: GENESIS, address: ACCOUNT, offset: 0 };
    (feed.clone(), Rule::Path(Path { feed, read: Read::Whole(Bits { lo: 0, n: 64 }), window: Window { start: SLOT + 1, every: 1, count: 2 }, stat: Stat::Last }))
}

/// A market of two ranges about `cut` on `rule`, which the ledger tries to settle from `from` on.
fn market(name: &str, rule: &Rule, cut: u64, from: u64) -> ClaimsConfig {
    let mut bytes = vec![];
    rule.write(&mut bytes);
    ClaimsConfig {
        name: name.into(),
        reads: Reads::TokensForSol,
        shape: Shape::Ranges { cuts: vec![cut] },
        legs: vec!["Under".into(), "Over".into()],
        q: 1_000_000,
        watch: Watch { from, every: 1, count: 1, asks: Asks::Last },
        given: None,
        rule_hex: Some(hex::encode(bytes)),
        deadline: from + 60,
        dealer: None,
    }
}

fn act(of: Act) -> MarketAct {
    MarketAct::Claims { of }
}

fn headers_under(under: &[u8; 32], headers: &[Vec<u8>]) -> Act {
    Act::Follow { of: Anchor::Ethereum { chain_id: MAINNET, under_hex: hex::encode(under), headers_hex: headers.iter().map(hex::encode).collect() } }
}

fn slot_of(anchor: &[u8]) -> Act {
    Act::Follow { of: Anchor::Solana { genesis_hex: hex::encode(GENESIS), anchor_hex: hex::encode(anchor) } }
}

fn show(market: Root, s: &Shown) -> Act {
    let mut b = vec![];
    s.write(&mut b);
    Act::Show { market, shown_hex: hex::encode(b) }
}

fn data(n: u64) -> Vec<u8> {
    [&n.to_le_bytes()[..], &[0; 40]].concat()
}

#[test]
fn markets_on_ethereum_and_solana_settle_by_what_is_shown_under_checkpoints() {
    let (tries, head, headers) = mainnet();
    // Four slots of Solana: the account is written in the first and the third.
    let mut solana = Solana::new(0x5a);
    solana.slot(SLOT, &[(ACCOUNT, data(70))]);
    solana.slot(SLOT + 1, &[]);
    solana.slot(SLOT + 2, &[(ACCOUNT, data(130))]);
    solana.slot(SLOT + 3, &[]);
    let anchors: Vec<Vec<u8>> = solana.followed().iter().map(|a| a.to_bytes()).collect();
    // One that the configuration does not name: the same slot, with another account's data.
    let mut other = Solana::new(0x5b);
    other.slot(SLOT, &[(ACCOUNT, data(71))]);
    let unnamed = other.followed().iter().next().unwrap().to_bytes();

    let chains = ChainsConfig {
        ethereum: vec![EthereumConfig { chain_id: MAINNET, final_blocks_hex: vec![hex::encode(head)], light: None }],
        solana: vec![SolanaConfig::of(&GENESIS, &solana.followed())],
        rollups: vec![],
    };
    let mut n = Net::with(|c| c.chains = chains.clone());
    assert_eq!(n.e().chains, Pins::of(&chains).unwrap());
    assert_eq!(n.m().chains, Followed::default());

    // --- The markets ---

    let ((eth_feed, eth_rule), (sol_feed, sol_rule)) = (price(), word());
    let from = n.slot() + 2;
    // A chain that the configuration names no checkpoint of: nobody could show it, and the market is not opened.
    let elsewhere = Rule::Path(Path { feed: Feed::Evm { chain: 5, account: USDC_WETH, slot: [0; 32] }, ..eth_rule.paths()[0].clone() });
    assert!(n.refused(act(Act::Open { of: market("On another chain", &elsewhere, 1, from) })).contains("does not follow Ethereum's chain 5"));
    // Nor slots of a chain that it follows elsewhere: before the first that is named, and past the last.
    for start in [SLOT - 1, SLOT + 3] {
        let outside = Rule::Path(Path { window: Window { start, every: 1, count: 2 }, ..sol_rule.paths()[0].clone() });
        assert!(n.refused(act(Act::Open { of: market("On other slots", &outside, 1, from) })).contains(&format!("nobody could show slots {start} to {}", start + 1)));
    }
    let opened = n.act(vec![
        act(Act::Open { of: market("ETH over 1,000 dollars", &eth_rule, 1_000_000_000, from) }),
        act(Act::Open { of: market("The word over 100", &sol_rule, 100, from) }),
    ]);
    let at: Vec<Root> = opened.iter().map(|v| key_of(&hex::decode(v["address_hex"].as_str().unwrap()).unwrap().try_into().unwrap())).collect();
    let (eth, sol) = (at[0], at[1]);

    // What shows each. The price is in the states of the two blocks; the word is in the first slot's table and the third's, and the second slot is silent of the account.
    let state = |number: u64| -> [u8; 32] {
        let h = &headers[(BLOCK - number) as usize];
        text(items(h)[3]).try_into().unwrap()
    };
    let prices: Vec<Shown> = [BLOCK - 1, BLOCK].iter().map(|b| shows(&tries, &eth_feed, *b, &state(*b)).unwrap()).collect();
    let words = [solana.shows(&sol_feed, SLOT, SLOT + 1).unwrap(), solana.shows(&sol_feed, SLOT + 2, SLOT + 2).unwrap()];

    // Nothing was brought yet, so nothing is shown: each refusal says of which chain.
    let pins = n.e().chains.clone();
    let none = n.m().chains.clone();
    assert_eq!(none.shows(&eth_rule, &n.member.inst, &prices[0]), Err(Refused::Unanchored(Chain::Ethereum(MAINNET))));
    assert_eq!(none.shows(&sol_rule, &n.member.inst, &words[0]), Err(Refused::Unanchored(Chain::Solana(GENESIS))));
    assert!(n.refused(act(show(eth, &prices[0]))).contains("nothing of Ethereum's chain 1 was brought"));

    // --- Ethereum: headers under the checkpoint ---

    // A header that has the checkpoint's state root and another number has another hash: nobody numbers a state as it likes.
    let fields = items(&headers[0]);
    let body: Vec<u8> = fields.iter().enumerate().flat_map(|(i, f)| if i == 8 { vec![0x84, 0x01, 0x96, 0xaa, 0x00] } else { f.to_vec() }).collect();
    let forged = [&[0xf9, (body.len() >> 8) as u8, body.len() as u8][..], &body].concat();
    assert_eq!(items(&forged)[3], fields[3]);
    let mut f = none.clone();
    assert!(matches!(f.take(&pins, &Anchor::Ethereum { chain_id: MAINNET, under_hex: hex::encode(head), headers_hex: vec![hex::encode(&forged)] }), Err(Refused::Headers(_))));
    // Headers under a hash that is no checkpoint, though it is a real block's: the block before the checkpoint, which no header taken names yet.
    let parent = keccak(&headers[1]);
    assert_eq!(f.take(&pins, &Anchor::Ethereum { chain_id: MAINNET, under_hex: hex::encode(parent), headers_hex: vec![hex::encode(&headers[1])] }), Err(Refused::NotFinal { chain: Chain::Ethereum(MAINNET), named: parent }));
    // Headers with one left out, a chain that is not followed, and nothing at all.
    let gapped = [headers[0].clone(), headers[2].clone()];
    assert!(matches!(f.take(&pins, &Anchor::Ethereum { chain_id: MAINNET, under_hex: hex::encode(head), headers_hex: gapped.iter().map(hex::encode).collect() }), Err(Refused::Headers(_))));
    assert_eq!(f.take(&pins, &Anchor::Ethereum { chain_id: 5, under_hex: hex::encode(head), headers_hex: vec![hex::encode(&headers[0])] }), Err(Refused::NotFollowed(Chain::Ethereum(5))));
    assert!(matches!(f.take(&pins, &Anchor::Ethereum { chain_id: MAINNET, under_hex: hex::encode(head), headers_hex: vec![] }), Err(Refused::TooMuch(_))));
    assert_eq!(f, none, "nothing is kept of what was refused");
    for refused in [headers_under(&head, std::slice::from_ref(&forged)), headers_under(&parent, &headers[1..2]), headers_under(&head, &gapped)] {
        assert!(!n.refused(act(refused)).is_empty());
    }

    // The checkpoint's header alone, then the two before it under the parent that it names, then two more.
    let told = n.act(vec![act(headers_under(&head, &headers[..1])), act(headers_under(&parent, &headers[1..3]))]);
    assert_eq!((told[0]["from"].as_str(), told[1]["to"].as_str()), (Some("26651203"), Some("26651201")));
    n.act(vec![act(headers_under(&keccak(&headers[3]), &headers[3..5]))]);
    let followed = &n.m().chains.ethereum[&MAINNET];
    assert_eq!(followed.blocks.iter().map(|b| b.0).collect::<Vec<_>>(), (BLOCK - 4..=BLOCK).collect::<Vec<_>>());
    assert_eq!(followed.blocks.state_root(BLOCK), Some(&state(BLOCK)));
    assert_eq!(followed.below.keys().copied().collect::<Vec<_>>(), [keccak(&headers[5])]);
    // The same headers again are under nothing that is still open, and a market on a block that is followed is one whose number its opener knows.
    assert!(n.refused(act(headers_under(&parent, &headers[1..3]))).contains("is no checkpoint"));
    assert!(n.refused(act(Act::Open { of: market("ETH over 2,000 dollars", &eth_rule, 2_000_000_000, n.slot() + 2) })).contains("follows already"));

    // --- Solana: the slots that the configuration names ---

    assert_eq!(n.m().chains.clone().take(&pins, &Anchor::Solana { genesis_hex: hex::encode(GENESIS), anchor_hex: hex::encode(&unnamed) }), Err(Refused::NotFinal { chain: Chain::Solana(GENESIS), named: anchor_digest(&unnamed) }));
    assert!(n.refused(act(slot_of(&unnamed))).contains("is no checkpoint"));
    assert_eq!(n.m().chains.clone().take(&pins, &Anchor::Solana { genesis_hex: hex::encode([1; 32]), anchor_hex: hex::encode(&anchors[0]) }), Err(Refused::NotFollowed(Chain::Solana([1; 32]))));
    n.act(vec![act(slot_of(&anchors[0]))]);
    // The slot after the last, and no other.
    assert!(matches!(n.m().chains.clone().take(&pins, &Anchor::Solana { genesis_hex: hex::encode(GENESIS), anchor_hex: hex::encode(&anchors[2]) }), Err(Refused::Slot(_))));
    // The first two slots do not show the word at the third, which the rule asks too: the market waits.
    n.act(vec![act(slot_of(&anchors[1])), act(show(sol, &words[0]))]);
    assert!(n.refused(act(show(sol, &words[1]))).contains("does not check"));
    n.act(anchors[2..].iter().map(|a| act(slot_of(a))).collect());
    assert_eq!(n.m().chains.solana[&GENESIS].span(), Some((SLOT, SLOT + 3)));

    // --- What is shown ---

    // A node of the storage changed, the next block's state under this block's number, another slot of the pool, and the price for the market that is on Solana.
    let Shown::Evm { feed, time, account, storage } = prices[1].clone() else { unreachable!() };
    let mut bent = storage.clone();
    *bent.last_mut().unwrap().last_mut().unwrap() ^= 1;
    let other_slot = Feed::Evm { chain: MAINNET, account: USDC_WETH, slot: [1; 32] };
    let forged = [
        Shown::Evm { feed: feed.clone(), time, account: account.clone(), storage: bent },
        Shown::Evm { feed: feed.clone(), time: time - 1, account: account.clone(), storage: storage.clone() },
        Shown::Evm { feed: other_slot, time, account, storage },
    ];
    let now = n.m().chains.clone();
    assert!(matches!(now.shows(&eth_rule, &n.member.inst, &forged[0]), Err(Refused::NotShown(_))));
    for s in &forged {
        assert!(!n.refused(act(show(eth, s))).is_empty());
    }
    assert!(!n.refused(act(show(sol, &prices[0]))).is_empty());
    // Bytes that are no evidence, and evidence for a market that is not there.
    assert!(n.refused(act(Act::Show { market: eth, shown_hex: "00".into() })).contains(&Refused::Malformed("what shows a state").to_string()));
    assert!(n.refused(act(show([9; 4], &prices[0]))).contains("no such market"));

    // One block's price is not enough for a mean of two, and nothing is taken twice.
    n.act(vec![act(show(eth, &prices[0]))]);
    n.batch(&[], vec![]);
    assert!(n.m().claims[&eth].market.state.outcome.is_none());
    assert!(n.refused(act(show(eth, &prices[0]))).contains(&Refused::NotAsked.to_string()));
    n.act(vec![act(show(eth, &prices[1])), act(show(sol, &words[1]))]);
    assert_eq!((n.m().claims[&eth].shown.len(), n.m().claims[&sol].shown.len()), (2, 2));

    // --- The ledger settles both by itself, at the numbers that the chains say ---

    while n.m().claims[&eth].market.state.outcome.is_none() || n.m().claims[&sol].market.state.outcome.is_none() {
        assert!(n.slot() < from + 20, "the markets were not settled");
        n.batch(&[], vec![]);
    }
    // What a receiver of the mainnet comes to by itself, from the same block's hash.
    let mut blocks = Blocks::default();
    blocks.follow(&head, &headers[..2]).unwrap();
    let dollars = number(&eth_rule, &prices, &n.member.inst, &Seen { evm: [(MAINNET, blocks)].into(), ..Seen::default() }).unwrap();
    assert!((1_000_000_000..10_000_000_000).contains(&dollars), "{dollars}");
    assert_eq!(n.m().claims[&eth].market.state.outcome, Some(Outcome::Valid(dollars)));
    assert_eq!(n.m().claims[&sol].market.state.outcome, Some(Outcome::Valid(130)));
    let pays = |at: &Root| n.m().claims[at].market.key.pays(&n.m().claims[at].market.state.outcome.unwrap()).unwrap();
    assert_eq!((pays(&eth), pays(&sol)), (vec![0, 1_000_000], vec![0, 1_000_000]));
    assert!(n.m().claims[&eth].shown.is_empty() && n.m().claims[&sol].shown.is_empty());
    // A market that is over asks nothing.
    assert!(n.refused(act(show(sol, &words[0]))).contains(&Refused::NotAsked.to_string()));
}
