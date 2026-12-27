// SPDX-License-Identifier: AGPL-3.0-or-later
//! The canonical markets settled by evidence: on recorded blocks of Ethereum's mainnet, and on states made up of three chains at once.

use std::path::PathBuf;

use super::fixtures::{Ethereum, Solana, Tries, followed, items, shows, text};
use super::*;
use crate::ratchet_floor::Measure;
use crate::solana_slot::account_proof::{AccountInfoProof, SilenceProof};
use crate::solana_squared::bounty::Contract;
use crate::solana_squared::fission::Pool;
use crate::solana_squared::fission_clmm::ClmmPool;
use crate::solana_squared::market_evidence::{Blocks, Seen, Settled, Shown, number, show_ledger};
use crate::solana_squared::partition_key::{Outcome, even};
use crate::solana_squared::step::{Ledger, account, short};
use crate::vk_refine::{CircuitDesc, Gate, Wire};

const INST: Root = [7; 4];
const POOL: Root = [3, 1, 4, 1];
const CONTRACT: Root = [2, 7, 1, 8];

fn times() -> Times {
    let w = |start, count| Window { start, every: 1, count };
    Times { ethereum: w(1_000, 2), solana: w(50, 4), ledger: w(10, 2), opens: 10, deadline: 100 }
}

fn own() -> OwnPool {
    OwnPool { key: POOL, way: ClmmPool::SPOT.to_vec() }
}

/// A root with 96 or 64 bits after the point, whose square is `price`.
fn root(price: f64, bits: i32) -> u128 {
    (price.sqrt() * 2f64.powi(bits)) as u128
}

fn word(x: u128) -> [u8; 32] {
    let mut w = [0; 32];
    w[16..].copy_from_slice(&x.to_be_bytes());
    w
}

// --- Ethereum's mainnet ---

fn unhex(s: &str) -> Vec<u8> {
    let s = s.trim_start_matches("0x");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// The states before and after the recorded block `n`, and what a receiver has for whom it is final.
fn recorded(n: u64) -> (Tries, Blocks) {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../../consensus/ethcap/mainnet/{n}"));
    let mut tries = Tries::default();
    ["pre.nodes", "post.nodes"].iter().for_each(|f| tries.take(&std::fs::read(dir.join(f)).unwrap()));
    let block = std::fs::read_to_string(dir.join("block.json")).unwrap();
    let after = |name: &str| &block[block.find(&format!("\"{name}\":")).unwrap()..];
    let l = after("headers");
    let mut headers: Vec<Vec<u8>> = l[..l.find(']').unwrap()].split('"').filter(|x| x.starts_with("0x")).map(unhex).collect();
    headers.reverse();
    let hash = after("hash").split('"').find(|x| x.starts_with("0x")).map(unhex).unwrap().try_into().unwrap();
    let mut blocks = Blocks::default();
    blocks.follow(&hash, &headers[..2]).unwrap();
    assert_eq!(items(&headers[0]).len(), 21);
    assert_eq!(blocks.state_root(n).unwrap(), text(items(&headers[0])[3]));
    (tries, blocks)
}

fn window(k: &MarketKey, tries: &Tries, blocks: &Blocks) -> Vec<Shown> {
    let p = k.rule.paths()[0].clone();
    p.window.times().map(|t| shows(tries, &p.feed, t, blocks.state_root(t).unwrap()).unwrap()).collect()
}

/// What an ETH was worth, by two pools of the mainnet that keep the root of its price the one way and the other, each settled by storage proofs under headers.
#[test]
fn an_eth_of_the_mainnet_settles_its_markets() {
    let at = |n: u64| {
        let (tries, blocks) = recorded(n);
        let t = Times { ethereum: Window { start: n - 1, every: 1, count: 2 }, ..times() };
        let seen = Seen { evm: [(ETHEREUM, blocks.clone())].into(), ..Seen::default() };
        (tries, blocks, t, seen)
    };
    // The pool of WETH and USDT, whose mean of two blocks the curve is on.
    let (tries, blocks, t, seen) = at(26_652_316);
    let curve = eth_density(1_600 * DOLLAR, &t).unwrap();
    let first = window(&curve.key, &tries, &blocks);
    let price = number(&curve.key.rule, &first, &INST, &seen).unwrap();
    let pays = curve.key.pays(&Outcome::Valid(price)).unwrap();
    println!("an ETH was {}, and the curve pays {:?}", dollars(price), curve.legs.iter().zip(&pays).filter(|(_, n)| **n != 0).collect::<Vec<_>>());
    assert!((500 * DOLLAR..5_000 * DOLLAR).contains(&price));
    assert_eq!(pays.iter().sum::<u64>(), SET);
    assert_eq!(number(&curve.key.rule, &first[1..], &INST, &seen).unwrap_err(), "not enough to say the market's number");

    // The pool of USDC and WETH some hours before says nearly the same: one block that is under a level settles whether it ever was.
    let (tries, blocks, t, seen) = at(26_651_203);
    let level = price + price / 20;
    let under = eth_touches(false, level, &t).unwrap();
    let l = window(&under.key, &tries, &blocks);
    assert_eq!(number(&under.key.rule, &l[..1], &INST, &seen), Ok(1));
    assert_eq!(number(&eth_touches(false, price - price / 20, &t).unwrap().key.rule, &l, &INST, &seen), Ok(0));
    // That it was never over takes all of them, and one pool's proof is nothing of the other's.
    let over = eth_touches(true, level, &t).unwrap();
    assert_eq!(number(&over.key.rule, &l, &INST, &seen), Ok(0));
    assert_eq!(number(&over.key.rule, &l[1..], &INST, &seen).unwrap_err(), "not enough to say the market's number");
    assert_eq!(number(&over.key.rule, &first, &INST, &seen).unwrap_err(), "evidence that the rule does not ask");
}

/// What lending ETH paid is where Aave has it.
#[test]
fn a_rate_of_the_mainnet_is_a_condition() {
    const AT: u64 = 26_652_316;
    let (tries, blocks) = recorded(AT);
    let t = Times { ethereum: Window::at(AT), ..times() };
    let given = |from, to| stake_given_lending(from, to, [1_318_000_000, 1_319_000_000], &t).unwrap();
    let seen = Seen { evm: [(ETHEREUM, blocks.clone())].into(), ..Seen::default() };
    let Rule::Given { a, .. } = given(1, 2).key.rule else { unreachable!() };
    let l = window(&given(1, 2).key, &tries, &blocks);
    let was = number(&a, &l, &INST, &seen).unwrap();
    let bp = (0..100_000).take_while(|n| rate(*n) <= was).count() as u64 - 1;
    println!("lending ETH paid {bp} hundredths of a percent a year");
    assert!((1..2_000).contains(&bp));
    // Outside the condition the last leg has all, and Solana is not asked. Inside, it is.
    let off = given(bp + 1, bp + 2);
    let row = number(&off.key.rule, &l, &INST, &seen).unwrap();
    assert_eq!((row, off.key.pays(&Outcome::Valid(row)).unwrap()), (3, vec![0, 0, 0, SET]));
    assert_eq!(number(&given(bp, bp + 1).key.rule, &l, &INST, &seen).unwrap_err(), "not enough to say the market's number");
}

// --- Three chains made up ---

/// The dollars for a SOL that each of the five pools has, the ledger's last.
struct Prices {
    ethereum: f64,
    solana: [f64; 3],
    ledger: f64,
}

struct World {
    seen: Seen,
    ethereum: Ethereum,
    solana: Solana,
    ledgers: Vec<(Ledger, ClmmPool)>,
    contract: Contract,
}

fn circuit(rows: u64) -> CircuitDesc {
    CircuitDesc { rows, gates: vec![Gate::Mul(Wire::Lit(1), Wire::Lit(1), Wire::Lit(1))] }
}

impl World {
    fn new(p: &Prices, lending: u64, share: [u64; 2]) -> Self {
        let mut ethereum = Ethereum::default();
        for n in 1_000..1_002 {
            // The index of the reserve is the lower half of the word.
            let rate = (u128::from(lending) * 100_000_000_000_000_000_000_000).to_be_bytes();
            let reserve: [u8; 32] = [rate, 1_070_000_000_000_000_000_000_000_000u128.to_be_bytes()].concat().try_into().unwrap();
            let words = [(SOL_USDT, [0; 32], word(root(p.ethereum / 1e3, 96))), (WETH_USDT, [0; 32], word(root(1_612.5 / 1e12, 96))), (AAVE, WETH_SUPPLY_RATE, reserve)];
            ethereum.block(n, &words);
        }
        // Each pool is written in the first slot, and the first of them once more: the others are silent after.
        let pool = |i: usize, price: f64| {
            let (address, at) = SOL_USDC[i];
            let mut data = vec![9; 700];
            data[at as usize..][..32].copy_from_slice(&[root(price / 1e3, 64).to_le_bytes(), [0; 16]].concat());
            (address, data)
        };
        let mut stake = vec![1; 611];
        stake[258..274].copy_from_slice(&share.map(u64::to_le_bytes).concat());
        let mut solana = Solana::new(1);
        solana.slot(50, &[pool(0, p.solana[0]), pool(1, p.solana[1]), pool(2, p.solana[2]), (JITO_SOL.0, stake)]);
        solana.slot(51, &[]);
        solana.slot(52, &[pool(0, p.solana[0])]);
        solana.slot(53, &[]);

        let contract = Contract::new(circuit(800));
        let (mut settled, mut ledgers) = (Settled::default(), vec![]);
        for slot in 10..13 {
            // Lamports for a unit of the token.
            let reserves = Pool { lamports: 1, tokens: 1, fees: 0, withheld: 0 };
            let own = ClmmPool { reserves, sqrt_price: root(1e3 / p.ledger, 64), liquidity: 1, tick: 0, ticks: vec![] };
            let mut l = Ledger::genesis(vec![(POOL, account(&[8; 4], &own.commitment())), (CONTRACT, account(&[9; 4], &short(&contract.commitment())))], &[]).unwrap();
            l.slot = slot;
            settled.push(slot, l.root()).unwrap();
            ledgers.push((l, own));
        }
        let seen = Seen { ledgers: [(INST, settled)].into(), solana: [(SOLANA, solana.followed())].into(), evm: [(ETHEREUM, followed(&ethereum))].into() };
        World { seen, ethereum, solana, ledgers, contract }
    }

    /// All that a rule asks, of all three chains.
    fn shows(&mut self, rule: &Rule) -> Vec<Shown> {
        let mut all = vec![];
        for p in rule.paths() {
            match &p.feed {
                Feed::Evm { .. } => all.extend(p.window.times().map(|t| shows(&self.ethereum.tries, &p.feed, t, &self.ethereum.states[&t]).unwrap())),
                Feed::Solana { address, .. } if *address == SOL_USDC[0].0 => {
                    all.extend([(50, 51), (52, 53)].map(|(wrote, to)| self.solana.shows(&p.feed, wrote, to).unwrap()));
                }
                Feed::Solana { .. } => all.push(self.solana.shows(&p.feed, 50, 53).unwrap()),
                Feed::Ledger { key, .. } => all.extend(self.ledgers.iter().filter(|(l, _)| rule.asks(&p.feed, l.slot)).map(|(l, own)| {
                    let sides = |x: &Root| if *key == CONTRACT { self.contract.sides(x) } else { own.sides(x) };
                    show_ledger(&p.feed, l.slot, l, &sides).unwrap()
                })),
            }
        }
        all
    }
}

fn near(x: u64, dollars: f64) -> bool {
    (x as f64 / 1e6 / dollars - 1.0).abs() < 1e-4
}

/// The market's number is the middle of what five pools on three chains say, by proofs of each. The two shallow ones at any price do not move it out of what the three deep ones say.
#[test]
fn five_pools_of_three_chains_settle_a_loan() {
    let t = times();
    let l = loan(45 * DOLLAR, &own(), &t).unwrap();
    for (ethereum, ledger, says) in [(95.76, 61.2, 61.33), (1.0, 1.0, 61.32), (4_000.0, 4_000.0, 61.35), (0.5, 900.0, 61.33)] {
        let mut w = World::new(&Prices { ethereum, solana: [61.35, 61.32, 61.33], ledger }, 200, [4, 3]);
        let shown = w.shows(&l.key.rule);
        let x = number(&l.key.rule, &shown, &INST, &w.seen).unwrap();
        assert!(near(x, says), "{x} where {ethereum} and {ledger} are said beside the three");
        // What 45 dollars of a SOL come to of the lamports of a set, rounded up for the lender.
        let owed = (45_000_000u128 * u128::from(SOL)).div_ceil(x.into()) as u64;
        assert_eq!(l.key.pays(&Outcome::Valid(x)).unwrap(), [SET.min(owed), SET - SET.min(owed)]);
        // One pool's proof fewer, and there is no number.
        for i in 0..shown.len() {
            let mut some = shown.clone();
            some.remove(i);
            assert_eq!(number(&l.key.rule, &some, &INST, &w.seen).unwrap_err(), "not enough to say the market's number", "without piece {i}");
        }
        // Nor for a receiver that does not follow one of the chains.
        for (seen, why) in [
            (Seen { solana: Default::default(), ..w.seen.clone() }, "a chain that this receiver does not follow"),
            (Seen { evm: Default::default(), ..w.seen.clone() }, "a block that this receiver does not have"),
            (Seen { ledgers: Default::default(), ..w.seen.clone() }, "a slot of a ledger that this receiver has not seen settled"),
        ] {
            assert_eq!(number(&l.key.rule, &shown, &INST, &seen).unwrap_err(), why);
        }
    }
}

/// Lean `off_condition_ignores`: outside the condition Ethereum alone settles it, and inside it is what the stake pool is worth.
#[test]
fn a_condition_that_fails_is_settled_without_the_other_chain() {
    let given = stake_given_lending(150, 250, [1_318_000_000, 1_319_000_000], &times()).unwrap();
    let p = Prices { ethereum: 60.0, solana: [60.0; 3], ledger: 60.0 };
    for (lending, says) in [(149, 3), (150, 1), (249, 1), (250, 3)] {
        let mut w = World::new(&p, lending, [13_186, 10_000]);
        let all = w.shows(&given.key.rule);
        assert_eq!(number(&given.key.rule, &all, &INST, &w.seen), Ok(says), "{lending}");
        let ethereum: Vec<Shown> = all.into_iter().filter(|s| matches!(s, Shown::Evm { .. })).collect();
        let alone = number(&given.key.rule, &ethereum, &INST, &w.seen);
        assert_eq!(alone, if says == 3 { Ok(3) } else { Err("not enough to say the market's number".into()) }, "{lending}");
    }
}

/// Evidence of Solana that is changed anywhere, a byte of the account, its lamports, a slot or who was silent, is refused for what it is, and a part of it reads as nothing.
#[test]
fn evidence_of_solana_that_was_changed_is_refused() {
    let given = stake_given_lending(150, 250, [1_318_000_000, 1_319_000_000], &times()).unwrap();
    let Rule::Given { b, .. } = &given.key.rule else { unreachable!() };
    let mut w = World::new(&Prices { ethereum: 60.0, solana: [60.0; 3], ledger: 60.0 }, 200, [13_186, 10_000]);
    let shown = w.shows(b).remove(0);
    let reads = |s: &Shown| number(b, std::slice::from_ref(s), &INST, &w.seen);
    assert_eq!(reads(&shown), Ok(1_318_600_000));
    let with = |f: &dyn Fn(&mut AccountInfoProof, &mut Vec<SilenceProof>)| {
        let mut s = shown.clone();
        let Shown::Solana { wrote, silent, .. } = &mut s else { unreachable!() };
        f(wrote, silent);
        reads(&s).unwrap_err()
    };
    // What the slot's own words do not say: any byte of the image that BLAKE3 hashes, and an address that is not there.
    let changes: [&dyn Fn(&mut AccountInfoProof, &mut Vec<SilenceProof>); 6] = [
        &|a, _| a.account.data[258] ^= 1,
        &|a, _| a.account.data[0] ^= 1,
        &|a, _| a.account.data.truncate(600),
        &|a, _| a.account.lamports += 1,
        &|a, _| a.account.owner[0] ^= 1,
        &|_, s| s[0].changed[0] = [0x5a; 32],
    ];
    for (i, f) in changes.iter().enumerate() {
        let e = with(f);
        assert!(e.contains("wiring verify"), "change {i}: {e}");
    }
    assert!(with(&|a, _| a.account.pubkey = [1; 32]).contains("wiring verify"));
    assert_eq!(with(&|_, s| s[0].address = [1; 32]), "another account");
    assert_eq!(with(&|a, _| a.slot = 9), "a slot that this receiver has not received");
    assert_eq!(with(&|_, s| s[0].changed.truncate(7)), "silence of another slot, or of a part of its records");
    assert_eq!(with(&|_, s| s.swap(0, 1)), "silence of another slot, or of a part of its records");
    // Who leaves a silence out has not said what the account was at the end of the window.
    assert_eq!(with(&|_, s| drop(s.pop())), "not enough to say the market's number");
    let mut bytes = vec![];
    shown.write(&mut bytes);
    assert_eq!(Shown::read(&mut &bytes[..]).as_ref(), Some(&shown));
    (0..bytes.len()).step_by(bytes.len() / 40).for_each(|n| assert_eq!(Shown::read(&mut &bytes[..n]), None, "{n} bytes of {}", bytes.len()));
}

/// The rows of a contract's circuit are read under the ledger's root, and an improvement moves the market.
#[test]
fn what_a_circuit_costs_is_read_in_the_ledger() {
    let m = circuit_cost(CONTRACT, 1_000, &times()).unwrap();
    assert_eq!(m.legs, ["Under 500 rows", "500 to 749", "750 to 899", "900 to 999", "Still 1000 or more"]);
    let mut w = World::new(&Prices { ethereum: 60.0, solana: [60.0; 3], ledger: 60.0 }, 200, [4, 3]);
    let shown = w.shows(&m.key.rule);
    let x = number(&m.key.rule, &shown, &INST, &w.seen).unwrap();
    assert_eq!(u128::from(x), Measure::of(&circuit(800)).cost);
    assert_eq!(m.key.pays(&Outcome::Valid(x)).unwrap(), [0, 0, SET, 0, 0]);
    // Another number of rows in the same opening is under no root.
    let mut other = shown.clone();
    let Shown::Ledger { way, .. } = &mut other[0] else { unreachable!() };
    way[1][1][0] = 1;
    assert_eq!(number(&m.key.rule, &other, &INST, &w.seen).unwrap_err(), "not the feed's place in the record");
}

/// Every market of the cohort: its key goes through bytes, no path of it is a signer's, its legs come to a set at every number and when nobody could say, and a dealer in it founds itself.
#[test]
fn the_cohort_is_markets() {
    let t = times();
    let mut all = vec![
        eth_density(1_589 * DOLLAR, &t).unwrap(),
        eth_touches(false, 1_430 * DOLLAR, &t).unwrap(),
        stake_given_lending(100, 200, [1, 2], &t).unwrap(),
        collar(55 * DOLLAR, 67 * DOLLAR, &own(), &t).unwrap(),
        circuit_cost(CONTRACT, 7, &t).unwrap(),
    ];
    let loans = rolling_loan(45 * DOLLAR, DOLLAR / 2, 3, &own(), &t).unwrap();
    // Each term begins where the one before is over, on every chain.
    for (a, b) in loans.iter().zip(&loans[1..]) {
        assert_eq!(a.key.deadline, b.key.opens);
        assert!(a.key.rule.paths().iter().zip(b.key.rule.paths()).all(|(p, q)| p.window.end() < q.window.start && p.feed == q.feed));
    }
    all.extend(loans);
    for m in &all {
        let b = m.key.to_bytes();
        assert_eq!(MarketKey::read(&mut &b[..]).as_ref(), Some(&m.key), "{}", m.name);
        assert!(m.name.len() <= 48 && m.legs.iter().all(|l| l.len() <= 48), "{m:?}");
        for x in [0, 1, 2, 3, 40 * DOLLAR, 61 * DOLLAR, 1_589 * DOLLAR, u64::MAX] {
            assert_eq!(m.key.pays(&Outcome::Valid(x)).unwrap().iter().sum::<u64>(), SET, "{} at {x}", m.name);
        }
        assert_eq!(m.key.pays(&Outcome::Failure).unwrap(), even(m.legs.len(), SET));
        let Some(l) = states(&m.key) else {
            assert!(matches!(m.key.basis, Basis::Waterfall { .. }));
            continue;
        };
        assert!(l.iter().all(|s| s.iter().sum::<u64>() == 1 << Q62_BITS));
        let d = dealer(&m.key, 1 << 20, 12, 18).unwrap();
        println!("{}: {} outcomes, a dealer of 2^20 sets is founded with {}", m.name, l.len(), d.cash);
    }
    // The curve has a corner at 1,600: that leg has all of a set there.
    let k = &all[0].key;
    let at = |x: u64| k.pays(&Outcome::Valid(x * DOLLAR)).unwrap();
    assert!(at(1_600).contains(&SET) && !at(1_575).contains(&SET));
    // A number is taken for the one under it that is told apart, and those past the ends for the ends.
    assert_eq!((at(1_624), at(5), at(90_000)), (at(1_600), at(800), at(2_400)));
}

#[test]
fn what_no_market_is() {
    let t = times();
    let knots = |knots: &[u64], degree, step| Basis::Knots { degree, knots: knots.to_vec(), step };
    let fine = knots(&[0, 0, 0, 10, 10, 20, 20, 20], 2, 5);
    assert!(fine.sound(SET));
    for (why, b) in [
        ("a knot that is no number told apart", knots(&[0, 0, 0, 10, 10, 20, 20, 20], 2, 3)),
        ("no step", knots(&[0, 0, 0, 10, 10, 20, 20, 20], 2, 0)),
        ("a leg that is never paid", knots(&[0, 0, 5, 5, 5, 10, 10], 1, 5)),
        ("knots that fall", knots(&[0, 0, 10, 5, 20, 20], 1, 5)),
        ("degree 4", knots(&[0, 0, 0, 0, 0, 5, 5, 5, 5, 5], 4, 5)),
        ("too many numbers", knots(&[0, 0, 1_000, 1_000], 1, 1)),
        ("a point", knots(&[5, 5, 5, 5], 1, 1)),
        ("numbers past 2^63", knots(&[0, 0, u64::MAX, u64::MAX], 1, u64::MAX)),
    ] {
        assert!(!b.sound(SET) && b.pays(SET, 5).is_none() && b.outcomes(SET).is_none(), "{why}");
    }
    assert_eq!(eth_density(u64::MAX, &t), None);
    assert_eq!(eth_density(100, &t), None);
    assert_eq!(collar(67 * DOLLAR, 55 * DOLLAR, &own(), &t), None);
    assert_eq!(loan(45 * DOLLAR, &own(), &Times { deadline: t.opens, ..t }), None);
}

#[test]
fn base_and_robinhood_markets_settle_by_l2_storage_proofs() {
    use std::collections::HashMap;
    use super::super::l2_rollup_finality::{Anchor, BASE as BASE_ROLLUP, OpStackAnchorProof};

    // Real recorded Ethereum block 26,711,054 -> Base block 73,104,360 WETH/USDC Uniswap v3 slot0.
    let bytes = |s: &str| (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<u8>>();
    let recorded: HashMap<&str, Vec<Vec<u8>>> = include_str!("../../../panzk-zkvm/tests/data/rollup_anchors.txt")
        .lines()
        .map(|l| {
            let mut parts = l.split(' ');
            (parts.next().unwrap(), parts.map(bytes).collect())
        })
        .collect();
    let l1_hash: [u8; 32] = recorded["l1_hash"][0].clone().try_into().unwrap();
    let mut l1_blocks = Blocks::default();
    let l1_num = l1_blocks.follow_to(&l1_hash, &[recorded["l1_header"][0].clone()]).unwrap().unwrap().number;
    let mut seen = Seen { evm: [(ETHEREUM, l1_blocks)].into(), ..Seen::default() };

    let base_raw = recorded["base_header"][0].clone();
    let base_hash = super::fixtures::keccak(&base_raw);
    let base_proof = OpStackAnchorProof {
        account: recorded["registry"].clone(),
        logic: vec![recorded["registry_logic"].clone()],
        anchor: recorded["registry_anchor"].clone(),
        validity: std::array::from_fn(|i| recorded[format!("validity{i}").as_str()].clone()),
        parent_header: recorded["l1_header"][0].clone(),
        game: recorded["game"].clone(),
        code: recorded["game_code"][0].clone(),
        state_root: dreggference_wire::solana_fill::evidence::state::header(&base_raw, &base_hash).unwrap().state,
        message_passer_root: recorded["base_passer"][0].clone().try_into().unwrap(),
        block_hash: base_hash,
        header: base_raw,
    };
    let (_, base_hdr) = seen.follow_rollup(&BASE_ROLLUP, l1_num, &Anchor::OpStack(base_proof), &[]).unwrap();

    let base_mkt = base_weth_usdc(1_600 * DOLLAR, Window::at(base_hdr.number), 10, 100).unwrap();
    assert!(base_mkt.name.len() <= 48 && base_mkt.legs.iter().all(|l| l.len() <= 48));
    let shown = Shown::Evm {
        feed: Feed::Evm { chain: BASE, account: BASE_WETH_USDC, slot: [0; 32] },
        time: base_hdr.number,
        account: recorded["pool"].clone(),
        storage: recorded["pool_slot0"].clone(),
    };
    let base_price = number(&base_mkt.key.rule, &[shown], &INST, &seen).unwrap();
    assert!((1_500 * DOLLAR..1_600 * DOLLAR).contains(&base_price), "Base WETH/USDC price {base_price}");
    assert_eq!(base_mkt.key.pays(&Outcome::Valid(base_price)).unwrap().iter().sum::<u64>(), SET);
    assert!(dealer(&base_mkt.key, 1 << 20, 12, 18).is_ok());

    // Synthetic contract and nonzero price slot in the test trie.
    let oracle = [0xa5; 20];
    let slot = [0x37; 32];
    let hood_mkt = robinhood_equity("HOOD", oracle, slot, 48 * DOLLAR, Window::at(100), 10, 100).unwrap();
    assert!(hood_mkt.name.len() <= 48 && hood_mkt.legs.iter().all(|l| l.len() <= 48));
    let mut price_word = [0u8; 32];
    price_word[24..].copy_from_slice(&(50 * DOLLAR).to_be_bytes());
    let mut eth_chain = Ethereum::default();
    eth_chain.block(100, &[(oracle, slot, price_word)]);
    let hood_blocks = followed(&eth_chain);
    let hood_seen = Seen { evm: [(ROBINHOOD, hood_blocks)].into(), ..Seen::default() };
    let hood_feed = Feed::Evm { chain: ROBINHOOD, account: oracle, slot };
    let hood_shown = shows(&eth_chain.tries, &hood_feed, 100, &eth_chain.states[&100]).unwrap();
    assert_eq!(number(&hood_mkt.key.rule, &[hood_shown], &INST, &hood_seen).unwrap(), 50 * DOLLAR);
    assert_eq!(hood_mkt.key.pays(&Outcome::Valid(50 * DOLLAR)).unwrap().iter().sum::<u64>(), SET);
    assert!(dealer(&hood_mkt.key, 1 << 20, 12, 18).is_ok());
}
