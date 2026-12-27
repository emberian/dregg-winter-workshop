// SPDX-License-Identifier: AGPL-3.0-or-later
//! Markets on what chains say of themselves: the price of ETH and of SOL in the pools of Ethereum and Solana, what lending on Ethereum pays, what a stake pool of Solana is worth, and what a
//! circuit of this ledger costs.
//!
//! Each is a [`MarketKey`] and nothing else, so whoever has the key has the whole market: which bits of which chain it reads, when, and what each leg is paid at every number and when nobody could
//! say ([`Outcome::Failure`](super::partition_key::Outcome): an even part). No key signs anything in one, and there is no rule by which one could ([`super::market_rule`]).
//!
//! **What is read.** The places were compared with the chains on 2026-12-25 (the tests read recorded blocks of the mainnet):
//!
//! | what | where | the number |
//! |---|---|---|
//! | [`WETH_USDT`], [`USDC_WETH`] | word 0 of a pool of Uniswap v3: `sqrtPriceX96` in its lowest 160 bits | dollars for an ETH, six places |
//! | [`WETH_SUPPLY_RATE`] | Aave v3, the reserve of WETH: what its lenders are paid, in the higher half of its second word | parts of 2^40 of a ray ([`rate`]) |
//! | [`SOL_USDC`] | the root of the price in a pool of Orca (byte 65) or Raydium (byte 253) | dollars for a SOL, six places |
//! | [`JITO_SOL`] | the stake pool: its lamports, and the shares they are for (byte 258) | lamports for a share, nine places |
//!
//! **The base fee of Ethereum is not among them.** It is in a block's header and in no contract's storage, which is what a [`Feed::Evm`] reads. What lending pays is, and it rises with how much of
//! the pool is lent.
//!
//! **A median is as hard to move as its cheapest majority.** Of the five pools of [`sol_in_dollars`] three are deep and two are not: the pool on Ethereum held some 1,700 dollars when it was looked at
//! and was half as high again as the others, and the ledger's own is as deep as whoever began the ledger made it. Whoever has both has not the median, which stays among the three (Lean
//! `odd_quorum_ensemble_between`). With three shallow pools of five it would be theirs.
//!
//! A set costs [`SET`] lamports, a power of two: so what a leg is paid is a whole number of parts of 2^62 of a set, and a dealer's payoffs are the market's own to the last atom ([`states`]).

use panzk_unimodular_clearing::scoring_dealer::{Q62_BITS, ScoringDealerError, ScoringDealerState, subsidy_of};

use super::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
use super::partition_key::{Basis, HallTerms, MarketKey};
use super::step::Root;

/// Lamports of a set.
pub const SET: u64 = 1 << 27;
/// A dollar, and a SOL.
const DOLLAR: u64 = 1_000_000;
const SOL: u64 = 1_000_000_000;

// --- Places ---

pub const ETHEREUM: u64 = 1;
/// Base (OP Stack rollup settling to Ethereum mainnet).
pub const BASE: u64 = 8_453;
/// Robinhood Chain (Arbitrum Orbit BoLD rollup settling to Ethereum mainnet).
pub const ROBINHOOD: u64 = 4_663;
/// The genesis hash of Solana's mainnet.
pub const SOLANA: [u8; 32] = hex("45296998a6f8e2a784db5d9f95e18fc23f70441a1039446801089879b08c7ef0");
/// Pools of Uniswap v3 whose first token is WETH, and whose first is USDC.
pub const WETH_USDT: [u8; 20] = hex("11b815efb8f581194ae79006d24e0d814b7697f6");
pub const USDC_WETH: [u8; 20] = hex("88e6a0c2ddd26feeb64f039a2c41296fcb3f5640");
/// Uniswap v3 WETH/USDC pool on Base (`token0 = WETH`, `token1 = USDC`, `slot0` holds `sqrtPriceX96`).
pub const BASE_WETH_USDC: [u8; 20] = hex("d0b53d9277642d899df5c87a3966a349a798f224");
/// The one on Ethereum whose first token is SOL (Wormhole's), against USDT.
pub const SOL_USDT: [u8; 20] = hex("3735fab379c75db7a423178182b60bf6ae451850");
/// Aave's pool, and the second word of its reserve of WETH: `keccak(WETH . 52) + 1`.
pub const AAVE: [u8; 20] = hex("87870bca3f3fd6335c3f4ce8392d69350b4fa4e2");
pub const WETH_SUPPLY_RATE: [u8; 32] = hex("f81d8d79f42adb4c73cc3aa0c78e25d3343882d0313c0b80ece3d3a103ef1ec0");
/// Pools of SOL and USDC, and where in them the root of the price is: Orca's, and two of Raydium's.
pub const SOL_USDC: [([u8; 32], u32); 3] = [
    (hex("b23690d7d0758d1d5d8b8950cec7a9b4d7c79ae8ffb5c6ba0dbd62a19837935b"), 65),
    (hex("2b319360bfa2cecb92c4b0a460409a0f0428033f601300b8b3fcf99cf3602e87"), 253),
    (hex("74e7009c131f856a3062da1cb25eec1bb51891735fdf4756dbfd7c27f5662f80"), 253),
];
pub const JITO_SOL: ([u8; 32], u32) = (hex("048a3e08c3b495be17f45427d89bec5b80c7e2695c1864d76743db39bed346d6"), 258);

const fn hex<const N: usize>(s: &str) -> [u8; N] {
    const fn digit(c: u8) -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            _ => panic!("a digit"),
        }
    }
    let (s, mut out, mut i) = (s.as_bytes(), [0; N], 0);
    assert!(s.len() == 2 * N);
    while i < N {
        out[i] = digit(s[2 * i]) << 4 | digit(s[2 * i + 1]);
        i += 1;
    }
    out
}

// --- Reads ---

/// The root of a price, 96 bits after the point.
const ROOT_X96: Bits = Bits { lo: 0, n: 160 };
/// 64 bits after the point.
const ROOT_X64: Bits = Bits { lo: 0, n: 128 };

/// Dollars for an ETH where the pool has units of USDT for a wei: to a part in 80,000, for the price is of the root's highest 17 bits or so.
const ETH_FIRST: Read = Read::Square { a: ROOT_X96, cut: 64, shift: 64, unit: SOL * SOL };
/// Where it has wei for a unit of USDC.
const ETH_SECOND: Read = Read::Inverse { a: ROOT_X96, cut: 80, shift: 32, unit: SOL * SOL };
/// Dollars for a SOL where the pool has units of a dollar for a lamport, on Ethereum and on Solana.
const SOL_FIRST: Read = Read::Square { a: ROOT_X96, cut: 64, shift: 64, unit: SOL };
const SOL_FIRST_HERE: Read = Read::Square { a: ROOT_X64, cut: 32, shift: 64, unit: SOL };
/// Where it has lamports for a unit of the token, as the ledger's own pool has.
const SOL_SECOND_HERE: Read = Read::Inverse { a: ROOT_X64, cut: 32, shift: 64, unit: SOL };

/// The number of [`WETH_SUPPLY_RATE`] at a rate of `bp` hundredths of a percent a year: a ray is 10^27, and the lowest 40 bits are left out.
pub const fn rate(bp: u64) -> u64 {
    ((bp as u128 * 100_000_000_000_000_000_000_000) >> 40) as u64
}

fn evm(account: [u8; 20], slot: [u8; 32]) -> Feed {
    Feed::Evm { chain: ETHEREUM, account, slot }
}

fn solana((address, offset): ([u8; 32], u32)) -> Feed {
    Feed::Solana { chain: SOLANA, address, offset }
}

fn path(feed: Feed, read: Read, window: Window, stat: Stat) -> Path {
    Path { feed, read, window, stat }
}

// --- Markets ---

/// When a market looks at each chain, in that chain's own time, and when it is over in the ledger's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Times {
    /// Blocks of Ethereum.
    pub ethereum: Window,
    /// Slots of Solana.
    pub solana: Window,
    /// Slots of the ledger.
    pub ledger: Window,
    /// From `opens` on, before `deadline`: what a chain said has to be final and shown by then, or each leg is paid an even part.
    pub opens: u64,
    pub deadline: u64,
}

impl Times {
    /// The same after one term more, each chain's by its own length of one.
    fn after(&self, terms: u64) -> Option<Self> {
        let later = |w: Window| {
            let long = w.every.checked_mul(w.count.into())?;
            Some(Window { start: w.start.checked_add(long.checked_mul(terms)?)?, ..w })
        };
        let long = self.deadline.checked_sub(self.opens)?.checked_mul(terms)?;
        Some(Times { ethereum: later(self.ethereum)?, solana: later(self.solana)?, ledger: later(self.ledger)?, opens: self.opens.checked_add(long)?, deadline: self.deadline.checked_add(long)? })
    }
}

/// A market and what its legs are called.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Canonical {
    pub name: String,
    pub legs: Vec<String>,
    pub key: MarketKey,
}

impl Canonical {
    fn new(name: &str, legs: Vec<String>, basis: Basis, rule: Rule, t: &Times) -> Option<Self> {
        // A leg's price is so many hundredths of a set, and never over a hundred: whoever goes to one more has it at any price.
        let hall = HallTerms { lot: 1, level: SET / 100, levels: 102, start: 0, open: 3, clear: 10 };
        let key = MarketKey { basis, q: SET, rule, opens: t.opens, deadline: t.deadline, epoch_slots: 1_000, hall: Some(hall) };
        (key.sound() && key.opens < key.deadline && legs.len() == key.basis.legs()).then(|| Canonical { name: name.into(), legs, key })
    }
}

fn dollars(n: u64) -> String {
    let n = n / (DOLLAR / 100);
    if n.is_multiple_of(100) { format!("${}", n / 100) } else { format!("${}.{:02}", n / 100, n % 100) }
}

/// Where a leg of bumps over `knots` weighs most: the mean of its inner knots (Greville's).
fn centres(degree: u32, knots: &[u64]) -> Vec<u64> {
    let d = degree.max(1) as usize;
    knots.windows(d + 2).map(|w| (w[1..=d].iter().map(|k| u128::from(*k)).sum::<u128>() / d as u128) as u64).collect()
}

/// Bumps of degree 3 from `lo` to `hi`, which bend at each of `levels` and have a corner at `corner`: there one leg has all.
fn density(lo: u64, hi: u64, levels: &[u64], corner: u64, step: u64) -> Basis {
    let mut inner: Vec<u64> = levels.iter().copied().chain([corner; 3]).collect();
    inner.sort_unstable();
    Basis::Knots { degree: 3, knots: [&[lo; 4][..], &inner, &[hi; 4]].concat(), step }
}

/// A price about `now`, as a curve from half of it to half as much again, in fortieths of it: narrow legs about where it is, with a corner there, and wide ones further off. The basis, and the number
/// that each leg is about.
pub fn curve_about(now: u64) -> Option<(Basis, Vec<u64>)> {
    let step = (now / 40).max(1);
    let at = |n: u64| n.checked_mul(step);
    let basis = density(at(20)?, at(60)?, &[at(32)?, at(38)?, at(42)?, at(48)?], at(40)?, step);
    let Basis::Knots { degree, knots, .. } = &basis else { return None };
    let about = centres(*degree, knots);
    basis.sound(SET).then_some((basis, about))
}

/// What an ETH is worth over a window of Ethereum's blocks, as a curve: about the round hundred nearest to `now` the legs are narrow, with a corner at it, and further off they are wide.
pub fn eth_density(now: u64, t: &Times) -> Option<Canonical> {
    let hundred = 100 * DOLLAR;
    let corner = now.checked_add(hundred / 2)? / hundred * hundred;
    let at = |away: i64| corner.checked_add_signed(away * hundred as i64);
    let basis = density(at(-8)?, at(8)?, &[at(-3)?, at(-1)?, at(1)?, at(3)?], corner, hundred / 4);
    let Basis::Knots { degree, knots, .. } = &basis else { return None };
    let legs = centres(*degree, knots).into_iter().map(|c| format!("Around {}", dollars(c))).collect();
    Canonical::new("What an ETH is worth", legs, basis, Rule::Path(path(evm(WETH_USDT, [0; 32]), ETH_FIRST, t.ethereum, Stat::Mean)), t)
}

/// Whether an ETH is ever worth `level` or less (`up`: or more) in the window. One block that touches it is enough, and the market is over then.
pub fn eth_touches(up: bool, level: u64, t: &Times) -> Option<Canonical> {
    let name = format!("Whether an ETH is ever {} or {}", dollars(level), if up { "more" } else { "less" });
    let rule = Rule::Path(path(evm(USDC_WETH, [0; 32]), ETH_SECOND, t.ethereum, Stat::Touches { up, level }));
    Canonical::new(&name, vec!["It is not".into(), "It is".into()], Basis::Ranges { cuts: vec![1] }, rule, t)
}

/// What a share of the stake pool comes to, on condition that lending ETH on Ethereum pays from `from` to `to` hundredths of a percent a year. Where it pays anything else the last leg has all, and
/// that is known from Ethereum alone, before Solana has got so far (Lean `off_condition_ignores`).
pub fn stake_given_lending(from: u64, to: u64, cuts: [u64; 2], t: &Times) -> Option<Canonical> {
    // The rate is the higher half of the word.
    let lending = path(evm(AAVE, WETH_SUPPLY_RATE), Read::Whole(Bits { lo: 168, n: 64 }), t.ethereum, Stat::Mean);
    let share = path(solana(JITO_SOL), Read::Ratio { a: Bits::word(0), b: Bits::word(1), unit: SOL }, t.solana, Stat::Last);
    let rule = Rule::Given { a: Box::new(Rule::Path(lending)), cuts: vec![rate(from), rate(to)], row: 1, b: Box::new(Rule::Path(share)), then: cuts.to_vec() };
    let sol = |n: u64| format!("{}.{:05}", n / SOL, n % SOL / 10_000);
    let legs = vec![format!("Under {} SOL", sol(cuts[0])), format!("{} to {}", sol(cuts[0]), sol(cuts[1])), format!("{} and over", sol(cuts[1])), "Lending paid something else".into()];
    let percent = |bp: u64| format!("{}.{:02}%", bp / 100, bp % 100);
    let name = format!("A JitoSOL, if lending ETH pays {} to {}", percent(from), percent(to));
    Canonical::new(&name, legs, Basis::Ranges { cuts: vec![1, 2, 3] }, rule, t)
}

/// A pool of this ledger and the way from its commitment to its price ([`super::fission_clmm::ranges::Ranged::SPOT`]). Its token is dollars of six places.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnPool {
    pub key: Root,
    pub way: Vec<bool>,
}

/// Dollars for a SOL: the median of five pools' means, one on Ethereum, three on Solana and the ledger's own.
pub fn sol_in_dollars(own: &OwnPool, t: &Times) -> Rule {
    let mut l = vec![path(evm(SOL_USDT, [0; 32]), SOL_FIRST, t.ethereum, Stat::Mean)];
    l.extend(SOL_USDC.map(|p| path(solana(p), SOL_FIRST_HERE, t.solana, Stat::Mean)));
    l.push(path(Feed::Ledger { inst: Feed::HERE, key: own.key, block: 4, way: own.way.clone() }, SOL_SECOND_HERE, t.ledger, Stat::Mean));
    Rule::Median(l)
}

/// A loan on SOL for one term: of the lamports of a set the lender has what `owed` dollars for a SOL come to, and the borrower the rest. It is one payment at the end, so nobody is liquidated.
pub fn loan(owed: u64, own: &OwnPool, t: &Times) -> Option<Canonical> {
    let legs = vec!["Lender".into(), "Borrower".into()];
    Canonical::new(&format!("A loan of {} on a SOL", dollars(owed)), legs, Basis::Waterfall { unit: SOL, owed: vec![owed] }, sol_in_dollars(own, t), t)
}

/// `terms` loans one after another, each of `add` more for the interest of a term. Whoever stays from one to the next redeems a note of the one and splits a set of the other in one transaction
/// ([`super::portfolio`]), and each is a market of its own: nobody is held to go on.
pub fn rolling_loan(owed: u64, add: u64, terms: u64, own: &OwnPool, t: &Times) -> Option<Vec<Canonical>> {
    (0..terms).map(|i| loan(owed.checked_add(add.checked_mul(i)?)?, own, &t.after(i)?)).collect()
}

/// A collar on SOL: up to `floor` dollars for a SOL come first, from there to `cap` its holder has, and what is over is sold.
pub fn collar(floor: u64, cap: u64, own: &OwnPool, t: &Times) -> Option<Canonical> {
    let legs = vec![format!("The first {}", dollars(floor)), format!("From there to {}", dollars(cap)), "What is over".into()];
    Canonical::new("A collar on SOL", legs, Basis::Waterfall { unit: SOL, owed: vec![floor, cap] }, sol_in_dollars(own, t), t)
}

/// What an ETH is worth on Base (`8453`) in Uniswap v3 WETH/USDC over a window of Base blocks, as a smooth density curve about `now`.
pub fn base_weth_usdc(now: u64, window: Window, opens: u64, deadline: u64) -> Option<Canonical> {
    let hundred = 100 * DOLLAR;
    let corner = now.checked_add(hundred / 2)? / hundred * hundred;
    let at = |away: i64| corner.checked_add_signed(away * hundred as i64);
    let basis = density(at(-8)?, at(8)?, &[at(-3)?, at(-1)?, at(1)?, at(3)?], corner, hundred / 4);
    let Basis::Knots { degree, knots, .. } = &basis else { return None };
    let legs = centres(*degree, knots).into_iter().map(|c| format!("Around {}", dollars(c))).collect();
    let t = Times { ethereum: window, solana: window, ledger: window, opens, deadline };
    let feed = Feed::Evm { chain: BASE, account: BASE_WETH_USDC, slot: [0; 32] };
    Canonical::new("ETH/USD on Base (WETH/USDC)", legs, basis, Rule::Path(path(feed, ETH_FIRST, window, Stat::Mean)), &t)
}

/// What a tokenized equity on Robinhood Chain (`4663`) is worth in six-decimal USD from its L2 storage feed, as a smooth density curve about `now`.
/// Supply the contract and storage slot for this ticker. The ticker alone does not identify a feed.
pub fn robinhood_equity(ticker: &str, oracle: [u8; 20], slot: [u8; 32], now: u64, window: Window, opens: u64, deadline: u64) -> Option<Canonical> {
    if ticker.is_empty() || ticker.len() > 16 {
        return None;
    }
    let (basis, about) = curve_about(now)?;
    let legs = about.into_iter().map(|c| format!("Around {}", dollars(c))).collect();
    let t = Times { ethereum: window, solana: window, ledger: window, opens, deadline };
    let feed = Feed::Evm { chain: ROBINHOOD, account: oracle, slot };
    let name = format!("{ticker}/USD on Robinhood Chain");
    Canonical::new(&name, legs, basis, Rule::Path(path(feed, Read::Whole(Bits { lo: 0, n: 64 }), window, Stat::Last)), &t)
}

/// What the circuit in force in the contract at `contract` costs at the end of the window, in rows ([`super::bounty`]): of `rows` now, how many are left. The contract pays for each row that is saved,
/// and this market says what is thought of the next ones. Everything it asks is in the ledger, so it is over a batch after its window.
pub fn circuit_cost(contract: Root, rows: u64, t: &Times) -> Option<Canonical> {
    let mut cuts: Vec<u64> = [50, 75, 90].iter().map(|p| rows / 100 * p + rows % 100 * p / 100).chain([rows]).collect();
    cuts.dedup();
    let mut legs = vec![format!("Under {} rows", cuts[0])];
    legs.extend(cuts.windows(2).map(|w| format!("{} to {}", w[0], w[1] - 1)));
    legs.push(format!("Still {} or more", rows));
    let feed = Feed::Ledger { inst: Feed::HERE, key: contract, block: 4, way: super::bounty::Contract::COST.to_vec() };
    Canonical::new("What a circuit will cost", legs, Basis::Ranges { cuts }, Rule::Path(path(feed, Read::Whole(Bits::word(0)), t.ledger, Stat::Last)), t)
}

/// What each leg is paid of 2^62 at every outcome there is, the last when nobody could say: what a dealer in the legs prices by. `None` for a market whose number is of a value, a loan's or a
/// collar's: its legs trade in its hall.
pub fn states(k: &MarketKey) -> Option<Vec<Vec<u64>>> {
    let up = Q62_BITS.checked_sub(k.q.trailing_zeros()).filter(|_| k.q.is_power_of_two())?;
    Some(k.basis.outcomes(k.q)?.into_iter().map(|p| p.into_iter().map(|n| n << up).collect()).collect())
}

/// A dealer in the legs of `k` that nobody has a key of. `b`: how deep it is, in sets. What it was founded with is the most it can lose at any outcome, in parts of a set as `b` is.
pub fn dealer(k: &MarketKey, b: u64, kappa_bps: u64, kappa_prime_bps: u64) -> Result<ScoringDealerState, ScoringDealerError> {
    let states = states(k).ok_or(ScoringDealerError::InvalidParameters)?;
    let most = subsidy_of(b, states.len())?;
    ScoringDealerState::founded_with_states(b, most.into(), states, kappa_bps, kappa_prime_bps)
}

#[cfg(any(test, feature = "deterministic-testing"))]
pub mod fixtures;
#[cfg(any(test, feature = "deterministic-testing"))]
pub mod tries;

#[cfg(test)]
#[path = "canonical_markets_tests.rs"]
mod tests;
