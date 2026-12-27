// SPDX-License-Identifier: AGPL-3.0-or-later
//! A venue for $DREGG against SOL from its first share to its last, with books of every party; and what each rule of it is there against.

use std::collections::{BTreeMap, HashMap};

use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};

use super::super::Delta;
use super::super::fission::Ask;
use super::super::bounty_hunter::supercompile_slbc_slrn;
use super::super::dark_ladder::{DarkLadderVault, LadderLot};
use super::super::market_evidence::{BlockAnchor, Blocks};
use super::super::scoring_dealer::identity_states_q62;
use super::super::step::claims::key_of;
use super::super::step::tx_of;
use super::*;

const DREGG: Asset = 7;
const LOT: u64 = 1_000_000;
const START: u64 = 10_000;
const EPOCH: u64 = 1_000;
const HERE: Root = [4; 4];
const BASE_CHAIN: u64 = 8453;
const POOL: [u8; 20] = [0x42; 20];
/// What everybody comes with, of each asset.
const PURSE: i128 = 1_000_000_000_000_000;

// --- A chain with one account ---

fn keccak(b: &[u8]) -> [u8; 32] {
    HostKeccak256.keccak256(b)
}

fn rlp(tag: u8, body: &[u8]) -> Vec<u8> {
    let head = match body.len() {
        n @ 0..=55 => vec![tag + n as u8],
        n => {
            let len: Vec<u8> = n.to_be_bytes().into_iter().skip_while(|b| *b == 0).collect();
            [&[tag + 55 + len.len() as u8], &len[..]].concat()
        }
    };
    [head, body.to_vec()].concat()
}

fn string(b: &[u8]) -> Vec<u8> {
    if let [x @ 0..=127] = b { vec![*x] } else { rlp(0x80, b) }
}

/// A trie of one leaf: its root and its node.
fn lone_leaf(key: &[u8], value: &[u8]) -> ([u8; 32], Vec<u8>) {
    let node = rlp(0xc0, &[string(&[&[0x20], &keccak(key)[..]].concat()), string(value)].concat());
    (keccak(&node), node)
}

/// The state of a chain where `POOL` has `x` in its first slot, and the evidence of it at `block`.
fn state_of(x: u8, block: u64) -> ([u8; 32], Shown) {
    let (storage, slot_node) = lone_leaf(&[0; 32], &string(&[x]));
    let account = rlp(0xc0, &[string(&[1]), string(&[]), string(&storage), string(&keccak(&[]))].concat());
    let (root, node) = lone_leaf(&POOL, &account);
    (root, Shown::Evm { feed: base_feed(), time: block, account: vec![node], storage: vec![slot_node] })
}

fn base_feed() -> Feed {
    Feed::Evm { chain: BASE_CHAIN, account: POOL, slot: [0; 32] }
}

/// A receiver that has followed Base through `blocks`, each with its block's number in the slot, less 100.
fn follows(blocks: &[u64]) -> Seen {
    let mut b = Blocks::default();
    b.insert_parsed(blocks.iter().map(|n| (*n, BlockAnchor { hash: [*n as u8; 32], state_root: state_of((n - 100) as u8, *n).0 })).collect());
    Seen { evm: [(BASE_CHAIN, b)].into(), ..Seen::default() }
}

// --- A venue ---

fn key() -> VenueKey {
    let (slbc, slrn) = demo_kernel();
    VenueKey {
        base: DREGG,
        lot_size: LOT,
        quote: NATIVE,
        reward: DREGG,
        prices: (0..20).map(|i| 100_000 + 5_000 * i).collect(),
        kappa_bps: 12,
        kappa_prime_bps: 18,
        dealer: None,
        compile_bps: 1_500,
        keeper_bps: 500,
        reserve_floor: 100_000_000,
        epoch_cap: 50_000_000,
        epoch_slots: EPOCH,
        liquidity: DepthCurve { target: 5_000, per_slot: 10_000 },
        feeds: vec![WatchedFeed { feed: base_feed(), curve: Curve { grace: 20, per_slot: 2_000, cap: 1_000_000 }, slots_per_block: 5, from_block: 100 }],
        keeper: Curve { grace: 10, per_slot: 1_000, cap: 5_000_000 },
        kernel: KernelTerms { owner: [0; 32], sponsor: [0; 32], reward: 50_000, given: 2, weights: Weights::default(), max_steps: 8, max_nodes: 64, number: 0 },
        first_kernel: kernel_digest(&slbc, &slrn),
        min_shares: 10,
        start_slot: START,
        number: 0,
    }
}

/// The books of everybody: what each has of each asset. The venue may owe its own shares, and nobody else may owe anything.
struct World {
    key: VenueKey,
    venue: AutopoieticVenue,
    has: BTreeMap<(&'static str, Asset), i128>,
    seen: Seen,
    nonce: u64,
}

const VENUE: &str = "venue";

impl World {
    fn new(key: VenueKey) -> Self {
        let (slbc, slrn) = demo_kernel();
        let venue = key.genesis(slbc, slrn).unwrap();
        World { key, venue, has: BTreeMap::new(), seen: follows(&[]), nonce: 0 }
    }

    fn give(&mut self, who: &'static str, asset: Asset, n: i128) {
        *self.has.entry((who, asset)).or_default() += n;
    }

    fn of(&self, who: &'static str, asset: Asset) -> i128 {
        self.has.get(&(who, asset)).copied().unwrap_or(0)
    }

    fn supply(&self) -> BTreeMap<Asset, i128> {
        let mut s = BTreeMap::new();
        self.has.iter().for_each(|((_, a), n)| *s.entry(*a).or_default() += n);
        s.retain(|_, n| *n != 0);
        s
    }

    fn statement(&self, slot: u64, tx: Digest, done: &Stepped) -> LegStatement {
        LegStatement {
            tx,
            key: self.key.home(),
            nonce: self.nonce,
            slot,
            before: self.venue.commitment(),
            after: done.after.commitment(),
            deltas: done.moved.iter().map(|(asset, n)| Delta { asset: *asset, delta: i64::try_from(*n).unwrap() }).collect(),
        }
    }

    /// `who` does `action` at `slot`: the leg is checked as a receiver does, in its bytes too, and the books are kept.
    fn run(&mut self, who: &'static str, slot: u64, action: AutopoieticMove) -> Result<Stepped, String> {
        let done = self.venue.step(&self.key, slot, &action, &HERE, &self.seen)?;
        let tx = match &action {
            AutopoieticMove::ClaimSupercompileUpgrade { salt, payout: KernelPayout::Here(to), .. } => wide(&tx_of(salt, &[], [short(&self.key.home()), *to].into_iter())),
            _ => [9; 50],
        };
        let st = self.statement(slot, tx, &done);
        let leg = AutopoieticLeg { key: self.key.clone(), before: self.venue.clone(), action };
        assert_eq!(AutopoieticLeg::from_bytes(&leg.to_bytes()).as_ref(), Some(&leg));
        leg.check(&|d| *d, &st, &HERE, &self.seen).unwrap();
        // Any atom more or less is another leg.
        for i in 0..st.deltas.len() {
            let mut other = st.clone();
            other.deltas[i].delta += 1;
            assert!(leg.check(&|d| *d, &other, &HERE, &self.seen).is_err());
        }
        let supply = self.supply();
        for (a, n) in &done.moved {
            self.give(VENUE, *a, *n);
            self.give(who, *a, -*n);
        }
        assert_eq!(supply, self.supply(), "an asset that does not add up");
        assert!(self.has.iter().all(|((w, _), n)| *w == VENUE || *n >= 0), "{who} gave what it does not have");
        (self.venue, self.nonce) = (done.after.clone(), self.nonce + 1);
        self.holds();
        Ok(done)
    }

    /// The account has what its state says, and its reserves what the ladder owes. What all shares have together is there.
    fn holds(&self) {
        let (v, says) = (&self.venue.vault, self.venue.holds(&self.key));
        says.iter().for_each(|(a, n)| assert_eq!(self.of(VENUE, *a), *n, "asset {a}"));
        assert!(v.is_backed(&self.key));
        if let Some(d) = v.dealer_state(&self.key) {
            assert!(d.b == 0 || d.potential().unwrap() >= 0);
        }
        let all: Vec<Redeemed> = v.cohorts.iter().map(|c| v.worth(c.epoch, c.shares).unwrap()).collect();
        let sum = |f: &dyn Fn(&Redeemed) -> u64| all.iter().map(|r| u128::from(f(r))).sum::<u128>();
        assert!(sum(&|r| r.base_lots) <= v.base_lots.into() && sum(&|r| r.fees) <= v.fee_pot.into() && sum(&|r| r.patronage) <= v.inc_pot.into());
        assert!(self.venue.gauge.spent <= self.key.epoch_cap);
    }
}

fn lock(shares: u64) -> AutopoieticMove {
    AutopoieticMove::LockShieldedLp { shares, open_at: None }
}

fn open(shares: u64, bin: u32) -> AutopoieticMove {
    AutopoieticMove::LockShieldedLp { shares, open_at: Some(bin) }
}

fn burn(epoch: u64, shares: u64) -> AutopoieticMove {
    AutopoieticMove::BurnShieldedLp { epoch, shares }
}

fn sweep(delta_lots: i64) -> AutopoieticMove {
    AutopoieticMove::TradeWithFeeSplit { route: Route::Ladder { delta_lots } }
}

fn relay(block: u64) -> AutopoieticMove {
    AutopoieticMove::ClaimRelayerBounty { feed: 0, block, shown: Box::new(state_of((block - 100) as u8, block).1) }
}

/// A world where Alice, Bob and a trader have both assets and somebody gave the venue an endowment.
fn funded(key: VenueKey) -> World {
    let mut w = World::new(key);
    for who in ["alice", "bob", "trader", "patron"] {
        w.give(who, DREGG, PURSE);
        w.give(who, NATIVE, PURSE);
    }
    w.run("patron", START, AutopoieticMove::Endow { amount: 1_000_000_000 }).unwrap();
    w
}

/// From nothing to nothing: a stream for the first shares, trades and their fees, news of Base, a cheaper circuit, and everybody out.
#[test]
fn a_venue_pays_for_what_it_depends_on_and_everybody_leaves_whole() {
    let mut w = funded(key());
    let k = w.key.clone();
    let home = k.home();
    let quote = |w: &World, slot, what| w.venue.quote(&w.key, slot, what);

    // Nobody is in the pool, so depth is quoted highest; and nothing leaves the endowment, for there is nobody to have it.
    assert_eq!(quote(&w, START + 50, DependencyKind::ShieldedLiquidity), 10_000);
    w.run("patron", START + 50, AutopoieticMove::TickGauge).unwrap();
    assert_eq!(w.venue.gauge.endowment, 1_000_000_000);
    assert!(w.run("trader", START + 50, sweep(1)).is_err());

    // Alice locks the first 2000 shares: 10 bins of $DREGG over the price and 10 of SOL under it.
    let first = START / EPOCH;
    w.run("alice", START + 100, open(2_000, 10)).unwrap();
    assert_eq!(w.of("alice", lp_sub_asset(&home, first)), 2_000);
    assert_eq!((w.venue.vault.base_lots, w.venue.vault.quote), (20_000, 2_000 * (0..10).map(|i| 100_000 + 5_000 * i).sum::<u64>()));

    // 100 slots at 3000 of 5000 missing. Then Bob joins the same cohort, and pays in what its shares have earned.
    assert_eq!(quote(&w, START + 100, DependencyKind::ShieldedLiquidity), 6_000);
    let before = w.venue.vault.worth(first, 2_000).unwrap();
    assert_eq!(before.patronage, 0);
    w.run("bob", START + 200, lock(1_000)).unwrap();
    let v = &w.venue.vault;
    assert_eq!((v.worth(first, 2_000).unwrap().patronage, v.worth(first, 1_000).unwrap().patronage, v.inc_pot), (600_000, 300_000, 900_000));
    assert_eq!(quote(&w, START + 200, DependencyKind::ShieldedLiquidity), 4_000);

    // Trades: up through a bin and a half, and back. The fees are thirty parts of ten thousand, and an atom.
    let (alice, bob) = (w.of("alice", lp_sub_asset(&home, first)), w.of("bob", lp_sub_asset(&home, first)));
    let up = w.run("trader", START + 205, sweep(4_500)).unwrap();
    let paid = 3_000 * 150_000 + 1_500 * 155_000;
    let fee = paid * 30 / 10_000 + 1;
    // Nobody brought a batch in the first 205 slots, so the first one gets back all that the pot has, which is the part of its own fee.
    let (compile, keeper) = (fee * 1_500 / 10_000, fee * 500 / 10_000);
    assert_eq!((net(&up.moved, DREGG), net(&up.moved, NATIVE)), (-4_500 * i128::from(LOT), i128::from(paid + fee - keeper)));
    let g = &w.venue.gauge;
    assert_eq!((g.kernel.bounty, g.keeper_pot, w.venue.vault.fee_pot), (compile, 0, fee - compile - keeper));
    // After a silence of 95 slots, 10 of them in grace, the next one gets back a thousand for each.
    let down = w.run("trader", START + 300, sweep(-4_500)).unwrap();
    let back = 85_000;
    assert_eq!(w.venue.gauge.keeper_pot, keeper - back);
    assert_eq!(net(&down.moved, NATIVE), i128::from(fee) - i128::from(paid) - i128::from(back));
    // The ladder is where it was, with what it had; and no trade touched a share.
    assert_eq!((w.venue.vault.cursor, w.venue.vault.sold, w.venue.vault.base_lots), (10, 0, 30_000));
    assert_eq!((w.of("alice", lp_sub_asset(&home, first)), w.of("bob", lp_sub_asset(&home, first))), (alice, bob));

    // The word of Base is 300 slots old. The quote rises until somebody brings a proof.
    let news = DependencyKind::FinalityRelayer { feed: 0 };
    assert_eq!([START + 20, START + 21, START + 300, START + 900].map(|s| quote(&w, s, news)), [0, 2_000, 560_000, 1_000_000]);
    // A block that the receiver has not followed, and the state of another block, are refused.
    assert!(w.run("relayer", START + 300, relay(160)).unwrap_err().contains("does not have"));
    w.seen = follows(&[150, 160]);
    let forged = AutopoieticMove::ClaimRelayerBounty { feed: 0, block: 160, shown: Box::new(state_of(51, 160).1) };
    assert!(w.run("relayer", START + 300, forged).is_err());
    let endowed = w.venue.gauge.endowment;
    w.run("relayer", START + 300, relay(160)).unwrap();
    assert_eq!((w.of("relayer", DREGG), w.venue.gauge.heads[0]), (560_000, Head { block: 160, clock: START + 300, value: [60, 0, 0, 0] }));
    assert_eq!(w.venue.gauge.endowment, endowed - 560_000);
    assert_eq!(quote(&w, START + 300, news), 0);
    assert!(w.run("relayer", START + 301, relay(160)).unwrap_err().contains("no newer"));

    // More trades fill the pot of the circuit, and somebody finds a lighter one.
    for i in 0..10 {
        w.run("trader", START + 310 + i, sweep(if i % 2 == 0 { 9_000 } else { -9_000 })).unwrap();
    }
    let c = w.venue.gauge.kernel.clone();
    let finder = [9; 32];
    let up = supercompile_slbc_slrn(&c.slbc, &c.slrn, &k.kernel.weights).unwrap().expect("a lighter circuit");
    let certificate = up.certificate(&c.slbc, &c.slrn, &finder);
    let salt = [1, 2, 3, 4];
    let improve = |finder| AutopoieticMove::ClaimSupercompileUpgrade {
        slbc: up.slbc.clone(),
        slrn: up.slrn.clone(),
        certificate: certificate.clone(),
        finder,
        salt,
        payout: KernelPayout::Here(key_of(&finder)),
    };
    assert!(w.run("thief", START + 330, improve([8; 32])).unwrap_err().contains("another finder"));
    let done = w.run("finder", START + 330, improve(finder)).unwrap();
    let saved = u64::try_from(c.weight(&k.kernel).unwrap() - done.after.gauge.kernel.weight(&k.kernel).unwrap()).unwrap();
    assert!(saved > 0);
    assert_eq!(w.of("finder", NATIVE), i128::from((50_000 * saved).min(c.bounty)));
    assert!(w.run("finder", START + 331, improve(finder)).is_err());

    // The shares of an epoch are redeemed when it is over.
    assert!(w.run("alice", START + 999, burn(first, 2_000)).unwrap_err().contains("not over"));
    let later = START + EPOCH;
    let has = |w: &World, who| (w.of(who, DREGG), w.of(who, NATIVE));
    let (a, b) = (has(&w, "alice"), has(&w, "bob"));
    w.run("alice", later, burn(first, 2_000)).unwrap();
    w.run("bob", later, burn(first, 1_000)).unwrap();
    let (a2, b2) = (has(&w, "alice"), has(&w, "bob"));
    // Both have back more $DREGG and more SOL than they locked: the stream and the fees.
    let start = PURSE;
    assert!(a2.0 > start && a2.1 > start && b2.0 > start && b2.1 > start, "{a:?} {b:?} {a2:?} {b2:?}");
    let v = &w.venue.vault;
    assert_eq!((v.depth(), v.base_lots, v.quote, v.cohorts.len()), (0, 0, 0, 0));
    // What rounding left is less than an atom for each payment.
    assert!(v.fee_pot < 32 && v.inc_pot < 16, "{} {}", v.fee_pot, v.inc_pot);
    println!("Alice: {} atoms of $DREGG and {} lamports more than she locked; Bob: {} and {}", a2.0 - start, a2.1 - start, b2.0 - start, b2.1 - start);
    assert!(w.venue.gauge.endowment >= k.reserve_floor);
}

/// Lean `tooth_unindexed_join_steals_prior_fees`, `shielded_lp_no_dilution_on_join_or_exit`, `round_trip_never_profits`.
#[test]
fn nobody_pays_for_a_newcomer() {
    let mut w = funded(key());
    let e = START / EPOCH;
    w.run("alice", START, open(2_000, 7)).unwrap();
    w.run("trader", START + 3, sweep(7_777)).unwrap();
    let before = w.venue.vault.worth(e, 2_000).unwrap();
    assert!(before.fees > 0);
    let has = (w.of("bob", DREGG), w.of("bob", NATIVE));
    w.run("bob", START + 3, lock(3_333)).unwrap();
    let after = w.venue.vault.worth(e, 2_000).unwrap();
    assert!(after.base_lots >= before.base_lots && after.quote >= before.quote);
    assert_eq!((after.fees, after.patronage), (before.fees, before.patronage));
    // Bob's shares have no more than he paid for them.
    let his = w.venue.vault.worth(e, 3_333).unwrap();
    assert!(i128::from(his.base_lots * LOT + his.patronage) <= has.0 - w.of("bob", DREGG) && i128::from(his.quote + his.fees) <= has.1 - w.of("bob", NATIVE));
    // Alice's shares lose nothing by his leaving either.
    let next = START + EPOCH;
    w.run("trader", next, AutopoieticMove::TickGauge).unwrap();
    let before = w.venue.vault.worth(e, 2_000).unwrap();
    w.run("bob", next, burn(e, 3_333)).unwrap();
    let after = w.venue.vault.worth(e, 2_000).unwrap();
    assert!(after.base_lots >= before.base_lots && after.quote >= before.quote && after.fees == before.fees && after.patronage == before.patronage);
    // Lean's table: 100 shares that earned 1000, and 100 more.
    let cum = 10 * u128::from(Q62_ONE);
    assert_eq!((earned(cum, 0, 200).unwrap(), buy_in(cum, 0, 100).unwrap()), (2_000, 1_000));
    assert_eq!((earned(cum + 1, 0, 3).unwrap(), buy_in(cum + 1, 0, 3).unwrap()), (30, 31));
}

/// Lean `autopoietic_deficit_monotone_incentive`, `relay_in_parts`, `relay_whole`.
#[test]
fn what_is_missing_most_pays_most_and_parts_pay_the_whole() {
    let k = key();
    let f = &k.feeds[0];
    for d in 0..6_000 {
        let (a, b) = (k.liquidity.quote(d), k.liquidity.quote(d + 1));
        assert!(if d < 5_000 { b < a } else { a == 0 && b == 0 }, "{d}");
    }
    for t in 0..1_000 {
        let (a, b) = (f.curve.quote(t), f.curve.quote(t + 1));
        assert!(if t < 20 { b >= a && a == 0 } else if a < f.curve.cap { a < b } else { a == b }, "{t}");
    }
    for (stale, a, b) in [(300, 10, 20), (300, 1, 59), (900, 40, 140), (15, 1, 2), (600, 0, 7)] {
        assert_eq!(f.pay(stale, a) + f.pay(stale - a * 5, b), f.pay(stale, a + b), "{stale} {a} {b}");
    }
    assert_eq!(f.pay(300, 60), f.curve.quote(300));
    // A tip only one block newer earns at most five slots but resets the freshness clock.
    let mut w = funded(k);
    w.seen = follows(&[101]);
    w.run("relayer", START + 400, relay(101)).unwrap();
    assert_eq!((w.of("relayer", DREGG), w.venue.gauge.heads[0].clock), (10_000, START + 400));
}

#[test]
fn only_the_current_finalized_tip_pays_across_slots() {
    let mut w = funded(key());
    let before = w.venue.clone();
    let old = relay(101);
    let then = before.step(&w.key, START + 100, &old, &HERE, &follows(&[101])).unwrap();
    let st = w.statement(START + 100, [9; 50], &then);
    let leg = AutopoieticLeg { key: w.key.clone(), before: before.clone(), action: old };
    w.seen = follows(&(101..=180).collect::<Vec<_>>());
    assert!(leg.check(&|d| *d, &st, &HERE, &w.seen).unwrap_err().contains("finalized tip"));
    for block in 101..180 {
        assert!(w.run("relayer", START + block, relay(block)).unwrap_err().contains("finalized tip"));
    }
    assert_eq!(w.venue, before);
    let once = before.step(&w.key, START + 400, &relay(180), &HERE, &w.seen).unwrap();
    assert_eq!(w.run("relayer", START + 400, relay(180)).unwrap(), once);
    assert!(w.run("relayer", START + EPOCH, relay(180)).is_err());
    assert_eq!(w.of("relayer", DREGG), 760_000);
    w.seen = follows(&[180, 181]);
    w.run("relayer", START + 430, relay(181)).unwrap();
    assert_eq!(w.of("relayer", DREGG), 770_000);
}

#[test]
fn a_ledger_feed_closes_only_before_the_last_batch_slot() {
    let mut seen = Seen::default();
    let feed = |inst| Feed::Ledger { inst, key: [1; 4], block: 0, way: vec![] };
    seen.ledgers.entry(HERE).or_default().push(20, [1; 4]).unwrap();
    assert_eq!(seen.finalized_tip(&feed(Feed::HERE), &HERE), None);
    seen.ledgers.get_mut(&HERE).unwrap().push(27, [2; 4]).unwrap();
    assert_eq!(seen.finalized_tip(&feed(Feed::HERE), &HERE), Some(26));
    assert_eq!(seen.finalized_tip(&feed(HERE), &[5; 4]), Some(26));
    assert_eq!(seen.finalized_tip(&feed([5; 4]), &HERE), None);
}

/// The cap of an epoch and the floor, against somebody who claims whatever there is.
#[test]
fn the_floor_stays_and_an_epoch_has_a_cap() {
    let mut k = key();
    k.epoch_cap = 1_500_000;
    k.reserve_floor = 995_000_000;
    let mut w = funded(k.clone());
    w.run("alice", START, open(10, 0)).unwrap();
    let mut left = vec![];
    for i in 1..10 {
        // At the end of an epoch and at the beginning of the next.
        for slot in [START + i * EPOCH - 1, START + i * EPOCH] {
            w.run("alice", slot, AutopoieticMove::TickGauge).unwrap();
        }
        left.push(w.venue.gauge.endowment);
    }
    assert!(left.windows(2).all(|p| p[0] - p[1] <= 2 * k.epoch_cap));
    assert_eq!(left.last(), Some(&k.reserve_floor));
    w.seen = follows(&[200]);
    w.run("relayer", START + 9 * EPOCH + 5, relay(200)).unwrap();
    assert_eq!((w.of("relayer", DREGG), w.venue.gauge.endowment), (0, k.reserve_floor));
}

/// Lean `own_trade_never_profits`: whoever has all the shares and trades alone, after any silence.
#[test]
fn trading_with_oneself_earns_nothing() {
    for silence in [1, 50, 900] {
        let mut w = funded(key());
        let e = START / EPOCH;
        w.run("alice", START, open(5_000, 10)).unwrap();
        // Others' fees are in the pots.
        (0..20).for_each(|i| drop(w.run("trader", START + 1 + i, sweep(if i % 2 == 0 { 20_000 } else { -20_000 })).unwrap()));
        let at = START + 20 + silence;
        w.run("alice", at, AutopoieticMove::TickGauge).unwrap();
        let worth = |w: &World| {
            let r = w.venue.vault.worth(e, 5_000).unwrap();
            (w.of("alice", DREGG) + i128::from(r.base_lots * LOT), w.of("alice", NATIVE) + i128::from(r.quote + r.fees))
        };
        let before = worth(&w);
        w.run("alice", at, sweep(1_000)).unwrap();
        w.run("alice", at, sweep(-1_000)).unwrap();
        let after = worth(&w);
        assert!(after.0 <= before.0 && after.1 <= before.1, "{silence}: {before:?} {after:?}");
    }
}

/// Shares that come and go around one trade would take the fees of those that stay. They are not redeemed before their epoch is over.
#[test]
fn shares_stay_through_their_epoch() {
    let mut w = funded(key());
    let e = START / EPOCH;
    w.run("alice", START, open(1_000, 10)).unwrap();
    w.run("bob", START + 5, lock(20_000)).unwrap();
    w.run("trader", START + 5, sweep(500)).unwrap();
    assert!(w.run("bob", START + 5, burn(e, 20_000)).is_err());
    // The next epoch's shares are another asset, and begin with nothing earned.
    w.run("bob", START + EPOCH, lock(50)).unwrap();
    let v = &w.venue.vault;
    assert_eq!((v.cohorts.len(), v.worth(e + 1, 50).unwrap().fees, v.worth(e + 1, 50).unwrap().patronage), (2, 0, 0));
    assert_ne!(lp_sub_asset(&w.key.home(), e), lp_sub_asset(&w.key.home(), e + 1));
    assert!(w.run("bob", START + EPOCH, burn(e + 1, 50)).is_err());
    assert!(w.run("bob", START + EPOCH, burn(e, 21_001)).is_err());
    assert!(w.run("bob", START + EPOCH, lock(9)).is_err());
}

/// Lean `pool_is_vaults`, `ladder_forgets_the_way`: at the edge of a bin the pool is so many of `dark_ladder`'s vaults, and the way there says nothing.
#[test]
fn the_pool_is_so_many_ladders() {
    let mut w = funded(key());
    w.run("alice", START, open(300, 4)).unwrap();
    let book: Vec<LadderLot> = w.key.prices.iter().map(|p| LadderLot { owner: [1; 32], bin_id: 1, price: *p }).collect();
    let mut one = DarkLadderVault::new(book, 4).unwrap();
    let mut other = w.venue.clone();
    for (i, bins) in [3i64, 9, -14, 2, 16, -5].into_iter().enumerate() {
        one.move_cursor((one.cursor as i64 + bins) as usize).unwrap();
        // In two parts, of which one ends inside a bin.
        w.run("trader", START + i as u64, sweep(bins * 300 - 137)).unwrap();
        w.run("trader", START + i as u64, sweep(137)).unwrap();
        other = other.step(&w.key, START + i as u64, &sweep(bins * 300), &HERE, &Seen::default()).unwrap().after;
        let v = &w.venue.vault;
        assert_eq!((v.cursor as usize, v.sold, v.base_lots, v.quote), (one.cursor, 0, 300 * one.base_x, 300 * one.quote_y));
        assert_eq!((v.base_lots, v.quote), (other.vault.base_lots, other.vault.quote));
    }
    assert!(w.run("trader", START + 9, sweep(i64::MAX)).is_err() && w.run("trader", START + 9, sweep(-300 * 20)).is_err() && w.run("trader", START + 9, sweep(0)).is_err());
}

/// The dealer's claims move with its cash, its fee is the shares', and its depth follows them. Nobody takes its cash for claims that are not brought.
#[test]
fn the_dealer_is_shared_in_kind() {
    let claims = vec![501, 502, 503];
    let mut k = key();
    k.dealer = Some(DealerSleeve { claims: claims.clone(), states: identity_states_q62(3), b_per_share: 1_000 });
    let mut w = funded(k);
    let e = START / EPOCH;
    for who in ["alice", "bob", "trader"] {
        claims.iter().for_each(|c| w.give(who, *c, 100_000_000));
    }
    w.run("alice", START, open(2_000, 10)).unwrap();
    let d = w.venue.vault.dealer_state(&w.key).unwrap();
    assert_eq!((d.b, d.potential().unwrap()), (2_000_000, 0));
    let fill = d.quote_fill(vec![700_000, 0, 300_000], vec![0, 0, 0]).unwrap();
    assert!(fill.debit > 0 && fill.fee > 0);
    let trade = AutopoieticMove::TradeWithFeeSplit { route: Route::Dealer { fill: fill.clone() } };
    // The leg that moves the cash and leaves out the claims.
    let done = w.venue.step(&w.key, START + 1, &trade, &HERE, &Seen::default()).unwrap();
    let mut st = w.statement(START + 1, [9; 50], &done);
    let leg = AutopoieticLeg { key: w.key.clone(), before: w.venue.clone(), action: trade.clone() };
    leg.check(&|d| *d, &st, &HERE, &Seen::default()).unwrap();
    st.deltas.retain(|d| d.asset == NATIVE);
    assert!(leg.check(&|d| *d, &st, &HERE, &Seen::default()).unwrap_err().contains("does not move"));
    w.run("trader", START + 1, trade).unwrap();
    assert_eq!((w.of(VENUE, 501), w.of(VENUE, 502), w.of(VENUE, 503)), (700_000, 0, 300_000));

    // Bob joins with a part of everything, and the dealer is as much deeper.
    w.run("bob", START + 2, lock(1_000)).unwrap();
    let d = w.venue.vault.dealer.clone().unwrap();
    assert_eq!((d.inventory.clone(), w.of("bob", 501)), (vec![1_050_000, 0, 450_000], 100_000_000 - 350_000));
    assert!((2_900_000..=3_000_000).contains(&d.b), "{}", d.b);
    w.run("alice", START + EPOCH, burn(e, 2_000)).unwrap();
    w.run("bob", START + EPOCH, burn(e, 1_000)).unwrap();
    assert_eq!(w.venue.vault.dealer, Some(DealerBook { b: 0, cash: 0, inventory: vec![0; 3] }));
    let all = claims.iter().map(|c| w.of("alice", *c) + w.of("bob", *c) + w.of("trader", *c)).collect::<Vec<_>>();
    assert_eq!(all, vec![300_000_000; 3]);
    // Somebody begins it again.
    w.run("bob", START + EPOCH + 1, open(50, 3)).unwrap();
}

/// What a batch of a flow curve's orders does not have of each other crosses with the venue (Lean `VenueFlowCrossing`). The ladder buys whole lots back and sells as many as a
/// purchase's lamports pay for; the fill is a trade like any other, so the leg shows it, the books are kept, and its fee is the shares' and the two pots' to the unit.
#[test]
fn a_batchs_residual_crosses_with_the_ladder_and_its_fee_is_the_venues() {
    let mut w = funded(key());
    w.run("alice", START, open(2_000, 10)).unwrap();
    let pots = |v: &AutopoieticVenue| u128::from(v.vault.fee_pot) + u128::from(v.gauge.kernel.bounty) + u128::from(v.gauge.keeper_pot);
    // The fill of `ask` at `slot`, done by the orders' account: what it gave and has is what the venue's account took and gave.
    let cross = |w: &mut World, slot: u64, ask: Ask| -> FlowFill {
        let fill = w.venue.flow_fill(&w.key, slot, DREGG, &ask).unwrap();
        let (cash, tokens, before) = (w.of("trader", NATIVE), w.of("trader", DREGG), pots(&w.venue));
        let done = w.run("trader", slot, AutopoieticMove::TradeWithFeeSplit { route: fill.route.clone() }).unwrap();
        assert_eq!(done.after, fill.after);
        let (cash, tokens) = (w.of("trader", NATIVE) - cash, w.of("trader", DREGG) - tokens);
        let (gave, paid) = if ask.sell { (-tokens, cash) } else { (-cash, tokens) };
        assert_eq!((gave, paid), (fill.gave.into(), fill.paid.into()));
        assert!(fill.paid >= ask.least && if ask.sell { fill.gave == ask.amount } else { fill.gave <= ask.amount });
        // The fee is over and above the ladder's price, and all of it is somebody's: the shares', the pot for a lighter circuit, the pot for batches, and what comes back.
        assert_eq!(pots(&w.venue) - before + u128::from(fill.back), fill.fee.into());
        assert!(fill.fee > 0 && fill.back <= fill.fee * (w.key.compile_bps + w.key.keeper_bps) / FEE_BPS_DENOM);
        fill
    };

    // The orders sold three lots more than they bought: the ladder takes them back at the price of the bin it stands in, and the fee comes off what it pays.
    let sold = cross(&mut w, START + 1, Ask { sell: true, amount: 3 * LOT, least: 1 });
    assert_eq!((sold.route.clone(), sold.gave), (Route::Ladder { delta_lots: -3 }, 3 * LOT));
    let price = w.key.prices[9];
    assert_eq!(u128::from(sold.paid) + u128::from(sold.fee) - u128::from(sold.back), 3 * u128::from(price));
    // They bought more than they sold: as many lots as the lamports pay for with the fee, and one more would cost more than there is.
    let before = w.venue.clone();
    let bought = cross(&mut w, START + 2, Ask { sell: false, amount: 1_000_000, least: LOT });
    let Route::Ladder { delta_lots } = bought.route else { panic!("{:?}", bought.route) };
    assert!(delta_lots > 3 && bought.paid == delta_lots as u64 * LOT && bought.gave <= 1_000_000);
    let more = before.step(&w.key, START + 2, &sweep(delta_lots + 1), &HERE, &Seen::default()).unwrap();
    assert!(net(&more.moved, NATIVE) > 1_000_000);

    // What it does not fill: tokens that are no whole lots, more lots than it has sold, a price that it does not pay, another asset, and a venue without shares.
    let at = START + 3;
    let none = |w: &World, goods: Asset, ask: Ask| assert_eq!(w.venue.flow_fill(&w.key, at, goods, &ask), None, "{ask:?}");
    none(&w, DREGG, Ask { sell: true, amount: 3 * LOT + 1, least: 1 });
    none(&w, DREGG, Ask { sell: true, amount: 40_000 * LOT, least: 1 });
    none(&w, DREGG, Ask { sell: true, amount: LOT, least: 2 * price });
    none(&w, DREGG, Ask { sell: false, amount: 1_000_000, least: 100 * LOT });
    none(&w, DREGG, Ask { sell: false, amount: 1_000, least: 1 });
    none(&w, 99, Ask { sell: true, amount: LOT, least: 1 });
    none(&w, NATIVE, Ask { sell: true, amount: LOT, least: 1 });
    assert_eq!(funded(key()).venue.flow_fill(&key(), at, DREGG, &Ask { sell: true, amount: LOT, least: 1 }), None);
    // Whoever checks finds the same fill, and one slot later the same again but for the stream to the shares.
    let ask = Ask { sell: true, amount: 2 * LOT, least: 1 };
    let (a, b) = (w.venue.flow_fill(&w.key, at, DREGG, &ask).unwrap(), w.venue.flow_fill(&w.key, at, DREGG, &ask).unwrap());
    assert_eq!(a, b);
    assert_eq!(w.venue.flow_fill(&w.key, at + 1, DREGG, &ask).unwrap().paid, a.paid);
}

/// The dealer fills a residual of one of its claims out of its own book, where that moves this claim alone: what it delivers leaves it with nothing of some claim. A fill that would
/// need whole sets of the other claims is none of a flow curve's, which trades one asset for lamports.
#[test]
fn a_batchs_residual_of_a_claim_crosses_with_the_dealers_book() {
    let claims = vec![501, 502, 503];
    let mut k = key();
    k.dealer = Some(DealerSleeve { claims: claims.clone(), states: identity_states_q62(3), b_per_share: 1_000 });
    let mut w = funded(k);
    for who in ["alice", "trader"] {
        claims.iter().for_each(|c| w.give(who, *c, 100_000_000));
    }
    w.run("alice", START, open(2_000, 10)).unwrap();
    let d = w.venue.vault.dealer_state(&w.key).unwrap();
    let seed = d.quote_fill(vec![700_000, 0, 300_000], vec![0, 0, 0]).unwrap();
    w.run("alice", START + 1, AutopoieticMove::TradeWithFeeSplit { route: Route::Dealer { fill: seed } }).unwrap();
    assert_eq!(w.venue.vault.dealer.as_ref().unwrap().inventory, vec![700_000, 0, 300_000]);

    // Orders that sold more of the first claim than they bought: the dealer takes it, and pays what its potential says, less the fee.
    let ask = Ask { sell: true, amount: 50_000, least: 1 };
    let fill = w.venue.flow_fill(&w.key, START + 2, 501, &ask).unwrap();
    let Route::Dealer { fill: f } = &fill.route else { panic!("{:?}", fill.route) };
    assert_eq!((f.receive.clone(), f.deliver.clone(), fill.gave), (vec![50_000, 0, 0], vec![0; 3], 50_000));
    assert_eq!(i128::from(fill.paid) + i128::from(fill.fee) - i128::from(fill.back), f.debit);
    let cash = w.of("trader", NATIVE);
    let done = w.run("trader", START + 2, AutopoieticMove::TradeWithFeeSplit { route: fill.route.clone() }).unwrap();
    assert_eq!((done.after, w.of("trader", NATIVE) - cash, w.of(VENUE, 501)), (fill.after.clone(), fill.paid.into(), 750_000));

    // Orders that bought more than they sold: as much of the claim as the lamports pay for, out of what the dealer has of it.
    let ask = Ask { sell: false, amount: 20_000, least: 1 };
    let fill = w.venue.flow_fill(&w.key, START + 3, 501, &ask).unwrap();
    let Route::Dealer { fill: f } = &fill.route else { panic!("{:?}", fill.route) };
    assert!(f.receive == vec![0; 3] && f.deliver[1..] == [0, 0] && f.deliver[0] == fill.paid && fill.gave <= 20_000 && fill.paid < 750_000);
    let one_more = w.venue.vault.dealer_state(&w.key).unwrap().quote_fill(vec![0; 3], vec![fill.paid + 1, 0, 0]).unwrap();
    assert!(-one_more.debit + i128::from(one_more.fee) > 20_000, "one more would cost more than there is");
    let (cash, had) = (w.of("trader", NATIVE), w.of("trader", 501));
    let done = w.run("trader", START + 3, AutopoieticMove::TradeWithFeeSplit { route: fill.route.clone() }).unwrap();
    assert_eq!((done.after, cash - w.of("trader", NATIVE), w.of("trader", 501) - had), (fill.after.clone(), fill.gave.into(), fill.paid.into()));

    // A sale of the claim that the dealer has nothing of would leave it with some of every claim: that takes whole sets, and is no fill. Nor is a claim that is none of its own,
    // or the ladder's asset where the ladder does not pay the price.
    assert_eq!(w.venue.flow_fill(&w.key, START + 4, 502, &Ask { sell: true, amount: 10, least: 1 }), None);
    assert_eq!(w.venue.flow_fill(&w.key, START + 4, 504, &Ask { sell: true, amount: 10, least: 1 }), None);
    assert_eq!(w.venue.flow_fill(&w.key, START + 4, 502, &Ask { sell: false, amount: 20_000, least: 1 }), None);
    // With lamports enough the dealer sells all that it has of a claim, and no more.
    let all = w.venue.flow_fill(&w.key, START + 4, 503, &Ask { sell: false, amount: 100_000_000, least: 1 });
    assert!(all.as_ref().is_none_or(|f| f.paid == 300_000), "{all:?}");
}

/// Moves by a generator of numbers: whatever is taken keeps the books, which `World::run` checks after each.
#[test]
fn any_moves_keep_the_books() {
    let mut k = key();
    k.epoch_slots = 40;
    k.start_slot = START;
    let mut w = funded(k);
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut roll = |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x % n
    };
    w.seen = follows(&(101..220).collect::<Vec<_>>());
    let (mut slot, mut done, mut kinds) = (START, 0, HashMap::new());
    for _ in 0..600 {
        slot += roll(12);
        let who = ["alice", "bob"][roll(2) as usize];
        let kind = roll(6);
        let (who, action) = match kind {
            0 if w.venue.vault.depth() == 0 => (who, open(10 + roll(3_000), roll(21) as u32)),
            0 => (who, lock(10 + roll(3_000))),
            1 => match w.venue.vault.cohorts.get(roll(4) as usize) {
                Some(c) => (who, burn(c.epoch, 1 + roll(c.shares.min(4_000)))),
                None => continue,
            },
            2 | 3 => ("trader", sweep(roll(40_001) as i64 - 20_000)),
            4 => ("relayer", relay(219)),
            _ => ("patron", AutopoieticMove::Endow { amount: roll(1_000_000) }),
        };
        // Nobody burns another's shares.
        if let AutopoieticMove::BurnShieldedLp { epoch, shares } = &action && w.of(who, lp_sub_asset(&w.key.home(), *epoch)) < i128::from(*shares) {
            continue;
        }
        if w.run(who, slot, action).is_ok() {
            done += 1;
            *kinds.entry(kind).or_insert(0) += 1;
        }
    }
    println!("{done} moves taken: {kinds:?}");
    assert!(done > 200 && kinds.len() == 6);
}

/// A venue is where its key says it began: with nothing, and nobody's shares.
#[test]
fn a_venue_begins_with_nobodys_shares() {
    let k = key();
    let (slbc, slrn) = demo_kernel();
    assert_eq!(VenueKey::from_bytes(&k.to_bytes()), Some(k.clone()));
    let v = k.genesis(slbc.clone(), slrn.clone()).unwrap();
    assert!(k.genesis(slbc, vec![]).is_err());
    let action = AutopoieticMove::Endow { amount: 5 };
    let done = v.step(&k, START, &action, &HERE, &Seen::default()).unwrap();
    let w = World::new(k.clone());
    let st = w.statement(START, [9; 50], &done);
    let leg = AutopoieticLeg { key: k.clone(), before: v, action };
    leg.check(&|d| *d, &st, &HERE, &Seen::default()).unwrap();
    // At another address, one could have begun with shares of the maker's own.
    let elsewhere = LegStatement { key: [1; 50], ..st };
    assert!(leg.check(&|d| *d, &elsewhere, &HERE, &Seen::default()).is_err());
    for bad in [
        VenueKey { quote: DREGG, ..k.clone() },
        VenueKey { prices: vec![], ..k.clone() },
        VenueKey { prices: vec![2, 1], ..k.clone() },
        VenueKey { compile_bps: 9_600, ..k.clone() },
        VenueKey { epoch_slots: 0, ..k.clone() },
        VenueKey { min_shares: 0, ..k.clone() },
        VenueKey { dealer: Some(DealerSleeve { claims: vec![DREGG], states: vec![vec![Q62_ONE]], b_per_share: 1 }), ..k.clone() },
    ] {
        assert!(!bad.sound());
    }
}

#[test]
fn kernel_dealer_and_venue_issue_only_registered_home_rights() {
    use super::super::{Account, Action, Backend, Exec, Leg, Refused, Rules, State, VkAccount, evidence, scoring_dealer as dealer};
    use crate::sbpf_zk_exec::cpi::{Programs, Reserved, RENT};
    use crate::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
    use ed25519_dalek::{Signer as _, SigningKey};
    use evidence::{Proof, Verifier, VkDesc};

    let chain = evidence::Chain {
        id: [1; 50], assets: Default::default(), bridged: Default::default(),
        programs: Programs { deployed: vec![], token: SPL_TOKEN_PROGRAM_ID, reserved: Reserved::runtime(), rent: RENT },
        profile: dsig_binfield::BinZkProfile::Everyday80,
    };
    let payer = SigningKey::from_bytes(&[3; 32]);
    let desc = VkDesc::Signer(payer.verifying_key().to_bytes());
    let account = [2; 50];
    let mut world = evidence::World::default();
    let mut apply = |vk, before, after, proof, moved: Balances, kind, qty: i128| {
        let home = evidence::home(&vk, None, &before, 0);
        let right = derive_drg_right_sub_asset(&home, kind);
        assert_eq!(net(&moved, right), -qty);
        let rules = Rules {
            bridged: &|a| chain.is_bridged(a), asset_of: &|k| chain.asset_of(k), first: 0, deposits: &[], empty: chain.empty_account(),
            place: None, names: &|_| Some(vec![account, home]), handover_tx: &|_, _, _| unreachable!(), home: &evidence::home,
        };
        let mut state = State { slot: START, ..State::default() };
        let v = Verifier::new(&world, &chain);
        state = state.apply(&rules, &v, &Action::Register(vk)).unwrap();
        state = state.apply(&rules, &v, &Action::Create { vk, floor: None, commitment: before, number: 0, admission: None }).unwrap();
        let user = VkAccount { vk: desc.digest(), commitment: [0; 50], nonce: 0, floor: None, port: vec![(NATIVE, PURSE), (DREGG, PURSE)] };
        state.accounts.put(account, Account::Vk(user.clone())).unwrap();
        let tx = [4; 50];
        let deltas = |sign: i128| moved.iter().map(|&(asset, n)| Delta { asset, delta: (sign * n).try_into().unwrap() }).collect();
        let issuer = Leg { key: home, commitment: after, deltas: deltas(1), proof, skip: 0 };
        let mut pay = Leg { key: account, commitment: user.commitment, deltas: deltas(-1), proof: Proof::Signed { desc: desc.clone(), signature: [0; 64] }, skip: 0 };
        let signature = payer.sign(&user.states(tx, START, &pay).digest()).to_bytes();
        pay.proof = Proof::Signed { desc: desc.clone(), signature };
        let act = Action::Exec(Exec { tx, writes: vec![], evidence: None, legs: vec![issuer, pay], exits: vec![], fee: 0 });
        assert_eq!(state.apply(&rules, &v, &act).unwrap_err(), Refused::Port, "{:?}", v.why);
        assert_eq!(world.register_sub_asset(&chain, home, kind), Ok(right));
        let v = Verifier::new(&world, &chain);
        assert_eq!(v.sub_asset_owner(right), Some((home, kind)));
        let post = state.apply(&rules, &v, &act).unwrap();
        for (who, expected) in [(account, qty), (home, -qty)] {
            assert_eq!(net(&post.accounts.get(&who).unwrap().unwrap().as_vk().unwrap().port, right), expected);
        }
    };

    let mut before = ScoringDealerState::founded(1 << 20, 10_000_000, 2, 12, 18).unwrap();
    before.inventory[0] = 1_000;
    let key_d = dealer::DealerKey::of([7; 4], &before, 0);
    let fill = before.quote_fill(vec![0, 0], vec![100, 0]).unwrap();
    let leg = dealer::ScoringDealerLeg { key: key_d, before, action: dealer::DealerMove::Trade { fill } };
    let (after, gain) = leg.step().unwrap();
    assert!(gain > 0);
    let first = dealer::dealer_commitment(&leg.before);
    let mut moved = leg.claims_moved(&evidence::home(&key_d.digest(), None, &first, 0));
    moved.push((NATIVE, gain));
    apply(key_d.digest(), first, dealer::dealer_commitment(&after), Proof::ScoringDealer(Box::new(leg)), moved, 0, 100);

    let World { key, venue, .. } = World::new(key());
    let action = open(10, 5);
    let done = venue.step_at(key.kernel_home(), &key, START, &action, &HERE, &Seen::default()).unwrap();
    let kind = lp_kind(START / key.epoch_slots);
    let leg = AutopoieticLeg { key, before: venue, action };
    apply(leg.key.digest(), leg.before.commitment(), done.after.commitment(), Proof::AutopoieticVenue(Box::new(leg)), done.moved, kind, 10);
}

#[test]
fn gauge_book_accrues_across_an_epoch_boundary() {
    let mut w = funded(key());
    w.run("alice", START + 100, open(2_000, 10)).unwrap();
    let mut place = [1; 14];
    let slot = START + EPOCH + 200;
    place[5] = slot;
    // The final slot alone is insufficient. An invented earlier tick
    // must not unlock a second epoch's allowance or keeper rebate.
    for earlier in [[(START + 200, 0), (slot, 100)], [(START + 200, 1_000_111), (slot, 0)]] {
        let wrong = super::super::venue_circuit::general::gauge(&w.key, &w.venue, 0, &earlier, place).unwrap();
        assert!(wrong.execute().is_err());
    }
    let steps = [(slot, 1_000_111), (slot, 0)];
    let run = super::super::venue_circuit::general::gauge(&w.key, &w.venue, 0, &steps, place).unwrap();
    let e = run.execute().unwrap();
    assert_eq!(e.activation_counts, [1,2,1]);
    assert_eq!(e.statement.outs[0], 2);
    let proof = run.prove(&run.room().unwrap(), [19;32]).unwrap();
    assert_eq!(proof.statement.outs, e.statement.outs);
    place[5] -= 1;
    assert!(super::super::venue_circuit::general::gauge(&w.key, &w.venue, 0, &steps, place).unwrap().execute().is_err());
}
