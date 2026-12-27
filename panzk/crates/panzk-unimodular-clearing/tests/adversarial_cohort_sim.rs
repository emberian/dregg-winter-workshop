// SPDX-License-Identifier: AGPL-3.0-or-later
//! Markets under attack, in rounds that are drawn from a seed: whoever trades with a dealer that nobody has a key of, whoever shows evidence of a chain, and whoever stops the account that holds
//! everybody's deposits.
//!
//! What has to hold is compared in whole numbers, and each refusal by the error it is. `COHORT_SEED` and `COHORT_ROUNDS` draw others; a round that fails says its seed.
//!
//! * **A dealer** ([`panzk_unimodular_clearing::scoring_dealer`]) in the legs of a curve over knots: no portfolio is worth more than it costs at every outcome, a complete set moves neither price nor
//!   fee, what it loses is never over what it was founded with, and all that is paid at the end is what sets cost, to the atom.
//! * **A ladder** ([`panzk_unimodular_clearing::dark_ladder`]): what it holds is what its lots are, whoever came and went, and what one lot comes to says nothing of the way there. It meets a crowd
//!   where the most is gained, which is compared with every other place.
//! * **Prices that are no whole number** ([`panzk_unimodular_clearing::incidence`]): beside every allocation and every price of a small market, none is better.
//! * **A batch** ([`panzk_unimodular_clearing::account`]): its fills are worth as much as its prices say, and nothing comes from nowhere.
//! * **A stop**: from any point on nobody resolves anything, and each owner takes out what is theirs alone.
//! * **Evidence** of Ethereum's storage: any byte, node or root that is another is refused.

use std::collections::BTreeMap;

use dreggference_wire::solana_fill::evidence::state::{header, storage_word};
use panzk_unimodular_clearing::ClearingError;
use panzk_unimodular_clearing::account::{Asset, Deposit, Market, Resolution, Stage, State};
use panzk_unimodular_clearing::bind::Terms;
use panzk_unimodular_clearing::dark_ladder::{ClampBlock, DarkLadderError, DarkLadderVault, LadderLot, PrefixOptimalCert};
use panzk_unimodular_clearing::incidence::{IncidenceOrder, RatPrice, RootIncidenceLeg, evaluate_incidence_dual, solve_incidence_clearing, verify_incidence_rat_certificate};
use panzk_unimodular_clearing::order::{MersenneField, OrderShape};
use panzk_unimodular_clearing::scoring_dealer::{
    FEE_BPS_DENOM, HullAtom, NurbsSpec, Q62_ONE, ScoringDealerError, ScoringDealerFill, ScoringDealerState, check_hull_price_cert, dispersion_fee, hull_lmsr_value, project_and_certify_hull_prices,
    subsidy_of,
};
use panzk_unimodular_clearing::ticket::{self, Ticket};
use panzk_unimodular_clearing::unimodular::{DualOrderWitness, OrderSide, ValuationTier, VenueSetFacility, WalrasianCertificate, verify_walrasian_certificate};

/// The tries and headers that the canonical markets are tested on.
#[allow(dead_code)]
#[path = "../../panzk-ledger/src/solana_squared/canonical_markets/tries.rs"]
mod tries;

// --- Rounds ---

struct Draw(u64);

impl Draw {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// From 0 to `n - 1`.
    fn below(&mut self, n: u64) -> u64 {
        (u128::from(self.next()) * u128::from(n) >> 64) as u64
    }

    fn from(&mut self, lo: u64, hi: u64) -> u64 {
        lo + self.below(hi - lo + 1)
    }

    fn signed(&mut self, most: i64) -> i64 {
        self.below(2 * most as u64 + 1) as i64 - most
    }

    fn one<'a, T>(&mut self, l: &'a [T]) -> &'a T {
        &l[self.below(l.len() as u64) as usize]
    }

    fn shuffle<T>(&mut self, l: &mut [T]) {
        (1..l.len()).rev().for_each(|i| l.swap(i, self.below(i as u64 + 1) as usize));
    }

    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        std::array::from_fn(|_| self.next() as u8)
    }
}

/// Run `round` so many times, each with a draw of its own whose seed is told when it fails.
fn rounds(what: &str, n: u64, mut round: impl FnMut(&mut Draw)) {
    let number = |name: &str| std::env::var(name).ok().map(|v| v.parse::<u64>().expect("a number"));
    let n = number("COHORT_ROUNDS").unwrap_or(n);
    let first = number("COHORT_SEED").unwrap_or(0x5011_a2a2);
    struct Tell(u64);
    impl Drop for Tell {
        fn drop(&mut self) {
            if std::thread::panicking() {
                eprintln!("again: COHORT_SEED={} COHORT_ROUNDS=1", self.0);
            }
        }
    }
    for i in 0..n {
        let tell = Tell(first + i);
        round(&mut Draw(first + i));
        drop(tell);
    }
    println!("{what}: {n} rounds from seed {first}");
}

// --- A dealer ---

/// A curve over knots that can be there more than once, and the numbers that its market tells apart.
struct Curve {
    spec: NurbsSpec,
    step: i64,
    numbers: Vec<i64>,
}

impl Curve {
    fn draw(r: &mut Draw) -> Self {
        loop {
            let (degree, step, steps) = (r.below(4) as u32, r.from(1, 9) as i64, r.from(2, 20) as i64);
            let lo = r.signed(1_000);
            let mut inner = vec![];
            for _ in 0..r.below(4) {
                let level = lo + step * r.from(1, steps as u64 - 1) as i64;
                inner.extend(vec![level; r.from(1, u64::from(degree.max(1))) as usize]);
            }
            inner.sort_unstable();
            let end = |x| vec![x; degree as usize + 1];
            let spec = NurbsSpec::uniform_bspline(degree, [end(lo), inner, end(lo + step * steps)].concat());
            if spec.sound() && spec.legs() >= 2 {
                return Curve { spec, step, numbers: (0..=steps).map(|i| lo + i * step).collect() };
            }
        }
    }

    /// What each leg is paid of a whole at the number `x`, as a market over knots takes it: for the one under it that is told apart.
    fn pays(&self, x: i64) -> Vec<u64> {
        let (lo, hi) = (self.numbers[0], self.numbers[self.numbers.len() - 1]);
        let x = x.clamp(lo, hi);
        self.spec.basis(x - (x - lo) % self.step)
    }

    /// At every outcome: each number, and none.
    fn outcomes(&self) -> Vec<Vec<u64>> {
        self.numbers.iter().map(|x| self.pays(*x)).chain([even(self.spec.legs())]).collect()
    }
}

fn even(k: usize) -> Vec<u64> {
    let at = |i: usize| (u128::from(Q62_ONE) * i as u128 / k as u128) as u64;
    (0..k).map(|i| at(i + 1) - at(i)).collect()
}

/// Atoms that `held` of the legs are paid, rounded down.
fn worth(held: &[u64], pays: &[u64]) -> i128 {
    (held.iter().zip(pays).map(|(n, p)| u128::from(*n) * u128::from(*p)).sum::<u128>() >> 62) as i128
}

/// The dealer, everybody who has legs, and the sets that there are.
struct Venue {
    dealer: ScoringDealerState,
    founded: i128,
    /// Of each: its cash since it began, and its legs.
    traders: Vec<(i128, Vec<u64>)>,
    sets: i128,
}

/// A trade of `delta` legs with the dealer as it is: the fill that the dealer quotes, the sets that the trader makes beside it, and what it costs in all.
struct Trade {
    fill: ScoringDealerFill,
    sets: i128,
    cost: i128,
}

impl Venue {
    /// The dealer keeps no complete set, so a trade is of `delta` less some sets, which cost what they are worth. `None` where it has not the cash: what it holds can be worth something at every
    /// outcome without a whole set among it, and that is paid at the end alone.
    fn quote(&self, delta: &[i64]) -> Option<Trade> {
        let raw: Vec<i128> = self.dealer.inventory.iter().zip(delta).map(|(n, d)| i128::from(*n) - i128::from(*d)).collect();
        let sets = -raw.iter().min().unwrap();
        let of = |f: &dyn Fn(i128) -> i128| delta.iter().map(|d| f(i128::from(*d) - sets) as u64).collect::<Vec<_>>();
        let (receive, deliver) = (of(&|d| (-d).max(0)), of(&|d| d.max(0)));
        let net: Vec<i128> = delta.iter().map(|d| i128::from(*d) - sets).collect();
        let d = &self.dealer;
        let next: Vec<u64> = d.inventory.iter().zip(&net).map(|(n, x)| (i128::from(*n) - x) as u64).collect();
        let value = |l: &[u64]| hull_lmsr_value(d.b, &d.states, l).unwrap();
        let takes = value(&next) - value(&d.inventory) - i128::from(dispersion_fee(d.kappa_bps, d.kappa_prime_bps, FEE_BPS_DENOM, &net).unwrap());
        match d.quote_fill(receive, deliver) {
            Ok(fill) => {
                assert!(takes <= d.cash);
                Some(Trade { cost: sets - fill.debit + i128::from(fill.fee), fill, sets })
            }
            Err(e) => {
                assert_eq!((e, takes > d.cash), (ScoringDealerError::Insolvent { cash: d.cash, potential: d.potential().unwrap() }, true));
                None
            }
        }
    }

    /// What it cost, if the dealer has the cash.
    fn trade(&mut self, who: usize, delta: &[i64]) -> Option<i128> {
        let t = self.quote(delta)?;
        self.dealer = self.dealer.apply_fill(&t.fill).unwrap();
        let (cash, held) = &mut self.traders[who];
        // Whoever would owe a leg makes more sets and keeps the others: nobody owes anything.
        let less = held.iter().zip(delta).map(|(n, d)| i128::from(*n) + i128::from(*d)).min().unwrap().min(0);
        held.iter_mut().zip(delta).for_each(|(n, d)| *n = (i128::from(*n) + i128::from(*d) - less) as u64);
        *cash -= t.cost - less;
        self.sets += t.sets - less;
        Some(t.cost)
    }

    /// The sets that were made are what everybody has together, of each leg, and no lamport came from nowhere.
    fn even(&self) {
        for i in 0..self.dealer.inventory.len() {
            let all: i128 = self.traders.iter().map(|t| i128::from(t.1[i])).sum::<i128>() + i128::from(self.dealer.inventory[i]);
            assert_eq!(all, self.sets, "leg {i}");
        }
        assert_eq!(self.traders.iter().map(|t| t.0).sum::<i128>() + self.dealer.cash + self.sets, self.founded);
    }
}

/// The most that whoever buys `delta` for `cost` has for sure, as sets and as legs that are paid in whole atoms.
fn sure(delta: &[i64], cost: i128, outcomes: &[Vec<u64>]) -> i128 {
    let sets = i128::from(-delta.iter().min().unwrap().min(&0));
    let held: Vec<u64> = delta.iter().map(|d| (i128::from(*d) + sets) as u64).collect();
    outcomes.iter().map(|p| worth(&held, p)).min().unwrap() - sets - cost
}

/// A portfolio that somebody would try.
fn portfolio(r: &mut Draw, k: usize, size: i64) -> Vec<i64> {
    let mut d = vec![0i64; k];
    match r.below(5) {
        // One leg, long or short: a corner of what can be held.
        0 => d[r.below(k as u64) as usize] = r.signed(size),
        // Two legs next to each other against the one between them, which is what a curve that is not in the hull is bought by.
        1 => {
            let (n, at) = (r.signed(size), r.below(k as u64) as usize);
            (0..k).for_each(|i| d[i] = match i.abs_diff(at) { 0 => -n, 1 => n, _ => 0 });
        }
        // A sign that changes from leg to leg.
        2 => {
            let n = r.signed(size);
            (0..k).for_each(|i| d[i] = if i % 2 == 0 { n } else { -n });
        }
        // A few atoms, where rounding would show.
        3 => d.iter_mut().for_each(|x| *x = r.signed(3)),
        _ => d.iter_mut().for_each(|x| *x = r.signed(size)),
    }
    d
}

#[test]
fn nobody_gains_for_sure_and_a_dealer_loses_what_it_was_founded_with() {
    let (mut trades, mut unpaid, mut tries, mut nearest, mut worst) = (0u64, 0u64, 0u64, i128::MIN, 0f64);
    rounds("a dealer in a curve", 1_000, |r| {
        let c = Curve::draw(r);
        let (k, outcomes, b) = (c.spec.legs(), c.outcomes(), 1 << r.from(4, 34));
        let most = subsidy_of(b, outcomes.len()).unwrap();
        let (kappa, prime) = (r.below(60), r.below(60));
        let found = |n: i128| ScoringDealerState::founded_with_states(b, n, outcomes.clone(), kappa, prime);
        // One atom less does not found it.
        assert_eq!(found(i128::from(most) - 1), Err(ScoringDealerError::Insolvent { cash: i128::from(most) - 1, potential: -1 }));
        let mut v = Venue { dealer: found(most.into()).unwrap(), founded: most.into(), traders: vec![(0, vec![0; k]); 3], sets: 0 };
        let size = (b as i64).saturating_mul(4).min(1 << 36);

        for _ in 0..12 {
            // Whoever trades for a reason of its own moves the price wherever it likes.
            match v.trade(r.below(2) as usize, &portfolio(r, k, size)) {
                Some(_) => trades += 1,
                None => unpaid += 1,
            }
            v.even();

            // Then others look for something that is worth more than it costs, whatever happens.
            for _ in 0..6 {
                let d = portfolio(r, k, size);
                let Some(t) = v.quote(&d) else { continue };
                tries += 1;
                let gain = sure(&d, t.cost, &outcomes);
                assert!(gain <= 0, "{gain} atoms for nothing by {d:?} at {:?} over {:?}", v.dealer.inventory, c.spec);
                nearest = nearest.max(gain);
            }
            refuses(r, &v, size);
            washes(r, &v, kappa, prime);

            // What it has lost, at every number that there is and beyond, and when nobody could say.
            let (lo, hi) = (c.numbers[0], c.numbers[c.numbers.len() - 1]);
            for p in (lo - 2..=hi + 2).map(|x| c.pays(x)).chain([even(k)]) {
                let lost = v.founded - v.dealer.wealth_at_payoff(&p).unwrap();
                assert!(lost <= most.into(), "lost {lost} of {most}");
                worst = worst.max(lost as f64 / most as f64);
            }
        }
        // There and back costs something or nothing.
        let (d, before) = (portfolio(r, k, size), v.dealer.inventory.clone());
        if let Some(there) = v.trade(2, &d) {
            // What it was paid it has.
            let back = v.trade(2, &d.iter().map(|x| -x).collect::<Vec<_>>()).unwrap();
            assert!(there + back >= 0 && v.dealer.inventory == before);
        }

        // The end: everybody is paid for what they have, rounded down, and what the roundings leave is nobody's. The founder has what the dealer has, and none of that.
        let p = r.one(&outcomes);
        let paid: Vec<i128> = v.traders.iter().map(|t| worth(&t.1, p)).chain([worth(&v.dealer.inventory, p)]).collect();
        let left = v.sets - paid.iter().sum::<i128>();
        assert!((0..paid.len() as i128).contains(&left), "{left} atoms left over");
        assert_eq!(v.dealer.wealth_at_payoff(p).unwrap(), v.dealer.cash + paid[3]);
        let all: i128 = v.traders.iter().zip(&paid).map(|(t, n)| t.0 + n).sum::<i128>() + v.dealer.cash + paid[3] + left;
        assert_eq!(all, v.founded);
    });
    println!("{trades} trades, {unpaid} that the dealer had not the cash for; the best that was sure of {tries} tries was {nearest} atoms; a dealer lost {:.1}% of its founding at most", 100.0 * worst);
}

/// The search finds what is there: a dealer that prices the legs of a curve as if one alone were paid is bought from for less than what the curve pays for sure.
#[test]
fn a_dealer_that_takes_legs_for_cells_is_robbed() {
    let (mut most, mut robbed) = (0, 0);
    rounds("a dealer that is wrong", 200, |r| {
        let c = Curve::draw(r);
        let (k, b) = (c.spec.legs(), 1 << 20);
        let dealer = ScoringDealerState::founded(b, subsidy_of(b, k).unwrap().into(), k, 0, 0).unwrap();
        let mut v = Venue { founded: dealer.cash, dealer, traders: vec![(0, vec![0; k]); 3], sets: 0 };
        let mut best = 0;
        for _ in 0..12 {
            v.trade(0, &portfolio(r, k, 1 << 22));
            for _ in 0..6 {
                let d = portfolio(r, k, 1 << 22);
                best = v.quote(&d).map_or(best, |t| best.max(sure(&d, t.cost, &c.outcomes())));
            }
        }
        // Where one leg alone is paid at every number, it is right.
        assert!(best == 0 || c.spec.degree != 0);
        (most, robbed) = (most.max(best), robbed + u64::from(best > 0));
    });
    println!("{robbed} were robbed, of {most} atoms at most in one trade");
    assert!(robbed > 50 && most > 1 << 16);
}

/// Each way to have more of the dealer than it quotes, and the error it is.
fn refuses(r: &mut Draw, v: &Venue, size: i64) {
    use ScoringDealerError as E;
    let (d, k) = (&v.dealer, v.dealer.inventory.len());
    let Some(Trade { fill, .. }) = v.quote(&portfolio(r, k, size)) else { return };
    let with = |f: &dyn Fn(&mut ScoringDealerFill)| {
        let mut x = fill.clone();
        f(&mut x);
        d.apply_fill(&x)
    };
    let before = hull_lmsr_value(d.b, &d.states, &d.inventory).unwrap();
    // An atom more than it is worth to the dealer.
    assert_eq!(with(&|x| x.debit += 1), Err(E::PotentialDecreased { before, after: before + fill.debit, effective_debit: fill.debit + 1 }));
    if fill.fee != 0 {
        assert_eq!(with(&|x| x.fee -= 1), Err(E::InsufficientFee { got: fill.fee - 1, required: fill.fee }));
        // Nor is the fee taken back out of the price.
        assert_eq!(with(&|x| x.debit += i128::from(x.fee)), Err(E::PotentialDecreased { before, after: before + fill.debit, effective_debit: fill.debit + i128::from(fill.fee) }));
    }
    let i = r.below(k as u64) as usize;
    let available = d.inventory[i] + fill.receive[i];
    assert_eq!(with(&|x| x.deliver[i] = available + 1), Err(E::InsufficientInventory { leg: i, available, deliver: available + 1 }));
    // A set that lies idle.
    assert_eq!(with(&|x| x.receive.iter_mut().for_each(|n| *n += 1)), Err(E::NotNormalized));
    assert_eq!(with(&|x| x.receive.truncate(k - 1)), Err(E::LengthMismatch { expected: k, got: k - 1 }));
    assert_eq!(with(&|x| x.deliver.push(0)), Err(E::LengthMismatch { expected: k, got: k + 1 }));
}

/// A complete set beside a trade changes neither its fee nor its price, but for what the set is worth.
fn washes(r: &mut Draw, v: &Venue, kappa: u64, prime: u64) {
    let (k, sets) = (v.dealer.inventory.len(), r.below(1 << 30));
    let delta: Vec<i128> = (0..k).map(|_| i128::from(r.signed(1 << 30))).collect();
    let fee = |d: &[i128]| dispersion_fee(kappa, prime, FEE_BPS_DENOM, d).unwrap();
    let more: Vec<i128> = delta.iter().map(|d| d + i128::from(sets)).collect();
    let less: Vec<i128> = delta.iter().map(|d| d - i128::from(sets)).collect();
    assert_eq!([fee(&more), fee(&less), fee(&vec![i128::from(sets); k])], [fee(&delta), fee(&delta), 0]);
    let value = |l: &[u64]| hull_lmsr_value(v.dealer.b, &v.dealer.states, l).unwrap();
    let up: Vec<u64> = v.dealer.inventory.iter().map(|n| n + sets).collect();
    assert_eq!(value(&up), value(&v.dealer.inventory) + i128::from(sets));
}

/// The prices that a dealer shows are a mean of what the legs are paid, and one that is none has no certificate. Lean `tooth_deg2_bspline_dutch_book_rejected`.
#[test]
fn a_price_outside_the_hull_has_no_certificate() {
    rounds("certificates of prices", 400, |r| {
        let c = Curve::draw(r);
        let k = c.spec.legs();
        let mut held: Vec<u64> = (0..k).map(|_| r.below(1 << 22)).collect();
        held[r.below(k as u64) as usize] = 0;
        let cert = project_and_certify_hull_prices(&c.spec, 1 << r.from(10, 24), &held, &c.numbers).unwrap();
        assert_eq!(cert.prices_q62.iter().sum::<u64>(), Q62_ONE);
        let pays: BTreeMap<i64, Vec<u64>> = cert.atoms.iter().map(|a| (a.world, c.spec.basis(a.world))).collect();
        let mass = i128::try_from(cert.mass).unwrap();
        // The prices times the mass, so that they are whole.
        let price: Vec<i128> = cert.exact_num.iter().map(|n| i128::try_from(*n).unwrap()).collect();
        let takes = |price: &[i128], atoms: &[HullAtom<i64>]| check_hull_price_cert(|x: &i64, j| pays[x][j] as i128 * mass, price, k, atoms);
        assert!(takes(&price, &cert.atoms));
        let mut other = price.clone();
        let (i, j) = (r.below(k as u64) as usize, r.below(k as u64) as usize);
        other[i] += 1;
        assert!(!takes(&other, &cert.atoms));
        if i != j {
            // Also where they still add up.
            other[j] -= 1;
            assert!(!takes(&other, &cert.atoms));
        }
        let mut none = cert.atoms.clone();
        none[0].weight = 0;
        assert!(!takes(&price, &none) && !takes(&price, &[]));
        let many: Vec<_> = cert.atoms.iter().cycle().take(k + 1).cloned().collect();
        assert!(!takes(&price, &many));

        // The middle leg of a curve of degree 2 at the price of a whole set. Whoever sells it and buys the two others has something at every number and pays nothing.
        let bend = |t: &i64, j: usize| i128::from([(4 - t) * (4 - t), 2 * t * (4 - t), t * t][j]);
        let atoms: Vec<_> = (0..r.from(1, 3)).map(|_| HullAtom { world: r.signed(6), weight: r.from(1, 1 << 40) }).collect();
        assert!(!check_hull_price_cert(bend, &[0, 16, 0], 3, &atoms));
        let gains = |t: &i64| bend(t, 0) - bend(t, 1) + bend(t, 2);
        assert!((-20..20).all(|t| gains(&t) >= 0));
    });
}

// --- A ladder ---

fn ladder(r: &mut Draw, most: u64) -> DarkLadderVault {
    let mut book: Vec<LadderLot> = (0..r.from(1, most)).map(|bin_id| LadderLot { owner: [r.from(1, 4) as u8; 32], bin_id, price: 5 * r.from(1, 12) }).collect();
    book.sort_by_key(|l| l.price);
    let at = r.below(book.len() as u64 + 1) as usize;
    DarkLadderVault::new(book, at).unwrap()
}

/// What each owner would have if all of its lots left now, whatever the order.
fn comes_to(v: &DarkLadderVault) -> BTreeMap<[u8; 32], (u64, u64)> {
    let mut all: BTreeMap<[u8; 32], (u64, u64)> = BTreeMap::new();
    for (i, l) in v.book.iter().enumerate() {
        let x = all.entry(l.owner).or_default();
        if i < v.cursor { x.1 += l.price } else { x.0 += 1 }
    }
    all
}

#[test]
fn a_ladder_owes_what_it_holds_whoever_comes_and_goes() {
    let mut left = 0u64;
    rounds("a ladder", 1_000, |r| {
        use DarkLadderError as E;
        let mut v = ladder(r, 24);
        let (mut base, mut quote) = (i128::from(v.base_x), i128::from(v.quote_y));
        for _ in 0..20 {
            if r.below(3) != 0 {
                // Trades: what comes in is what the lots between ask. There and back is nothing.
                let (from, to) = (v.cursor, r.below(v.book.len() as u64 + 1) as usize);
                let mut other = v.clone();
                let paid = v.move_cursor(to).unwrap();
                // Another way to the same place, over somewhere else.
                let over = r.below(v.book.len() as u64 + 1) as usize;
                assert_eq!(other.move_cursor(over).unwrap() + other.move_cursor(to).unwrap(), paid);
                assert_eq!((&other, comes_to(&other)), (&v, comes_to(&v)), "what lots come to says which way the price went");
                (base, quote) = (base + from as i128 - to as i128, quote + paid);
            } else if !v.book.is_empty() {
                // Somebody leaves, and nobody else has more or less by it, nor by who leaves first.
                let (a, b) = (*r.one(&v.book), *r.one(&v.book));
                let before = comes_to(&v);
                if (a.owner, a.price) != (b.owner, b.price) {
                    let (mut x, mut y) = (v.clone(), v.clone());
                    let ab = [x.tap_out(a.owner, a.price).unwrap(), x.tap_out(b.owner, b.price).unwrap()].map(|t| (t.base_out, t.quote_out));
                    let ba = [y.tap_out(b.owner, b.price).unwrap(), y.tap_out(a.owner, a.price).unwrap()].map(|t| (t.base_out, t.quote_out));
                    assert_eq!((x, ab), (y, [ba[1], ba[0]]));
                }
                let out = v.tap_out(a.owner, a.price).unwrap();
                assert!((out.base_out, out.quote_out) == (1, 0) || (out.base_out, out.quote_out) == (0, a.price));
                (base, quote) = (base - i128::from(out.base_out), quote - i128::from(out.quote_out));
                let after = comes_to(&v);
                for (who, had) in &before {
                    let has = after.get(who).copied().unwrap_or_default();
                    let took = if *who == a.owner { (out.base_out, out.quote_out) } else { (0, 0) };
                    assert_eq!((has.0 + took.0, has.1 + took.1), *had, "owner {who:?}");
                }
                left += 1;
            }
            assert_eq!((i128::from(v.base_x), i128::from(v.quote_y)), (base, quote));
            v.assert_backed().unwrap();

            // The place it is at is the cheapest for so many lots, by a certificate, and no other passes for it.
            let c = v.prefix_optimal_cert(None).unwrap();
            assert!(c.verify(&v.book));
            for other in [
                PrefixOptimalCert { cost: c.cost + 1, ..c },
                PrefixOptimalCert { discount: c.discount + 1, ..c },
                PrefixOptimalCert { cursor: v.book.len() + 1, ..c },
                PrefixOptimalCert { cursor: c.cursor + 1, ..c },
            ] {
                assert!(!other.verify(&v.book), "{other:?} beside {c:?}");
            }
            if c.cursor < v.book.len() {
                assert_eq!(v.prefix_optimal_cert(Some(v.book[c.cursor].price + 1)), Err(E::InvalidCertificate));
            }
        }
        let len = v.book.len();
        assert_eq!(v.move_cursor(len + 1), Err(E::CursorOutOfRange { cursor: len + 1, len }));
        assert_eq!(v.tap_out([9; 32], 5), Err(E::LotNotFound { owner: [9; 32], price: 5 }));
        // One that has a unit less than its lots are moves nothing and pays nobody.
        for take in [|v: &mut DarkLadderVault| v.base_x += 1, |v: &mut DarkLadderVault| v.quote_y += 1] {
            let mut w = v.clone();
            take(&mut w);
            let e = E::UnbackedVault { base_x: w.base_x, cursor: w.cursor, book_len: len, quote_y: w.quote_y, cost: v.quote_y };
            assert_eq!((w.move_cursor(0), w.tap_out([1; 32], 5).map(drop)), (Err(e.clone()), Err(e)));
        }
        if let Some(i) = (1..len).find(|i| v.book[i - 1].price < v.book[*i].price) {
            let mut book = v.book.clone();
            book.swap(i - 1, i);
            assert_eq!(DarkLadderVault::new(book, 0), Err(E::UnsortedBook { index: i, prev: v.book[i].price, next: v.book[i - 1].price }));
        }

        // Clips one after another are one clip, in whatever order they are put together.
        let clip = |r: &mut Draw| { let (lo, more) = (r.signed(50), r.below(60) as i64); ClampBlock::new(r.signed(80), lo, lo + more).unwrap() };
        let (a, b, c, x) = (clip(r), clip(r), clip(r), r.signed(200));
        assert_eq!(a.follow(&b).unwrap().apply(x), b.apply(a.apply(x)));
        assert_eq!(a.follow(&b).unwrap().follow(&c), a.follow(&b.follow(&c).unwrap()));
        assert_eq!(ClampBlock::new(0, 1, 0), Err(E::InvalidClampBounds { lo: 1, hi: 0 }));
    });
    println!("{left} lots left");
}

/// The most that is gained in all when the ladder ends at `k`: from so many sellers and from its lots to as many buyers, or none where that cannot be.
fn gained(v: &DarkLadderVault, k: usize, bids: &[u64], asks: &[u64]) -> Option<i128> {
    let cost = |k: usize| v.book[..k].iter().map(|l| i128::from(l.price)).sum::<i128>();
    let sum = |l: &[u64]| l.iter().map(|p| i128::from(*p)).sum::<i128>();
    // `bids` fall and `asks` rise.
    let sold = 0..=asks.len();
    sold.filter_map(|n| {
        let bought = usize::try_from(n as i64 + k as i64 - v.cursor as i64).ok().filter(|m| *m <= bids.len())?;
        Some(sum(&bids[..bought]) - sum(&asks[..n]) - (cost(k) - cost(v.cursor)))
    }).max()
}

/// A crowd at many prices, all at once: the ladder goes where the most is gained by everybody together.
#[test]
fn a_ladder_meets_a_crowd_where_the_most_is_gained() {
    rounds("a ladder and a crowd", 1_000, |r| {
        let mut v = ladder(r, 12);
        let ticks: Vec<u64> = (1..=8).map(|i| 8 * i).collect();
        let crowd = |r: &mut Draw| ticks.iter().map(|_| if r.below(2) == 0 { 0 } else { r.below(4) }).collect::<Vec<u64>>();
        let (buys, sells) = (crowd(r), crowd(r));
        let each = |l: &[u64]| ticks.iter().zip(l).flat_map(|(p, n)| vec![*p; *n as usize]).collect::<Vec<u64>>();
        let (mut bids, asks) = (each(&buys), each(&sells));
        bids.reverse();
        let before = v.clone();
        let out = v.clear_against_excess_demand_ticks(&buys, &sells, &ticks).unwrap();
        assert_eq!((out.cursor_before, out.cursor_after), (before.cursor, v.cursor));
        assert_eq!(i128::from(v.quote_y) - i128::from(before.quote_y), out.net_quote_into_vault);
        assert!(v.is_backed() && out.cert.verify(&v.book));
        let best = (0..=v.book.len()).filter_map(|k| gained(&before, k, &bids, &asks)).max().unwrap();
        assert_eq!(gained(&before, v.cursor, &bids, &asks), Some(best), "from {} to {} of {:?}, bids {bids:?}, asks {asks:?}", before.cursor, v.cursor, v.book.iter().map(|l| l.price).collect::<Vec<_>>());

        let short = v.clone().clear_against_excess_demand_ticks(&buys[1..], &sells, &ticks);
        let falls: Vec<u64> = ticks.iter().rev().copied().collect();
        assert_eq!([short, v.clone().clear_against_excess_demand_ticks(&buys, &sells, &falls)], [Err(DarkLadderError::InvalidTickCurve), Err(DarkLadderError::InvalidTickCurve)]);
    });
}

// --- Prices that are no whole number ---

/// All ways to share `n` among `k`.
fn shares(n: i64, k: usize) -> Vec<Vec<i64>> {
    if k == 1 {
        return vec![vec![n]];
    }
    (0..=n).flat_map(|x| shares(n - x, k - 1).into_iter().map(move |mut l| { l.push(x); l })).collect()
}

/// Orders on goods and on one good against another, where a set costs `scale`: no allocation gains more than the one found, no prices bound it closer, and the certificate says how far apart the two are.
#[test]
fn prices_between_ticks_close_what_whole_ones_do_not() {
    let (mut whole, mut half, mut apart) = (0u64, 0u64, 0u64);
    rounds("prices that are no whole number", 1_000, |r| {
        let (k, scale) = (r.from(2, 3) as usize, r.from(1, 4));
        let denom = if k == 2 { 2 } else { 6 };
        let orders: Vec<IncidenceOrder> = (0..r.from(1, 5)).map(|_| {
            let a = r.below(k as u64) as usize;
            let leg = match r.below(4) {
                0 | 1 => RootIncidenceLeg::SingleGood(a),
                2 => RootIncidenceLeg::Spread { receive_good: a, deliver_good: (a + r.from(1, k as u64 - 1) as usize) % k },
                _ => RootIncidenceLeg::CompleteSet,
            };
            let least = if matches!(leg, RootIncidenceLeg::Spread { .. }) { -(scale as i64) } else { 0 };
            let mut tiers: Vec<ValuationTier> = (0..r.from(1, 2)).map(|_| ValuationTier { limit_price: least + r.below(2 * scale + 1) as i64, lots: r.from(1, 2) }).collect();
            tiers.sort_by_key(|t| std::cmp::Reverse(t.limit_price));
            IncidenceOrder::concave(leg, if r.below(3) == 0 { OrderSide::Sell } else { OrderSide::Buy }, tiers).unwrap()
        }).collect();

        // Every allocation, with as few sets as it takes.
        let gains = |z: &[u64]| {
            let mut net = vec![0i128; k];
            for (o, z) in orders.iter().zip(z) {
                let n = i128::from(*z) - if o.side == OrderSide::Sell { i128::from(o.total_lots()) } else { 0 };
                net.iter_mut().zip(o.leg.demand_vector(k).unwrap()).for_each(|(x, d)| *x += n * i128::from(d));
            }
            let sets = net.into_iter().max().unwrap().max(0);
            orders.iter().zip(z).map(|(o, z)| o.utility(*z).unwrap()).sum::<i128>() - sets * i128::from(scale)
        };
        let mut most = i128::MIN;
        let mut z = vec![0u64; orders.len()];
        loop {
            most = most.max(gains(&z));
            let Some(i) = (0..z.len()).find(|i| z[*i] < orders[*i].total_lots()) else { break };
            z[..i].fill(0);
            z[i] += 1;
        }
        for d in [1, denom] {
            let c = solve_incidence_clearing(k, scale, &orders, d).unwrap();
            let v = verify_incidence_rat_certificate(&orders, &c).unwrap();
            let least = shares((scale * d) as i64, k).into_iter().map(|num| evaluate_incidence_dual(&orders, &RatPrice::new(num, d).unwrap()).unwrap()).min().unwrap();
            assert_eq!(gains(&c.allocations), most, "an allocation that gains less than another: {orders:?} at {scale}");
            assert_eq!(v.primal_surplus_scaled, most * i128::from(d));
            assert_eq!(v.dual_bound_scaled, least, "prices that others are better than, in parts of {d}: {orders:?} at {scale}");
            assert_eq!(v.duality_gap_scaled, least - most * i128::from(d));
            match (d, v.is_exact_walrasian) {
                (1, true) => whole += 1,
                (1, false) => (),
                (_, true) => half += 1,
                (_, false) => apart += 1,
            }
            // A certificate that says more was gained, or that the prices bound it closer, is none; nor one whose prices are not of a set.
            let with = |f: &dyn Fn(&mut panzk_unimodular_clearing::incidence::IncidenceRatCertificate)| {
                let mut x = c.clone();
                f(&mut x);
                verify_incidence_rat_certificate(&orders, &x)
            };
            assert_eq!(with(&|x| x.primal_surplus_scaled += 1), Err(ClearingError::StrongDualityGap));
            assert_eq!(with(&|x| x.dual_bound_scaled -= 1), Err(ClearingError::StrongDualityGap));
            assert_eq!(with(&|x| x.rat_price.num[0] += 1), Err(ClearingError::VenueFacilityViolation));
            assert_eq!(with(&|x| x.allocations[0] = orders[0].total_lots() + 1), Err(ClearingError::AllocationExceedsCapacity { order_index: 0 }));
            assert_eq!(with(&|x| x.allocations.push(0)), Err(ClearingError::InvalidDimensions));
        }
    });
    println!("whole prices closed {whole}, parts of a tick {half}, and {apart} have none that do, for no whole allocation does");
    assert!(half > whole);
}

// --- A batch, and an account that is stopped ---

const MONEY: Asset = 10;

fn market(r: &mut Draw) -> Market {
    let goods = (0..r.from(1, 4)).map(|i| 20 + i).collect();
    Market {
        money: MONEY,
        goods,
        lot: r.from(1, 7),
        table: (0..=50).collect(),
        shape: OrderShape { price_bits: 6, digit_bits: 2, qty_bits: 10, field: MersenneField { p: (1 << 19) - 1 } },
        facility: (r.below(2) == 0).then(|| VenueSetFacility { set_price: r.below(40) as i64, max_sets: r.below(40) }),
        start: r.below(100),
        open: 100,
        clear: 100,
        committee: [0xcc; 32],
    }
}

/// An account, and what is paid into it and out of it.
struct Desk {
    m: Market,
    s: State,
    port: BTreeMap<Asset, i128>,
    orders: Vec<([u8; 32], Terms, Deposit)>,
}

impl Desk {
    fn moves(&mut self, all: impl IntoIterator<Item = (Asset, i128)>) {
        all.into_iter().for_each(|(a, n)| *self.port.entry(a).or_default() += n);
    }

    /// An order of `owner` that is paid for, asset by asset as a ledger does it.
    fn pays_in(&mut self, r: &mut Draw, now: u64, batch: u64, owner: u8) {
        let last = self.m.goods.len() as u64 - 1;
        let first = r.below(last + 1);
        let t = Ticket { batch, limit: r.from(1, 50), lots: r.from(1, 30), sell: r.below(2) == 0, basket: (first as u8, r.from(first, last) as u8), owner: [owner; 32], salt: r.bytes() };
        let (terms, d) = t.open(&self.m).unwrap();
        let mut name = [0; 32];
        for (only, asset, amount) in ticket::payments(&self.m, &d) {
            name = self.s.pay_in(&self.m, now, d, only).unwrap();
            self.moves([(asset, amount.into())]);
            self.even();
        }
        self.orders.push((name, terms, d));
        assert_eq!(self.s.clone().pay_in(&self.m, now, d, None), Err(ClearingError::DuplicateDeposit));
    }

    /// The account holds what its deposits may take out (Lean `port_is_claims`).
    fn even(&self) {
        let claims = self.s.claims(&self.m);
        for a in self.port.keys().chain(claims.keys()) {
            assert_eq!(self.port.get(a).copied().unwrap_or(0), claims.get(a).map_or(0, |n| *n as i128), "asset {a}");
        }
    }

    fn clears(&mut self, r: &mut Draw, batch: u64) {
        let opened: BTreeMap<_, _> = self.orders.iter().filter(|o| self.s.waits(&o.0, batch)).map(|o| (o.0, o.1)).collect();
        let done = self.s.clear(&self.m, batch, &opened).unwrap();
        let (closes, dead) = self.m.window(batch).unwrap();
        self.no_gap(&done);
        self.refuses(r, &done, (closes, dead));
        let cross = self.s.resolve(&self.m, r.from(closes, dead - 1), &done).unwrap();
        self.moves(cross.into_iter().map(|(a, n)| (a, n.into())));
        self.even();
    }

    /// What the fills are worth is what the prices say, to the atom.
    fn no_gap(&self, x: &Resolution) {
        let orders: Vec<_> = x.listed.iter().map(|l| self.m.order(&l.terms).unwrap()).collect();
        let k = self.m.goods.len();
        let cert = WalrasianCertificate {
            prices: x.prices.clone(),
            lot_allocations: x.listed.iter().map(|l| l.fill).collect(),
            dual_witnesses: orders.iter().map(|o| DualOrderWitness { indirect_utility: o.evaluate_at_prices(&x.prices).unwrap().0 }).collect(),
            venue_minted_sets: x.sets,
            free_disposal: x.left.clone(),
        };
        let v = verify_walrasian_certificate(k, &orders, &vec![0; k], self.m.facility, &cert, false).unwrap();
        // The venue's sets cost it something, which its orders' welfare does not count.
        let sets = i128::from(x.sets) * i128::from(self.m.facility.map_or(0, |f| f.set_price));
        assert_eq!(v.total_primal_welfare, v.lyapunov_dual_potential, "a gap, with {sets} for sets");
        // Whoever claims an atom more for an order is found out.
        if !orders.is_empty() {
            let mut more = cert;
            let expected = more.dual_witnesses[0].indirect_utility;
            more.dual_witnesses[0].indirect_utility += 1;
            let e = verify_walrasian_certificate(k, &orders, &vec![0; k], self.m.facility, &more, false);
            assert_eq!(e, Err(ClearingError::DualWitnessMismatch { order_index: 0, got: expected + 1, expected }));
        }
    }

    /// Resolutions that are not this one, and the account under other terms than its own.
    fn refuses(&self, r: &mut Draw, x: &Resolution, (closes, dead): (u64, u64)) {
        use ClearingError as E;
        let by = |m: &Market, now: u64, f: &dyn Fn(&mut Resolution)| {
            let (mut s, mut x) = (self.s.clone(), x.clone());
            f(&mut x);
            let e = s.resolve(m, now, &x).unwrap_err();
            assert_eq!(s, self.s, "a refusal that changed something");
            e
        };
        let at = |f: &dyn Fn(&mut Resolution)| by(&self.m, closes, f);
        assert_eq!([by(&self.m, closes - 1, &|_| ()), by(&self.m, dead, &|_| ())], [E::OutsideWindow, E::OutsideWindow]);
        assert_eq!(at(&|x| x.prices.truncate(x.left.len() - 1)), E::InvalidDimensions);
        if x.listed.is_empty() {
            return;
        }
        let i = r.below(x.listed.len() as u64) as usize;
        assert_eq!(at(&|x| x.listed[i].fill = x.listed[i].terms.lots + 1), E::AllocationExceedsCapacity { order_index: i });
        assert_eq!(at(&|x| x.listed[i].deposit[0] ^= 1), E::NoSuchDeposit);
        assert_eq!(at(&|x| x.listed.push(x.listed[0])), E::NoSuchDeposit);
        // Another limit than its owner signed for.
        assert_eq!(at(&|x| x.listed[i].terms.limit ^= 1), E::InvalidNoteOpening);
        // Whoever would have the account go on under terms of theirs, a committee, a price for sets or a later end, has none of its deposits.
        let changes: [&dyn Fn(&mut Market); 3] = [&|m| m.committee = [0xee; 32], &|m| m.facility = Some(VenueSetFacility { set_price: 0, max_sets: 1 << 20 }), &|m| m.clear += 1_000_000];
        for change in changes {
            let mut m = self.m.clone();
            change(&mut m);
            assert_eq!(by(&m, closes, &|_| ()), E::InvalidNoteOpening);
        }
    }

    /// `names` leave with what they have.
    fn leaves(&mut self, now: u64, names: &[[u8; 32]]) -> Result<Vec<(Asset, u64)>, ClearingError> {
        let (_, out) = self.s.leave(&self.m, now, names)?;
        self.moves(out.iter().map(|(a, n)| (*a, -i128::from(*n))));
        self.even();
        Ok(out)
    }
}

/// Batches come and go, and somewhere whoever runs the account stops for good. Each owner then takes out what is theirs, in any order and with nobody's help, until there is nothing in it.
#[test]
fn an_account_that_is_stopped_gives_everything_back() {
    let (mut positions, mut stopped, mut atoms) = (0u64, 0u64, 0u128);
    rounds("an account that is stopped", 400, |r| {
        let m = market(r);
        let (batches, stops) = (r.from(1, 4), r.below(5));
        let mut d = Desk { m, s: State::default(), port: BTreeMap::new(), orders: vec![] };
        for b in 0..batches {
            let (closes, _) = d.m.window(b).unwrap();
            for _ in 0..r.below(12) {
                let owner = r.from(1, 5) as u8;
                d.pays_in(r, closes - 1, b, owner);
            }
            if let Some((_, _, late)) = d.orders.last().copied() {
                let late = Deposit { salt: r.bytes(), batch: b, ..late };
                assert_eq!(d.s.pay_in(&d.m, closes, late, None), Err(ClearingError::OutsideWindow));
            }
            if b < stops {
                d.clears(r, b);
            }
        }
        // Before a batch is dead whoever waits in it waits, and nobody takes out two owners' at once.
        let (closes, dead) = d.m.window(batches - 1).unwrap();
        let mut here: Vec<([u8; 32], [u8; 32])> = d.s.entries().map(|(n, e)| (*n, e.deposit.owner)).collect();
        let waits: Vec<[u8; 32]> = d.s.waiting(batches - 1).copied().collect();
        stopped += u64::from(!waits.is_empty());
        for n in &waits {
            assert_eq!(d.leaves(closes, &[*n]), Err(ClearingError::NoExit));
        }
        if let Some(x) = here.iter().find(|x| x.1 != here[0].1) {
            assert_eq!(d.leaves(dead, &[here[0].0, x.0]), Err(ClearingError::NoExit));
        }

        r.shuffle(&mut here);
        for (n, _) in &here {
            let e = d.s.entry(n).unwrap().clone();
            // One that was not filled comes back whole.
            let mut has = match &e.stage {
                Stage::Filled(owed) | Stage::Paying(owed) => owed.clone(),
                Stage::Waiting | Stage::Passed => e.deposit.held(&d.m).unwrap(),
            };
            let mut out = d.leaves(dead, &[*n]).unwrap();
            has.sort_unstable();
            out.sort_unstable();
            assert_eq!(out, has);
            assert_eq!(d.leaves(dead, &[*n]), Err(ClearingError::NoSuchDeposit));
            positions += 1;
            atoms += out.iter().map(|x| u128::from(x.1)).sum::<u128>();
        }
        assert!(d.s.entries().next().is_none() && d.port.values().all(|n| *n == 0), "{:?}", d.port);
    });
    println!("{positions} positions left with {atoms} atoms, none stayed; orders still waited at {stopped} of the stops");
    assert!(stopped != 0);
}

// --- Evidence ---

/// Any other byte, node, root or header than the chain's is refused for what it is.
#[test]
fn evidence_that_was_changed_is_refused() {
    rounds("evidence of a storage word", 300, |r| {
        let mut e = tries::Ethereum::default();
        let words: Vec<([u8; 20], [u8; 32], [u8; 32])> = (0..r.from(1, 12)).map(|_| (r.bytes(), r.bytes(), r.bytes())).collect();
        let number = r.below(1 << 40);
        e.block(number, &words[..r.below(words.len() as u64) as usize]);
        e.block(number + 1, &words);
        // The headers hang together, and one that does not is of another chain.
        let hash = tries::keccak(&e.headers[0]);
        let head = header(&e.headers[0], &hash).unwrap();
        let state = e.states[&(number + 1)];
        assert_eq!((head.number, head.state), (number + 1, state));
        assert_eq!(header(&e.headers[1], &head.parent).unwrap().number, number);
        let mut other = e.headers[0].clone();
        let at = r.below(other.len() as u64) as usize;
        other[at] ^= 1 << r.below(8);
        assert_eq!(header(&other, &hash), Err("untrusted header"));

        let (account, slot, word) = *r.one(&words);
        let proof = e.tries.word(&state, &account, &slot).unwrap();
        let reads = |root: &[u8; 32], p: &[Vec<Vec<u8>>; 2]| storage_word(root, &account, &slot, &p[0], &p[1]);
        assert_eq!(reads(&state, &proof), Ok(word));
        // The state before it is another.
        assert_eq!(reads(&e.states[&number], &proof), Err("trie node hash"));
        let part = r.below(2) as usize;
        let with = |f: &mut dyn FnMut(&mut Vec<Vec<u8>>)| {
            let mut p = proof.clone();
            f(&mut p[part]);
            reads(&state, &p)
        };
        assert_eq!(with(&mut |l| drop(l.pop())), Err("missing trie node"));
        assert_eq!(with(&mut |l| l.push(l[0].clone())), Err("unused trie node"));
        for _ in 0..8 {
            let (n, bit) = (r.next(), r.below(8));
            assert_eq!(with(&mut |l| {
                let i = (n >> 32) as usize % l.len();
                let at = n as u32 as usize % l[i].len();
                l[i][at] ^= 1 << bit;
            }), Err("trie node hash"));
            assert_eq!(with(&mut |l| {
                let i = (n >> 32) as usize % l.len();
                let end = n as u32 as usize % l[i].len();
                l[i].truncate(end);
            }), Err("trie node hash"));
        }
    });
}
