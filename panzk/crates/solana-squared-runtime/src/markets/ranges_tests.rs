// SPDX-License-Identifier: AGPL-3.0-or-later
//! Somebody's own liquidity in the pool of a network: it comes in, others trade through it, and it leaves with its fees.

use panzk_zkvm::solana_squared::fission_clmm::ranges::{Range, Wanted, ticket};
use panzk_zkvm::solana_squared::market_evidence::{Seen, Settled, number};

use super::*;
use crate::outcomes::{Asks, Reads, Watch, rule, sample};

impl Net {
    fn root(&self, percent: u128) -> u128 {
        self.m().clmm.pool.sqrt_price / 100 * percent
    }

    fn mint(&self, u: &User, [lower, upper]: [u128; 2], most: [u64; 2]) -> MarketAct {
        let (e, l) = (self.e(), self.next());
        let q = quote(&self.member, &self.state, &MarketQuote::Range { lower: lower.to_string(), upper: upper.to_string(), lamports: most[0].to_string(), tokens: most[1].to_string(), slack: 100 });
        let liquidity = num(&q.unwrap()["liquidity"]);
        let tx = tx_of(&short(&ticket::mint(&wide(&e.clmm), &Wanted { owner: u.pk(), lower, upper, liquidity }, most, 7)), &[], [u.at(0), e.clmm].into_iter());
        let m = Moves { lamports: -((most[0] + 500) as i64), asset: e.asset, amount: -(most[1] as i64) };
        let d = leg_message(&self.member.inst, &l, tx, u.at(0), &u.pk(), m).unwrap();
        MarketAct::MintRange {
            owner_key: u.at(0), signer_pubkey_hex: u.hex(), lower: lower.to_string(), upper: upper.to_string(), liquidity, lamports: most[0], tokens: most[1], nonce: 7, fee: 500, signature_hex: u.sign(&d),
        }
    }

    fn range(&self, id: u64) -> Range {
        *self.m().clmm.range(id).unwrap()
    }

    fn burn(&self, u: &User, id: u64, liquidity: u64) -> MarketAct {
        let (at, acts) = (wide(&self.e().clmm), self.range(id).acts);
        let tx = tx_of(&short(&ticket::burn(&at, id, acts, liquidity)), &[], std::iter::once(self.e().clmm));
        MarketAct::BurnRange { range: id, liquidity, signature_hex: u.sign(&ticket::burn_signed(&wide(&self.member.inst), &at, &wide(&tx), id, acts, liquidity)) }
    }

    fn take(&self, u: &User, id: u64) -> MarketAct {
        let (e, l, r) = (self.e(), self.next(), self.range(id));
        let at = wide(&e.clmm);
        let tx = tx_of(&short(&ticket::collect(&at, id, r.acts, r.owed)), &[], [e.clmm, u.at(0)].into_iter());
        let leave = ticket::collect_signed(&wide(&self.member.inst), &at, &wide(&tx), id, r.acts, r.owed);
        let to = leg_message(&self.member.inst, &l, tx, u.at(0), &u.pk(), Moves { lamports: r.owed[0] as i64, asset: e.asset, amount: r.owed[1] as i64 }).unwrap();
        MarketAct::CollectRange { owner_key: u.at(0), signer_pubkey_hex: u.hex(), range: id, leave_hex: u.sign(&leave), to_hex: u.sign(&to) }
    }

    /// What a market of claims on the pool's price reads under the ledger's root now, by the receiver's own check, and what the page is told.
    fn prices(&self) -> [u64; 2] {
        let (l, m, inst) = (&self.state.ledger, self.m(), self.member.inst);
        let watch = Watch { from: l.slot, every: 1, count: 1, asks: Asks::Last };
        let asked = rule(Reads::LamportsForToken, &watch, None, self.e().clmm).unwrap();
        let mut settled = Settled::default();
        settled.push(l.slot, l.root()).unwrap();
        // A slot counts once a later one is settled.
        settled.push(l.slot + 1, [1; 4]).unwrap();
        let read = number(&asked, &sample(&asked, l, &|_, x| m.clmm.sides(x)), &inst, &Seen { ledgers: [(inst, settled)].into(), ..Seen::default() }).unwrap();
        let root: u128 = view(&self.member, &self.state)["clmm"]["sqrtPrice"].as_str().unwrap().parse().unwrap();
        [read, ((root >> 32) * (root >> 32) * 1_000_000 >> 64) as u64]
    }
}

/// A market of claims reads the price of the pool, and nothing else that its commitment has: before anybody comes, after a range is made, after a trade
/// through it, and after it is gone with its ticks.
#[test]
fn a_market_of_claims_reads_the_price_that_the_pool_shows() {
    let (mut n, a, b) = two();
    let first = n.prices();
    assert!(first[0] != 0 && first[0] == first[1], "{first:?}");
    let house = n.m().clmm.ranges.len() as u64;
    let act = n.mint(&a, [n.root(98), n.root(102)], [SOL, 230_000_000]);
    n.act(vec![act]);
    assert_eq!(n.prices(), first, "a range moves no price");
    let o = n.order(&b, n.e().clmm, false, SOL, 1, None);
    n.act(vec![o]);
    let then = n.prices();
    assert!(then[0] == then[1] && then[0] > first[0], "{then:?} after {first:?}");
    let act = n.burn(&a, house, n.range(house).liquidity);
    n.act(vec![act]);
    assert_eq!(n.prices(), then);
    let act = n.take(&a, house);
    n.act(vec![act]);
    assert_eq!(n.prices(), then);
}

#[test]
fn somebodys_range_earns_and_leaves() {
    let (mut n, a, b) = two();
    let (clmm, usd) = (n.e().clmm, n.e().asset);
    let had = n.has(&a.at(0), usd);
    let house = n.m().clmm.ranges.len() as u64;

    // Two hundredths of the root about the price, which are thinner than the house's and nearer.
    let most = [SOL, 230_000_000];
    let act = n.mint(&a, [n.root(98), n.root(102)], most);
    let out = n.act(vec![act]);
    assert_eq!(num(&out[0]["range"]), house);
    assert_eq!(n.has(&a.at(0), usd), [had[0] - i128::from(SOL + 500), had[1] - i128::from(most[1])]);
    let r = n.range(house);
    assert!(r.liquidity > 0 && r.owed.iter().zip(most).all(|(o, m)| *o < m), "{r:?}");
    let shown = &view(&n.member, &n.state)["clmm"]["ranges"][house as usize];
    assert_eq!((shown["owner"].as_str().unwrap(), shown["house"].as_bool()), (a.hex().as_str(), Some(false)));

    // Another trades through it, there and back.
    for (sell, amount) in [(false, SOL), (true, 200_000_000)] {
        let o = n.order(&b, clmm, sell, amount, 1, None);
        assert!(num(&n.act(vec![o])[0]["paid"]) != 0);
    }
    let fees = n.m().clmm.earned(&n.range(house)).unwrap();
    let all: u64 = n.m().clmm.ranges.iter().map(|r| n.m().clmm.earned(r).unwrap()).sum();
    assert!(fees != 0 && fees < all && all <= n.m().clmm.pool.reserves.fees);

    // It is its owner's: somebody else's word takes nothing out of it, nor the owner's into somebody else's account.
    let stranger = n.burn(&b, house, 1);
    assert!(n.refused(stranger).contains("did not sign"));
    // Its fees alone, and in the next batch the rest.
    let act = n.burn(&a, house, 0);
    n.act(vec![act]);
    assert_eq!(n.range(house).owed, [r.owed[0] + fees, r.owed[1]]);
    let thief = n.take(&b, house);
    assert!(n.refused(thief).contains("did not sign"));
    let act = n.take(&a, house);
    n.act(vec![act]);
    assert!(n.refused(n.burn(&a, house, 0)).contains("earned nothing"));
    let act = n.burn(&a, house, r.liquidity);
    n.act(vec![act]);
    let act = n.take(&a, house);
    n.act(vec![act]);
    assert!(n.m().clmm.range(house).is_none());
    let now = n.has(&a.at(0), usd);
    // It has back what it put in, moved along the price, and its fees; the trades left the price a little over where it was.
    let worth = |h: [i128; 2]| h[0] + h[1] * 400_000 / 90_000;
    assert!((worth(now) - worth(had)).abs() < i128::from(SOL / 50), "{now:?} of {had:?}");
}

/// What the house began with is a pool like everybody's: its ranges make its ticks, and it can take them out.
#[test]
fn the_first_pool_is_the_houses_ranges() {
    let c = MarketsConfig::standard(7, [400_000_000_000, 90_000_000_000], [1; 32]);
    let s = c.clmm().unwrap();
    let nets: Vec<i64> = s.pool.ticks.iter().map(|t| t.net / 500_000_000_000).collect();
    assert_eq!(nets, [0, 1, 2, 3, -2, -2, -1, -1, 0]);
    assert!(s.ranges.iter().all(|r| r.owner == [1; 32] && r.owed == [0; 2]));
    let is = s.ranges.iter().map(|r| s.worth(r).unwrap()[0]).fold([0; 2], |a, w| [a[0] + w[0], a[1] + w[1]]);
    assert!(s.holds().iter().zip(is).all(|(h, w)| w <= *h && h - w <= 5), "{is:?} of {:?}", s.holds());
}
