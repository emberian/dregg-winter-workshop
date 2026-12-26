// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::bind::{BindPublic, BindWitness, leaf_salt, root4, settle_nullifier, share_leaf, verify_bind};
use crate::order::MaskedOrderFields;
use crate::slots::{Member, Posted, Slots};

const MONEY: Asset = 10;

/// Lean `twoGoods`: goods 20 and 21 in lots of five atoms, one set from the venue at nine, and a table that is its own price.
fn two_goods() -> Market {
    Market {
        money: MONEY,
        goods: vec![20, 21],
        lot: 5,
        table: (0..=50).collect(),
        shape: OrderShape { price_bits: 6, digit_bits: 2, qty_bits: 10, field: crate::order::MersenneField { p: (1 << 19) - 1 } },
        facility: Some(VenueSetFacility { set_price: 9, max_sets: 1 }),
        start: 0,
        open: 100,
        clear: 100,
        committee: [0xcc; 32],
    }
}

fn terms(m: &Market, who: u8, basket: (u8, u8), sell: bool, limit: u64, lots: u64) -> Terms {
    let (holder, owner) = ([who ^ 0x80; 32], [who; 32]);
    Terms { market: m.id(), batch: 0, pad: 7, limit, lots, sell, basket, holder, owner, salt_money: [who; 24], salt_goods: [who ^ 1; 24] }
}

fn deposit(t: &Terms, (asset, span, amount): (Asset, u8, u64)) -> Deposit {
    Deposit { batch: t.batch, asset, span, amount, owner: t.owner, tag: t.tag(), salt: [t.owner[0] ^ 2; 24] }
}

/// An account, with what it holds counted beside it.
struct Held {
    m: Market,
    s: State,
    port: BTreeMap<Asset, i128>,
}

impl Held {
    fn new(m: Market) -> Self {
        Held { m, s: State::default(), port: BTreeMap::new() }
    }

    fn pay_in(&mut self, now: u64, d: Deposit) -> Hash {
        let mut name = [0; 32];
        // Asset by asset, as a step ledger does.
        for (only, asset, amount) in crate::ticket::payments(&self.m, &d) {
            name = self.s.pay_in(&self.m, now, d, only).unwrap();
            *self.port.entry(asset).or_default() += amount as i128;
            self.even();
        }
        name
    }

    /// A deposit of all its order may cost.
    fn backed(&mut self, t: &Terms) -> Hash {
        self.pay_in(1, deposit(t, self.m.collateral(t).unwrap()))
    }

    fn resolve(&mut self, now: u64, r: &Resolution) -> Result<(), ClearingError> {
        let before = self.s.clone();
        match self.s.resolve(&self.m, now, r) {
            Ok(cross) => cross.iter().for_each(|(a, n)| *self.port.entry(*a).or_default() += *n as i128),
            Err(e) => {
                assert_eq!(self.s, before);
                return Err(e);
            }
        }
        self.even();
        Ok(())
    }

    fn leave(&mut self, now: u64, name: &Hash) -> Result<Vec<(Asset, u64)>, ClearingError> {
        let out = self.s.leave(&self.m, now, &[*name])?.1;
        out.iter().for_each(|(a, n)| *self.port.entry(*a).or_default() -= *n as i128);
        self.even();
        Ok(out)
    }

    /// Lean `port_is_claims`.
    fn even(&self) {
        let claims = self.s.claims(&self.m);
        for a in self.port.keys().chain(claims.keys()) {
            let (port, claim) = (self.port.get(a).copied().unwrap_or(0), claims.get(a).copied().unwrap_or(0));
            assert_eq!(port, claim as i128, "asset {a}");
        }
    }
}

/// Lean `two_goods_run`, number by number.
#[test]
fn a_set_and_two_goods_clear_with_a_venue() {
    let m = two_goods();
    let mut h = Held::new(m.clone());
    let all = [terms(&m, 1, (0, 1), false, 10, 2), terms(&m, 2, (0, 0), true, 3, 1), terms(&m, 3, (1, 1), true, 4, 1)];
    let names = all.map(|t| h.backed(&t));
    // One atom behind an order for a thousand lots.
    let dust = terms(&m, 4, (0, 0), false, 50, 1000);
    let dusty = h.pay_in(1, deposit(&dust, (MONEY, 1, 1)));

    let mut opened: BTreeMap<_, _> = names.into_iter().zip(all).collect();
    let r = h.s.clear(&m, 0, &opened).unwrap();
    assert_eq!((&r.prices[..], r.sets, &r.left[..]), (&[3, 6][..], 1, &[0, 0][..]));
    assert_eq!(h.resolve(99, &r), Err(ClearingError::OutsideWindow));
    assert_eq!(h.resolve(200, &r), Err(ClearingError::OutsideWindow));
    h.resolve(100, &r).unwrap();
    assert_eq!([10, 20, 21].map(|a| h.port[&a]), [12, 10, 10]);
    let owed: Vec<_> = names.iter().map(|n| h.leave(101, n).unwrap()).collect();
    assert_eq!(owed, [vec![(10, 2), (20, 10), (21, 10)], vec![(10, 3)], vec![(10, 6)]]);
    assert_eq!(h.leave(101, &names[0]), Err(ClearingError::NoSuchDeposit));

    // Whoever listed the dust would have had it refused; it leaves as it came.
    assert_eq!(h.leave(101, &dusty).unwrap(), [(MONEY, 1)]);
    assert!(h.s.entries().next().is_none() && h.port.values().all(|n| *n == 0));
    opened.insert(dusty, dust);
    let mut h = Held::new(m.clone());
    all.iter().for_each(|t| {
        h.backed(t);
    });
    h.pay_in(1, deposit(&dust, (MONEY, 1, 1)));
    assert_eq!(h.s.clear(&m, 0, &opened), Err(ClearingError::CollateralMismatch));
}

/// CS-1: a listed deposit that does not hold what its order may cost, whoever signs the list.
#[test]
fn cs1_dust_mints_nothing() {
    let m = two_goods();
    let mut h = Held::new(m.clone());
    let honest = [terms(&m, 1, (0, 0), false, 9, 4), terms(&m, 2, (0, 0), true, 2, 4)];
    let names = honest.map(|t| h.backed(&t));
    let dust = terms(&m, 4, (0, 0), false, 50, 1000);
    let dusty = h.pay_in(1, deposit(&dust, (MONEY, 1, 1)));
    let good = h.s.clear(&m, 0, &names.into_iter().zip(honest).collect()).unwrap();
    for (terms, wrong) in [
        (dust, ClearingError::CollateralMismatch),
        // The terms its one atom would pay for are not its own.
        (Terms { limit: 1, lots: 1, ..dust }, ClearingError::InvalidNoteOpening),
        (Terms { owner: [9; 32], ..dust }, ClearingError::InvalidNoteOpening),
    ] {
        let mut r = good.clone();
        r.listed.push(Listed { deposit: dusty, terms, fill: 0 });
        r.listed.sort_by_key(|l| l.deposit);
        assert_eq!(h.resolve(100, &r), Err(wrong));
    }
    h.resolve(100, &good).unwrap();
    assert_eq!(h.leave(100, &dusty).unwrap(), [(MONEY, 1)]);
}

struct Bound {
    public: BindPublic,
    witness: BindWitness,
    secrets: [Hash; 4],
}

const POINTS: [u32; 4] = [1, 2, 3, 4];

/// The order of `t` for slot `slot` of `holder`, masked and shared among four members.
fn bound(m: &Market, t: &Terms, deposit: Hash, salt: [u8; 24], slot: u32, holder: Hash) -> Bound {
    let f = m.shape.field;
    let mask = MaskedOrderFields::from_order(&m.shape, 1, false, 3).unwrap();
    let (order, pad) = (vec![m.shape.pack_fields(&mask).unwrap(), 77], vec![123, 45]);
    let masked = MaskedOrderFields::from_order(&m.shape, t.limit, t.sell, t.lots).unwrap().minus(&m.shape, &mask).encode(&m.shape).unwrap();
    let secrets: [Hash; 4] = std::array::from_fn(|j| [j as u8 + 70; 32]);
    let salts = secrets.map(|k| leaf_salt(&k, 0, slot));
    let leaves: Vec<Hash> = (0..4)
        .map(|j| share_leaf(0, slot, j as u32 + 1, [&order, &pad].map(|c| f.eval_poly(c, POINTS[j]).unwrap()), &salts[j]))
        .collect();
    // Any two members' shares open the mask.
    let shares = [POINTS[3], POINTS[1]].map(|x| (x, f.eval_poly(&order, x).unwrap()));
    assert_eq!(f.interpolate_at_zero(&shares), Ok(order[0]));
    let (asset, span, amount) = m.collateral(t).unwrap();
    let public =
        BindPublic { batch: 0, slot, holder, masked, basket: t.basket, shift: f.sub(t.pad, pad[0]), deposit, shares: root4(&leaves) };
    Bound { public, witness: BindWitness { asset: m.note_asset(asset, span), amount, terms: *t, salt, order, pad, salts: salts.to_vec() }, secrets }
}

/// CS-2: slots that name another's deposit stand in nobody's way, though they come first and know its opening.
#[test]
fn cs2_a_squatter_displaces_nobody() {
    let m = two_goods();
    let mut h = Held::new(m.clone());
    let traders = [terms(&m, 1, (0, 1), false, 20, 4), terms(&m, 2, (0, 0), true, 2, 4), terms(&m, 3, (1, 1), true, 2, 4)];
    let names = traders.map(|t| h.backed(&t));
    let mut slots = Slots::new(0, 1, POINTS.to_vec()).unwrap();
    let squatter = [0xff; 32];
    let squats = [0, 1].map(|_| slots.reserve(squatter, names[0]));
    let mine: Vec<u32> = traders.iter().zip(names).map(|(t, n)| slots.reserve(t.holder, n)).collect();
    let member = |b: &Bound, j: usize| {
        let f = m.shape.field;
        Member { index: j, shares: [&b.witness.order, &b.witness.pad].map(|c| f.eval_poly(c, POINTS[j]).unwrap()), secret: b.secrets[j] }
    };
    let post = |b: &Bound| Posted { masked: b.public.masked.clone(), basket: b.public.basket, shift: b.public.shift, shares: b.public.shares };
    for slot in squats {
        let b = bound(&m, &traders[0], names[0], [1 ^ 2; 24], slot, squatter);
        assert_eq!(verify_bind(&b.public, &b.witness, &m, 1, &POINTS), Err(ClearingError::SlotHolderMismatch));
        slots.post(&m, slot, post(&b)).unwrap();
        for j in 0..4 {
            assert_eq!(slots.confirm(&m, &h.s, slot, &member(&b, j), &b.witness), Err(ClearingError::SlotHolderMismatch));
        }
    }
    for ((t, name), slot) in traders.iter().zip(names).zip(&mine) {
        let b = bound(&m, t, name, [t.owner[0] ^ 2; 24], *slot, t.holder);
        slots.post(&m, *slot, post(&b)).unwrap();
        assert_eq!(slots.post(&m, *slot, post(&b)), Err(ClearingError::InvalidSlot));
        // Another's shares, or another basket, are not confirmed.
        let wrong = Member { index: 1, ..member(&b, 0) };
        assert_eq!(slots.confirm(&m, &h.s, *slot, &wrong, &b.witness), Err(ClearingError::BindPolynomialInvalid));
        let elsewhere = BindPublic { basket: (1, 1), ..b.public.clone() };
        assert!(t.basket == (1, 1) || verify_bind(&elsewhere, &b.witness, &m, 1, &POINTS) == Err(ClearingError::BindOrderMismatch));
        for j in 0..3 {
            assert!(!slots.live().iter().any(|l| l.0 == *slot));
            slots.confirm(&m, &h.s, *slot, &member(&b, j), &b.witness).unwrap();
        }
    }
    assert_eq!(slots.live(), mine.iter().copied().zip(names).collect::<Vec<_>>());
    // The live slots' orders clear. Sets under nine would be merged, so the goods come to nine together, and none is.
    let of: BTreeMap<_, _> = names.into_iter().zip(traders).collect();
    let opened = slots.live().iter().map(|(_, d)| (*d, of[d])).collect();
    let r = h.s.clear(&m, 0, &opened).unwrap();
    h.resolve(100, &r).unwrap();
    assert_eq!((&r.prices[..], r.sets), (&[2, 7][..], 0));
    names.iter().for_each(|n| {
        h.leave(100, n).unwrap();
    });
    assert!(h.port.values().all(|n| *n == 0));
}

/// CS-3: no result, one that nobody can check, or one that is late, freezes nothing.
#[test]
fn cs3_a_dead_batch_gives_everything_back() {
    let m = two_goods();
    let mut h = Held::new(m.clone());
    let all = [terms(&m, 1, (0, 1), false, 10, 2), terms(&m, 2, (0, 0), true, 3, 1), terms(&m, 3, (1, 1), true, 4, 1)];
    let names = all.map(|t| h.backed(&t));
    let good = h.s.clear(&m, 0, &names.into_iter().zip(all).collect()).unwrap();
    let but = |f: &dyn Fn(&mut Resolution)| {
        let mut r = good.clone();
        f(&mut r);
        r
    };
    let bad = [
        but(&|r| r.prices = vec![]),
        but(&|r| r.left = vec![0; 3]),
        but(&|r| r.prices[0] += 1),
        but(&|r| r.prices = vec![4, 5]),
        but(&|r| r.prices[1] = -6),
        but(&|r| r.sets = 0),
        but(&|r| r.sets = 2),
        but(&|r| r.left[0] = 1),
        but(&|r| r.least.clear()),
        but(&|r| r.listed[0].fill ^= 1),
        but(&|r| r.listed[0].fill = u64::MAX),
        but(&|r| r.listed.swap(0, 1)),
        but(&|r| r.listed[1] = r.listed[0]),
        but(&|r| r.batch = 1),
    ];
    for (i, r) in bad.iter().enumerate() {
        assert!(h.resolve(if r.batch == 1 { 200 } else { 150 }, r).is_err(), "{i}");
    }
    assert_eq!(h.leave(199, &names[0]), Err(ClearingError::NoExit));
    assert!(h.resolve(200, &good).is_err());
    for (n, t) in names.iter().zip(&all) {
        let (asset, _, amount) = m.collateral(t).unwrap();
        assert_eq!(h.leave(200, n).unwrap(), [(asset, amount)]);
    }
    assert!(h.s.entries().next().is_none());
    // One leg takes out one owner's deposits, all or none.
    let two = [terms(&m, 1, (0, 0), false, 3, 1), terms(&m, 1, (1, 1), false, 4, 1), terms(&m, 2, (0, 0), false, 5, 1)].map(|t| h.backed(&t));
    let before = h.s.clone();
    assert_eq!(h.s.leave(&m, 200, &two), Err(ClearingError::NoExit));
    assert_eq!(h.s.leave(&m, 200, &[two[0], two[0]]), Err(ClearingError::NoSuchDeposit));
    assert_eq!(h.s, before);
    assert_eq!(h.s.leave(&m, 200, &two[..2]).unwrap(), ([1; 32], vec![(MONEY, 7)]));
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % n
    }
}

/// Four hundred random batches of up to 32 goods: what the account holds is what its deposits may take out at every step, nobody trades past
/// its limit, and at the end nothing is left.
#[test]
fn random_batches_pay_out_what_they_hold() {
    let mut rng = Rng(5);
    let (mut minted, mut merged, mut traded, mut spread) = (0, 0, 0, 0);
    for round in 0..400u64 {
        let k = [1, 2, 3, 5, 8, 32][rng.below(6) as usize];
        let facility = (rng.below(3) != 0).then(|| VenueSetFacility { set_price: rng.below(30 * k + 1) as i64, max_sets: rng.below(20) });
        let m = Market { goods: (20..20 + k).collect(), facility, ..two_goods() };
        let mut h = Held::new(m.clone());
        let mut opened = BTreeMap::new();
        for who in 0..rng.below(24) as u8 + 1 {
            let (a, b) = (rng.below(k) as u8, rng.below(k) as u8);
            let sell = rng.below(2) == 0;
            let basket = match rng.below(3) {
                0 => (0, k as u8 - 1),
                1 if sell => (a, a),
                _ => (a.min(b), a.max(b)),
            };
            let t = terms(&m, who, basket, sell, rng.below(51), rng.below(40) + 1);
            if !sell && t.limit == 0 {
                continue;
            }
            let name = h.backed(&t);
            // Some are not listed.
            if rng.below(8) != 0 {
                opened.insert(name, t);
            }
        }
        let r = h.s.clear(&m, 0, &opened).unwrap();
        h.resolve(100, &r).unwrap_or_else(|e| panic!("round {round}: {e:?}"));
        (minted, merged) = (minted + (r.sets > 0) as u32, merged + (r.sets < 0) as u32);
        for l in &r.listed {
            let price: i64 = r.prices[l.terms.basket.0 as usize..=l.terms.basket.1 as usize].iter().sum();
            assert!(l.fill == 0 || price <= l.terms.limit as i64);
            assert!(l.fill == l.terms.lots || price >= l.terms.limit as i64);
            traded += (!l.terms.sell && l.fill != 0) as u32;
            spread += (!l.terms.sell && l.fill != 0 && l.terms.basket.0 != l.terms.basket.1) as u32;
        }
        let mut names: Vec<Hash> = h.s.entries().map(|(n, _)| *n).collect();
        while !names.is_empty() {
            let n = names.swap_remove(rng.below(names.len() as u64) as usize);
            h.leave(100, &n).unwrap();
        }
        assert!(h.port.values().all(|n| *n == 0));
    }
    assert!(minted > 20 && merged > 20 && traded > 200 && spread > 50, "{minted} {merged} {traded} {spread}");
}

#[test]
fn windows_and_markets_are_checked() {
    let m = two_goods();
    let t = terms(&m, 1, (0, 1), false, 10, 2);
    let d = deposit(&t, m.collateral(&t).unwrap());
    let mut s = State::default();
    assert_eq!(s.pay_in(&m, 100, d, None), Err(ClearingError::OutsideWindow));
    s.pay_in(&m, 99, d, None).unwrap();
    assert_eq!(s.pay_in(&m, 99, d, None), Err(ClearingError::DuplicateDeposit));
    for bad in [Deposit { asset: 22, ..d }, Deposit { amount: 0, ..d }, Deposit { amount: LIMIT, ..d }] {
        assert_eq!(s.pay_in(&m, 1, bad, None), Err(ClearingError::CollateralMismatch));
    }
    assert!(s.pay_in(&m, 1, Deposit { batch: u64::MAX, ..d }, None).is_err());
    // A seller of two goods pays both in; of goods that are not there, nothing.
    assert_eq!(m.collateral(&terms(&m, 1, (0, 1), true, 10, 2)), Ok((20, 2, 10)));
    assert_eq!(m.collateral(&terms(&m, 1, (0, 2), true, 10, 2)), Err(ClearingError::InvalidBasketRange));
    for bad in [
        Market { goods: vec![], ..m.clone() },
        Market { goods: (20..53).collect(), ..m.clone() },
        Market { goods: vec![20, 20], ..m.clone() },
        Market { goods: vec![20, MONEY], ..m.clone() },
        Market { lot: 0, ..m.clone() },
        Market { lot: LIMIT / 100, ..m.clone() },
        Market { open: 0, ..m.clone() },
        Market { clear: 0, ..m.clone() },
        Market { table: vec![2, 1], ..m.clone() },
        Market { table: vec![], ..m.clone() },
        Market { table: vec![LIMIT / 100], ..m.clone() },
        Market { facility: Some(VenueSetFacility { set_price: -1, max_sets: 1 }), ..m.clone() },
    ] {
        assert_eq!(bad.validate(), Err(ClearingError::InvalidMarketConfig));
        assert_ne!(bad.id(), m.id());
    }
}

/// Lean checks the same strings (`UnimodularPool5Bridge.lean`).
#[test]
fn bytes_are_leans() {
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let t = Terms {
        market: [1; 32], batch: 2, pad: 3, limit: 4, lots: 5, sell: true, basket: (0, 0),
        holder: [6; 32], owner: [7; 32], salt_money: [8; 24], salt_goods: [9; 24],
    };
    let cm = t.note([10; 32], 11, [12; 24]).commitment();
    assert_eq!(hex(&t.tag()), "a26cc0c9fa2ee89d4086259ac796b0e9dc6f39a43584f437438216198dd49aaa");
    assert_eq!(hex(&cm), "88210b8dd0dfbeea8f15be4a01ea74971628526298a6789cc2f2d9acf849c0dd");
    assert_eq!(hex(&settle_nullifier(&cm, &[13; 32])), "feb52edc86882d8ed04ae50ee219cd180d1438d8f3436345ae507fc601f20cc3");
}

/// `cargo test --profile measure -- --ignored --nocapture`.
#[test]
#[ignore = "a measurement"]
fn measure_a_full_batch() {
    use std::time::Instant;
    let mut rng = Rng(9);
    let k = 32;
    let m = Market { goods: (20..20 + k).collect(), facility: Some(VenueSetFacility { set_price: 600, max_sets: 100 }), ..two_goods() };
    let mut h = Held { m: m.clone(), s: State::default(), port: BTreeMap::new() };
    let mut opened = BTreeMap::new();
    for i in 0..4_000u64 {
        let (a, b, sell) = (rng.below(k) as u8, rng.below(k) as u8, i % 2 == 0);
        let mut t = terms(&m, 1, if sell { (a, a) } else { (a.min(b), a.max(b)) }, sell, rng.below(50) + 1, rng.below(40) + 1);
        t.salt_goods[..8].copy_from_slice(&i.to_le_bytes());
        opened.insert(h.s.pay_in(&m, 1, deposit(&t, m.collateral(&t).unwrap()), None).unwrap(), t);
    }
    let t0 = Instant::now();
    let r = h.s.clear(&m, 0, &opened).unwrap();
    let cleared = t0.elapsed();
    let t0 = Instant::now();
    h.s.resolve(&m, 100, &r).unwrap();
    println!("4,000 orders on 32 goods: cleared in {cleared:?}, resolved in {:?}", t0.elapsed());
}

/// Lean `bundle_run`, number by number: two goods sold together, and somebody who wants one of them. There is no venue to take the other.
#[test]
fn a_bundle_meets_a_buyer_of_a_part_of_it() {
    let m = Market { facility: None, ..two_goods() };
    let mut h = Held::new(m.clone());
    let (pair, single) = (terms(&m, 5, (0, 1), true, 7, 2), terms(&m, 6, (0, 0), false, 9, 1));
    assert_eq!((m.collateral(&pair), m.collateral(&single)), (Ok((20, 2, 10)), Ok((MONEY, 1, 9))));
    let names = [pair, single].map(|t| h.backed(&t));
    let r = h.s.clear(&m, 0, &names.into_iter().zip([pair, single]).collect()).unwrap();
    assert_eq!((&r.prices[..], r.sets, &r.left[..]), (&[7, 0][..], 0, &[0, 1][..]));
    // Nobody says that what is left over goes elsewhere, or that there is none.
    for left in [vec![0, 0], vec![0, 2], vec![1, 1]] {
        assert!(h.resolve(100, &Resolution { left, ..r.clone() }).is_err());
    }
    assert!(h.s.clone().resolve(&m, 100, &r).unwrap().is_empty(), "nothing crosses the port");
    h.resolve(100, &r).unwrap();
    assert_eq!(h.leave(100, &names[0]).unwrap(), [(MONEY, 7), (20, 5), (21, 10)]);
    assert_eq!(h.leave(100, &names[1]).unwrap(), [(MONEY, 2), (20, 5)]);
    assert!(h.port.values().all(|n| *n == 0));
}

/// **What a stranger leaves here is in nobody's way** (Lean `room_for_more`). The least orders there are, as many as anybody likes to send, and none ever taken out: whoever brings more has a place in
/// the batch, and what a receiver is shown does not grow by what lies here.
#[test]
fn nobody_shuts_a_market_with_dust() {
    let m = Market { facility: None, ..two_goods() };
    let of = |owner: [u8; 32], batch: u64, sell: bool, limit: u64, lots: u64| {
        let t = Terms { market: m.id(), batch, pad: 7, limit, lots, sell, basket: (0, 0), holder: owner, owner, salt_money: [1; 24], salt_goods: [2; 24] };
        let (asset, span, amount) = m.collateral(&t).unwrap();
        (t, Deposit { batch, asset, span, amount, owner, tag: t.tag(), salt: [3; 24] })
    };
    let who = |n: u32| -> [u8; 32] { std::array::from_fn(|i| n.to_le_bytes().get(i).copied().unwrap_or(0)) };
    // A step of the account as a receiver has it, who is shown a part of the state and has the commitment alone.
    let follows = |before: &State, after: &State, names: &[Hash], step: &dyn Fn(&mut State)| {
        let shown = before.part(names, after).to_bytes();
        let mut part = State::from_bytes(&m, &shown).unwrap();
        assert_eq!(part.committed(), before.committed());
        step(&mut part);
        assert_eq!(part.committed(), after.committed());
        shown.len()
    };
    let (mut s, mut most, mut lies) = (State::default(), 0, 0);
    for batch in 0..6u64 {
        let now = 100 * batch;
        for i in 0..2 * MOST_WAITING as u32 {
            // A lot at the lowest price, of money and of goods in turn.
            let (_, d) = of(who(1 + i + 10_000 * batch as u32), batch, i % 2 == 0, 1, 1);
            s.pay_in(&m, now, d, None).unwrap();
        }
        let (_, dust) = of(who(999_999), batch, false, 1, 1);
        assert_eq!(s.pay_in(&m, now, dust, None), Err(ClearingError::NoRoom));
        let mut opened = BTreeMap::new();
        for (i, sell) in [(0, false), (1, true)] {
            let (t, d) = of(who(5_000_000 + 2 * batch as u32 + i), batch, sell, 2, 3);
            let before = s.clone();
            let name = s.pay_in(&m, now, d, None).unwrap();
            most = most.max(follows(&before, &s, &[name], &|x| drop(x.pay_in(&m, now, d, None).unwrap())));
            assert_eq!(s.waiting(batch).count(), 2 * MOST_WAITING);
            opened.insert(name, t);
        }
        // Whoever made room is over, with all it brought, at once.
        let passed: Vec<Hash> = s.entries().filter(|(_, e)| e.stage == Stage::Passed && e.deposit.batch == batch).map(|(n, _)| *n).collect();
        assert_eq!(passed.len(), 2);
        passed.iter().for_each(|n| assert_eq!(s.clone().leave(&m, now, &[*n]).unwrap().1, s.entry(n).unwrap().deposit.held(&m).unwrap()));
        // The two who meant it trade with each other; the rest is passed over here, and nobody comes for it.
        let (r, before) = (s.clear(&m, batch, &opened).unwrap(), s.clone());
        assert!(r.listed.iter().any(|l| !l.terms.sell && l.fill == 3));
        s.resolve(&m, now + 100, &r).unwrap();
        follows(&before, &s, &[], &|x| drop(x.resolve(&m, now + 100, &r).unwrap()));
        lies = s.entries().count();
        let mine = *opened.keys().next().unwrap();
        let before = s.clone();
        s.leave(&m, now + 100, &[mine]).unwrap();
        assert!(follows(&before, &s, &[mine], &|x| drop(x.leave(&m, now + 100, &[mine]).unwrap())) < 1_500);
    }
    assert!(lies > 3_000 && most < 170 * (2 * MOST_WAITING + 10) + 2_000, "{lies} lie here, and {most} bytes were shown");
    assert_eq!(State::from_bytes(&m, &s.to_bytes()).map(|x| x.committed()), Some(s.committed()));
    // A part does not say of what it does not show that it is not there.
    let lying = *s.entries().next().unwrap().0;
    let mut part = s.part(&[], &s);
    assert_eq!(part.leave(&m, 10_000, &[lying]), Err(ClearingError::Unseen));
}

#[test]
fn whole_and_staged_admissions_preserve_historical_deposits() {
    let m = Market { facility: None, ..two_goods() };
    let bundle = deposit(&terms(&m, 5, (0, 1), true, 7, 2), (20, 2, 10));
    let mut book = State::default();
    for amount in 1..=10_000 {
        book.pay_in(&m, 1, Deposit { amount, ..bundle }, Some(21)).unwrap();
    }
    let key = bundle.commitment(&m);
    let storage = |s: &State| match &s.entry(&key).unwrap().stage {
        Stage::Paying(v) => v.as_ptr(),
        _ => panic!("the pending bundle changed"),
    };
    let original = storage(&book);
    let mut staged = book.clone();
    for amount in 10_001..=10_256 {
        let d = Deposit { amount, ..bundle };
        let fresh = book.pay_in(&m, 1, d, None).unwrap();
        staged.pay_in(&m, 1, d, Some(20)).unwrap();
        assert_eq!(staged.pay_in(&m, 1, d, Some(21)), Ok(fresh));
    }
    assert_eq!(storage(&book), original);
    assert_eq!(book.committed(), staged.committed());
    assert!(book.to_bytes() == staged.to_bytes());
    let before = book.committed();
    assert_eq!(book.pay_in(&m, 1, bundle, Some(20)), Err(ClearingError::NoRoom));
    assert_eq!(book.committed(), before);
    assert_eq!(storage(&book), original);
    assert_eq!(book.entry(&key).unwrap().quote_leave(&m, 1), Ok(BTreeMap::from([(21, 10)])));
}

/// Lean `bundle_enters_in_parts`: a deposit of two goods waits when both are there. Until then it is in no batch, and its owner takes out what came.
#[test]
fn a_bundle_comes_good_by_good() {
    let m = Market { facility: None, ..two_goods() };
    let t = terms(&m, 5, (0, 1), true, 7, 2);
    let d = deposit(&t, m.collateral(&t).unwrap());
    let mut s = State::default();
    let name = s.pay_in(&m, 1, d, Some(21)).unwrap();
    assert_eq!((s.waiting(0).count(), s.entry(&name).unwrap().stage.clone()), (0, Stage::Paying(vec![(21, 10)])));
    assert_eq!(State::from_bytes(&m, &s.to_bytes()), Some(s.clone()));
    assert_eq!(s.pay_in(&m, 1, d, Some(21)), Err(ClearingError::DuplicateDeposit));
    assert_eq!(s.pay_in(&m, 1, d, None), Err(ClearingError::DuplicateDeposit));
    assert_eq!(s.pay_in(&m, 1, d, Some(MONEY)), Err(ClearingError::CollateralMismatch));
    assert_eq!(s.pay_in(&m, 100, d, Some(20)), Err(ClearingError::OutsideWindow));
    assert!(s.clear(&m, 0, &BTreeMap::from([(name, t)])).is_err());
    // It goes back at any time, also when the other good never comes.
    assert_eq!(s.clone().leave(&m, 1, &[name]).unwrap().1, [(21, 10)]);
    assert_eq!(s.pay_in(&m, 1, d, Some(20)), Ok(name));
    assert!(s.waits(&name, 0) && s.leave(&m, 199, &[name]).is_err());
    assert_eq!(s.claims(&m), BTreeMap::from([(20, 10), (21, 10)]));
    // Nobody resolved the batch: it leaves good by good, each once.
    let before = s.clone();
    assert_eq!(s.leave_part(&m, 200, &[name, name], 20), Err(ClearingError::NoSuchDeposit));
    assert_eq!(s, before);
    assert_eq!(s.leave_part(&m, 200, &[name], 20).unwrap().1, 10);
    let mut shown = before.part(&[name], &s);
    assert_eq!(shown.leave_part(&m, 200, &[name], 20), Ok((d.owner, 10)));
    assert_eq!(shown.committed(), s.committed());
    let before = s.clone();
    assert!(s.leave_part(&m, 200, &[name], 20).is_err());
    assert_eq!(s, before);
    assert_eq!(s.leave_part(&m, 200, &[name], 21).unwrap().1, 10);
    assert!(s.entries().next().is_none());
    // A deposit of more goods than the market has, or of money in a row, is none.
    for bad in [Deposit { span: 3, ..d }, Deposit { span: 0, ..d }, Deposit { asset: MONEY, ..d }, Deposit { asset: 9, span: 1, ..d }] {
        assert_eq!(s.pay_in(&m, 1, bad, None), Err(ClearingError::CollateralMismatch));
    }
}

/// Batches at random with bundles on both sides: each clears without a venue, nothing leaves the account when it does, everybody is within its limit, and all
/// that came goes out again.
#[test]
fn any_bundles_clear_without_a_venue() {
    let mut x = 9u64;
    let mut draw = |n: u64| {
        x = x.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (x >> 33) % n
    };
    let (mut back, mut sold) = (0, 0);
    for _ in 0..400 {
        let k = 2 + draw(5);
        let m = Market { facility: None, goods: (20..20 + k).collect(), ..two_goods() };
        let mut h = Held::new(m.clone());
        let mut opened = BTreeMap::new();
        for who in 0..2 + draw(9) {
            let a = draw(k);
            let t = terms(&m, who as u8 + 1, (a as u8, (a + draw(k - a)) as u8), draw(2) == 0, draw(51), 1 + draw(6));
            // An order at no price holds nothing.
            if t.sell || t.limit != 0 {
                opened.insert(h.backed(&t), t);
            }
        }
        let r = h.s.clear(&m, 0, &opened).unwrap();
        let port = h.port.clone();
        h.resolve(100, &r).unwrap();
        assert_eq!(port, h.port);
        for l in &r.listed {
            let (a, b) = (usize::from(l.terms.basket.0), usize::from(l.terms.basket.1));
            let (price, limit) = (r.prices[a..=b].iter().sum::<i64>(), l.terms.limit as i64);
            assert!(l.fill == 0 || price <= limit);
            assert!(l.fill == l.terms.lots || limit <= price);
            sold += u64::from(l.terms.sell && b > a && l.fill < l.terms.lots);
        }
        back += r.left.iter().sum::<u64>();
        opened.keys().for_each(|n| {
            let _ = h.leave(100, n);
        });
        assert!(h.s.entries().next().is_none() && h.port.values().all(|n| *n == 0));
    }
    assert!(sold > 50 && back > 50, "{sold} bundles sold, {back} lots back");
}

fn tiered(m: &Market, who: u8, basket: (u8, u8), sell: bool, tiers: &[(u32, u64)]) -> TieredTerms {
    TieredTerms { market: m.id(), batch: 0, owner: [who; 32], sell, basket, tiers: tiers.to_vec(), salt: [who; 32] }
}

#[test]
fn payouts_require_the_whole_basket_and_a_feasible_fill() {
    let m = two_goods();
    let plain = terms(&m, 1, (0, 1), false, 7, 1);
    let stepped = tiered(&m, 1, (0, 1), false, &[(7, 1)]);
    let both = |fill, prices: &[i64], back: &[u64]| {
        let paid = m.owed(&plain, fill, prices, back);
        assert_eq!(paid, m.owed_tiered(&stepped, fill, prices, back));
        paid
    };
    for n in [0, 1, 3] {
        assert_eq!(both(1, &[3, 4], &vec![0; n]), Err(ClearingError::InvalidDimensions));
        assert_eq!(both(1, &vec![0; n], &[0, 0]), Err(ClearingError::InvalidDimensions));
    }
    assert_eq!(both(2, &[3, 4], &[0, 0]), Err(ClearingError::InvalidDimensions));
    assert_eq!(both(1, &[3, 4], &[0, 0]), Ok(vec![(20, 5), (21, 5)]));
}

fn tiered_deposit(m: &Market, t: &TieredTerms) -> Deposit {
    let (asset, span, amount) = m.collateral_tiered(t).unwrap();
    Deposit { batch: t.batch, asset, span, amount, owner: t.owner, tag: t.tag(), salt: [t.owner[0] ^ 2; 24] }
}

impl Held {
    fn resolve_tiered(&mut self, now: u64, r: &TieredResolution) -> Result<(), ClearingError> {
        let before = self.s.clone();
        match self.s.resolve_tiered(&self.m, now, r) {
            Ok(cross) => cross.iter().for_each(|(a, n)| *self.port.entry(*a).or_default() += *n as i128),
            Err(e) => {
                assert_eq!(self.s, before);
                return Err(e);
            }
        }
        self.even();
        Ok(())
    }
}

/// A buyer who pays 9 for each of two lots and 4 for each of three more, and a seller who keeps two of five lots unless they bring 6.
#[test]
fn an_order_of_two_steps_pays_the_price_and_has_the_rest_of_its_budget_back() {
    let m = Market { facility: None, ..two_goods() };
    let mut h = Held::new(m.clone());
    let buyer = tiered(&m, 1, (0, 0), false, &[(9, 2), (4, 3)]);
    let seller = tiered(&m, 2, (0, 0), true, &[(6, 2), (3, 3)]);
    assert_eq!((m.collateral_tiered(&buyer), m.collateral_tiered(&seller)), (Ok((MONEY, 1, 30)), Ok((20, 1, 25))));
    let names = [&buyer, &seller].map(|t| h.pay_in(1, tiered_deposit(&m, t)));
    let idle = h.pay_in(1, tiered_deposit(&m, &tiered(&m, 3, (1, 1), false, &[(5, 1)])));
    let opened = BTreeMap::from([(names[0], buyer.clone()), (names[1], seller.clone())]);

    // Three lots are offered at 3 and wanted at 4; at 4 the third of them is as good to the buyer as none.
    let r = h.s.clear_tiered(&m, 0, &opened).unwrap();
    let fill = |r: &TieredResolution, n: &Hash| r.listed.iter().find(|l| l.deposit == *n).unwrap().fill;
    assert_eq!((r.prices[0], fill(&r, &names[0]), fill(&r, &names[1])), (4, 3, 2));

    // Refused, and the state as it was: outside the window, other fills, other prices, steps the deposit does not name.
    let but = |f: &dyn Fn(&mut TieredResolution)| {
        let mut r = r.clone();
        f(&mut r);
        r
    };
    assert_eq!(h.resolve_tiered(99, &r), Err(ClearingError::OutsideWindow));
    assert_eq!(h.resolve_tiered(200, &r), Err(ClearingError::OutsideWindow));
    let steps = but(&|r| r.listed.iter_mut().for_each(|l| l.terms.tiers[0].0 += 1));
    assert_eq!(h.resolve_tiered(100, &steps), Err(ClearingError::InvalidNoteOpening));
    for bad in [
        but(&|r| r.listed[0].fill += 1),
        but(&|r| r.prices[0] += 1),
        but(&|r| r.prices.truncate(1)),
        but(&|r| r.listed.swap(0, 1)),
        but(&|r| r.left[0] = 1),
    ] {
        assert!(h.resolve_tiered(100, &bad).is_err());
        assert_ne!(bad.digest(&m.id()), r.digest(&m.id()));
    }
    // That the prices are the least is a proof beside what is signed.
    assert!(h.resolve_tiered(100, &but(&|r| r.least.clear())).is_err());

    // Somebody who is shown a part of the state comes to the same.
    let before = h.s.clone();
    h.resolve_tiered(100, &r).unwrap();
    let mut part = State::from_bytes(&m, &before.part(&[], &h.s).to_bytes()).unwrap();
    part.resolve_tiered(&m, 100, &r).unwrap();
    assert_eq!(part.committed(), h.s.committed());

    assert_eq!(h.leave(100, &names[0]).unwrap(), [(MONEY, 30 - 3 * 4), (20, 15)]);
    assert_eq!(h.leave(100, &names[1]).unwrap(), [(MONEY, 12), (20, 10)]);
    assert_eq!(h.leave(100, &idle).unwrap(), [(MONEY, 5)]);
    assert!(h.s.entries().next().is_none() && h.port.values().all(|n| *n == 0));
}

#[test]
fn steps_that_rise_or_are_too_many_back_nothing() {
    let m = two_goods();
    let of = |tiers: &[(u32, u64)]| m.collateral_tiered(&tiered(&m, 1, (0, 0), false, tiers));
    assert_eq!(of(&[(3, 1), (4, 1)]), Err(ClearingError::NonConcaveValuation));
    assert_eq!(of(&[]), Err(ClearingError::InvalidEncoding));
    assert_eq!(of(&[(3, 0)]), Err(ClearingError::InvalidEncoding));
    assert_eq!(of(&[(51, 1)]), Err(ClearingError::InvalidEncoding));
    assert_eq!(of(&[(3, m.shape.max_quantity()), (2, 1)]), Err(ClearingError::InvalidEncoding));
    let t = tiered(&m, 1, (0, 0), false, &[(9, 2), (4, 3)]);
    let d = tiered_deposit(&m, &t);
    assert_eq!(m.backs_tiered(&d, &t), Ok(()));
    assert_eq!(m.backs_tiered(&Deposit { amount: d.amount - 1, ..d }, &t), Err(ClearingError::CollateralMismatch));
    // The same lots at the same cost in other steps are another order.
    let other = TieredTerms { tiers: vec![(6, 5)], ..t };
    assert_eq!(m.collateral_tiered(&other).unwrap().2, d.amount);
    assert_eq!(m.backs_tiered(&d, &other), Err(ClearingError::InvalidNoteOpening));
}

/// Batches of random schedules: what the account holds is what its deposits may take out at every step, no lot trades past its own limit,
/// and all that came goes out again. A batch of orders of one step has the prices it has as [`Terms`].
#[test]
fn random_schedules_pay_out_what_they_hold() {
    let mut rng = Rng(11);
    let (mut traded, mut split) = (0, 0);
    for round in 0..200u64 {
        let k = 1 + rng.below(5);
        let facility = (rng.below(3) != 0).then(|| VenueSetFacility { set_price: rng.below(30 * k + 1) as i64, max_sets: rng.below(20) });
        let m = Market { goods: (20..20 + k).collect(), facility, ..two_goods() };
        let mut h = Held::new(m.clone());
        let (mut opened, mut plain, mut twin) = (BTreeMap::new(), BTreeMap::new(), State::default());
        let steps = 1 + rng.below(3);
        for who in 0..1 + rng.below(16) as u8 {
            let (a, b, sell) = (rng.below(k) as u8, rng.below(k) as u8, rng.below(2) == 0);
            let mut tiers: Vec<(u32, u64)> = (0..steps).map(|_| (1 + rng.below(50) as u32, 1 + rng.below(12))).collect();
            tiers.sort_by_key(|t| std::cmp::Reverse(t.0));
            let t = tiered(&m, who, (a.min(b), a.max(b)), sell, &tiers);
            if steps == 1 {
                let t = terms(&m, who, t.basket, sell, u64::from(tiers[0].0), tiers[0].1);
                plain.insert(twin.pay_in(&m, 1, deposit(&t, m.collateral(&t).unwrap()), None).unwrap(), t);
            }
            opened.insert(h.pay_in(1, tiered_deposit(&m, &t)), t);
        }
        let r = h.s.clear_tiered(&m, 0, &opened).unwrap();
        if steps == 1 {
            let p = twin.clear(&m, 0, &plain).unwrap();
            assert_eq!(p.prices, r.prices);
        }
        h.resolve_tiered(100, &r).unwrap_or_else(|e| panic!("round {round}: {e:?}"));
        for l in &r.listed {
            let price: i64 = r.prices[l.terms.basket.0 as usize..=l.terms.basket.1 as usize].iter().sum();
            let mut before = 0;
            for &(limit, lots) in &l.terms.tiers {
                assert!(l.fill <= before || price <= i64::from(limit));
                before += lots;
                assert!(l.fill >= before || price >= i64::from(limit));
            }
            traded += u32::from(!l.terms.sell && l.fill != 0);
            split += u32::from(l.fill > l.terms.tiers[0].1 && l.fill < before);
        }
        let names: Vec<Hash> = h.s.entries().map(|(n, _)| *n).collect();
        names.iter().for_each(|n| {
            h.leave(100, n).unwrap();
        });
        assert!(h.s.entries().next().is_none() && h.port.values().all(|n| *n == 0));
    }
    assert!(traded > 100 && split > 50, "{traded} {split}");
}
