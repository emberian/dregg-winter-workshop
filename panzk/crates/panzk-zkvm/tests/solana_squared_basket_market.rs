// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch of orders on baskets of three goods in a ledger of SolanaSquared: owners pay in, a roster lists and opens the orders, a venue
//! brings the sets that are short, and everybody takes out what is theirs (`panzk_zkvm::solana_squared::basket_market`, Lean
//! `PanZk.Zkvm.BasketMarket`). Whatever the roster signs beyond that is refused.
#![cfg(feature = "full")]

use std::cell::RefCell;
use std::collections::BTreeMap;

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::bridge_vault::{Handoff, members_root};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_unimodular_clearing::order::{MersenneField, OrderShape};
use panzk_unimodular_clearing::unimodular::VenueSetFacility;
use panzk_zkvm::sbpf_zk_exec::cpi::{Programs, RENT, Reserved};
use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::basket_market::{
    self as basket, Deposit, Hash, Market, MarketKey, MarketLeg, Move, Paid, Resolution, State as Deposits, Terms,
};
use panzk_zkvm::solana_squared::evidence::{
    Address, Chain, Form, Instruction, Proof, StepChain, Stripped, Verifier, VkDesc, World, handover_tx, home, message, tx_digest,
};
use panzk_zkvm::solana_squared::operator::Certificate;
use panzk_zkvm::solana_squared::shielded_amm::Opening;
use panzk_zkvm::solana_squared::step::{short, tx_of, wide};
use panzk_zkvm::solana_squared::*;

const GOODS: [Asset; 3] = [101, 102, 103];
const LOT: u64 = 5;
const VENUE: u8 = 90;
const MARKET: [u8; 32] = [0x77; 32];
const START: i128 = 1_000;

fn key(i: u8) -> SigningKey {
    SigningKey::from_bytes(&[i; 32])
}

fn addr(i: u8) -> Address {
    key(i).verifying_key().to_bytes()
}

fn roster() -> Handoff {
    let members: Vec<Address> = (200..204).map(addr).collect();
    Handoff {
        instance: [0; 32],
        epoch: 0,
        prev_entry: [0; 32],
        prev_closing_batch: [0; 32],
        members_root: members_root(&HostKeccak256, members.as_flattened()),
        committee_size: 4,
        fault_bound: 1,
        quorum: 3,
    }
}

fn signed_by_members(message: &Digest, who: &[u32]) -> Certificate {
    let signatures = who.iter().map(|i| (*i, key(200 + *i as u8).sign(message).to_bytes())).collect();
    Certificate { members: (200..204).map(addr).collect(), signatures }
}

fn market(goods: &[Asset], facility: Option<VenueSetFacility>) -> MarketKey {
    let shape = OrderShape { price_bits: 8, digit_bits: 2, qty_bits: 8, field: MersenneField { p: MersenneField::BLOCK_P } };
    let m = Market {
        money: NATIVE, goods: goods.to_vec(), lot: LOT, table: (0..=100).collect(), shape, facility, start: 0, open: 10, clear: 10, committee: [0; 32],
    };
    MarketKey::new(m, roster())
}

fn terms(k: &MarketKey, who: u8, basket: (u8, u8), sell: bool, limit: u64, lots: u64) -> Terms {
    let (salt_money, salt_goods) = ([who; 24], [who ^ 1; 24]);
    Terms { market: k.market.id(), batch: 0, pad: 0, limit, lots, sell, basket, holder: [who; 32], owner: addr(who), salt_money, salt_goods }
}

fn deposit(k: &MarketKey, t: &Terms) -> Deposit {
    let (asset, amount) = k.market.collateral(t).unwrap();
    Deposit { batch: 0, asset, amount, owner: t.owner, tag: t.tag(), salt: [9; 24] }
}

struct Net<'a> {
    w: &'a World,
    chain: &'a Chain,
    k: MarketKey,
    s: State,
    deposits: Deposits,
    /// The accounts each transaction names.
    names: RefCell<BTreeMap<Digest, Vec<Key>>>,
    nonce: u64,
}

impl Net<'_> {
    fn at() -> Key {
        solana_key(&MARKET)
    }

    /// A transaction of `payer` with the market and one more account.
    fn tx(&mut self, payer: u8) -> (Vec<u8>, Digest) {
        self.nonce += 1;
        let ix = Instruction { program: SYSTEM, accounts: vec![(MARKET, false, true)], data: Vec::new() };
        let m = message(self.chain, self.nonce, &addr(payer), &[ix]);
        let tx = tx_digest(&m);
        self.names.borrow_mut().insert(tx, vec![Self::at(), solana_key(&addr(payer))]);
        (m, tx)
    }

    /// The leg of a signature key's account that takes what the market gives, and pays what it takes.
    fn other(&self, who: u8, tx: Digest, market: &[Delta]) -> Leg<Proof> {
        let (at, d) = (solana_key(&addr(who)), market.iter().map(|d| Delta { delta: -d.delta, ..*d }).collect::<Vec<_>>());
        let v = self.s.accounts.get(&at).unwrap().unwrap().as_vk().unwrap().clone();
        let leg = |proof| Leg { key: at, commitment: v.commitment, deltas: d.clone(), proof };
        let unsigned = Proof::Signed { desc: VkDesc::Signer(addr(who)), signature: [0; 64] };
        let signature = key(who).sign(&v.states(tx, self.s.slot, &leg(unsigned)).digest()).to_bytes();
        leg(Proof::Signed { desc: VkDesc::Signer(addr(who)), signature })
    }

    fn apply(&mut self, tx: Digest, legs: Vec<Leg<Proof>>) -> Result<(), String> {
        let v = Verifier::new(self.w, self.chain);
        let names = |t: &Digest| self.names.borrow().get(t).cloned();
        let (id, empty) = (self.chain.digest(), [0; 50]);
        let handover = |k: &Key, n: u64, next: &Digest| handover_tx(&id, k, n, next);
        let rules = Rules {
            bridged: &|_| false, asset_of: &|_| None, first: 0, deposits: &[], empty, place: None, names: &names, handover_tx: &handover, home: &home,
        };
        let act = Action::Exec(Exec { tx, writes: vec![], evidence: None, legs, exits: vec![], fee: 0 });
        let next = self.s.apply(&rules, &v, &act).map_err(|e| format!("{e:?}: {}", v.why.borrow().clone().unwrap_or_default()))?;
        self.s = next;
        Ok(())
    }

    /// The market's leg by `action`, with the deposits after it. `None`: the market does not move so.
    fn leg(&self, action: Move) -> Option<(Leg<Proof>, Deposits)> {
        let (after, deltas) = basket::moved(&self.k, &self.deposits, &action, self.s.slot).ok()?;
        let proof = Proof::BasketMarket(Box::new(MarketLeg { key: self.k.clone(), before: self.deposits.clone(), action }));
        Some((Leg { key: Self::at(), commitment: basket::commitment(&after), deltas, proof }, after))
    }

    fn go(&mut self, tx: Digest, other: u8, action: Move) -> Result<(), String> {
        let (leg, after) = self.leg(action).ok_or("no such move")?;
        let legs = vec![self.other(other, tx, &leg.deltas), leg];
        self.apply(tx, legs)?;
        self.deposits = after;
        let port = &self.s.accounts.get(&Self::at()).unwrap().unwrap().as_vk().unwrap().port;
        let claims = self.deposits.claims();
        GOODS.iter().chain([&NATIVE]).for_each(|a| assert_eq!(net(port, *a), claims.get(a).copied().unwrap_or(0) as i128, "asset {a}"));
        Ok(())
    }

    fn pay_in(&mut self, who: u8, d: Deposit) -> Result<(), String> {
        let (message, tx) = self.tx(who);
        let signature = key(who).sign(&basket::pay_in_digest(&self.chain.digest(), &Self::at(), &tx, &[d])).to_bytes();
        self.go(tx, who, Move::PayIn { deposits: vec![d], paid: Paid::Signed { message, signature } })
    }

    fn resolve(&mut self, r: Resolution, who: &[u32]) -> Result<(), String> {
        let (_, tx) = self.tx(VENUE);
        let certificate = signed_by_members(&basket::result_digest(&self.chain.digest(), &Self::at(), &self.k.market, &r), who);
        self.go(tx, VENUE, Move::Resolve { resolution: r, certificate })
    }

    /// `by` signs for the deposit `name`, and `to` takes what it comes to.
    fn leave(&mut self, name: Hash, by: u8, to: u8) -> Result<(), String> {
        let (_, tx) = self.tx(to);
        let signature = key(by).sign(&basket::leave_digest(&self.chain.digest(), &Self::at(), &tx, &[name])).to_bytes();
        self.go(tx, to, Move::Leave { names: vec![name], signature })
    }

    fn holds(&self, who: u8) -> [i128; 4] {
        let port = &self.s.accounts.get(&solana_key(&addr(who))).unwrap().unwrap().as_vk().unwrap().port;
        [NATIVE, GOODS[0], GOODS[1], GOODS[2]].map(|a| net(port, a))
    }
}

/// Lean `witnessOrders`: a pair, single goods bought and sold, and all three; and an order the roster does not list.
const ORDERS: [(u8, (u8, u8), bool, u64, u64); 6] =
    [(1, (0, 1), false, 70, 5), (2, (2, 2), false, 40, 2), (3, (2, 2), true, 25, 1), (4, (0, 2), false, 95, 2), (5, (2, 2), false, 35, 2), (6, (0, 0), false, 90, 1)];

#[test]
fn a_batch_of_baskets_is_cleared_and_paid_out() {
    let mut w = World::default();
    let id = w.add(Chain {
        id: solana_key(&[0x11; 32]),
        assets: Default::default(),
        bridged: Default::default(),
        programs: Programs { deployed: Vec::new(), token: TOKEN, reserved: Reserved::runtime(), rent: RENT },
        profile: BinZkProfile::Everyday80,
    });
    let k = market(&GOODS, Some(VenueSetFacility { set_price: 100, max_sets: 10 }));
    let mut s = State::default();
    let account = |vk: VkDesc, commitment, port| Account::Vk(VkAccount { vk: vk.digest(), floor: None, commitment, port, nonce: 0 });
    for who in (1..=6).chain([VENUE]) {
        let port = GOODS.iter().chain([&NATIVE]).map(|a| (*a, START)).collect();
        s.accounts.put(solana_key(&addr(who)), account(VkDesc::Signer(addr(who)), [who; 50], port)).unwrap();
    }
    let deposits = Deposits::default();
    s.accounts.put(Net::at(), account(VkDesc::BasketMarket(Box::new(k.clone())), basket::commitment(&deposits), vec![])).unwrap();
    let mut n = Net { w: &w, chain: &w.chains[&id], k: k.clone(), s, deposits, names: RefCell::default(), nonce: 0 };

    let all = ORDERS.map(|(who, basket, sell, limit, lots)| terms(&k, who, basket, sell, limit, lots));
    let named = all.map(|t| deposit(&k, &t).commitment(&k.market));
    for (t, o) in all.iter().zip(ORDERS) {
        let d = deposit(&k, t);
        // Whoever makes the batch cannot put its own deposit where the payer's was: the payer did not sign for it.
        let theirs = Deposit { owner: addr(VENUE), ..d };
        let (message, tx) = n.tx(o.0);
        for (deposit, by) in [(theirs, VENUE), (Deposit { tag: [1; 32], ..d }, VENUE)] {
            let signature = key(by).sign(&basket::pay_in_digest(&n.chain.digest(), &Net::at(), &tx, &[deposit])).to_bytes();
            let paid = Paid::Signed { message: message.clone(), signature };
            assert!(n.go(tx, o.0, Move::PayIn { deposits: vec![deposit], paid }).unwrap_err().contains("nobody signed"));
        }
        n.pay_in(o.0, d).unwrap();
    }
    // The same deposit again.
    assert!(n.pay_in(1, deposit(&k, &all[0])).is_err());

    // The roster lists five of the six.
    let opened: BTreeMap<Hash, Terms> = named.into_iter().zip(all).take(5).collect();
    let r = n.deposits.clear(&k.market, 0, &opened).unwrap();
    assert!(n.resolve(r.clone(), &[0, 1, 2]).is_err(), "before the batch closes");
    n.s.slot = 10;
    assert!(n.resolve(r.clone(), &[0, 1]).unwrap_err().contains("nobody signed"));
    // All four members sign a price that is nobody's equilibrium, a fill the buyer does not want, or sets for nothing. The leg says what they
    // would like it to: the receiver works it out again.
    let honest = n.leg(Move::Resolve { resolution: r.clone(), certificate: signed_by_members(&[0; 50], &[]) }).unwrap().0;
    let wrong: [&dyn Fn(&mut Resolution); 4] =
        [&|r| r.prices[0] += 1, &|r| r.listed[0].fill = r.listed[0].fill.wrapping_sub(1), &|r| r.sets += 1, &|r| r.listed.truncate(3)];
    for f in wrong {
        let mut bad = r.clone();
        f(&mut bad);
        let (_, tx) = n.tx(VENUE);
        let certificate = signed_by_members(&basket::result_digest(&n.chain.digest(), &Net::at(), &k.market, &bad), &[0, 1, 2, 3]);
        let action = Move::Resolve { resolution: bad, certificate };
        assert!(n.leg(action.clone()).is_none());
        let proof = Proof::BasketMarket(Box::new(MarketLeg { key: k.clone(), before: n.deposits.clone(), action }));
        let legs = vec![n.other(VENUE, tx, &honest.deltas), Leg { proof, ..honest.clone() }];
        assert!(n.apply(tx, legs).unwrap_err().contains("a market's deposits"));
    }
    n.resolve(r.clone(), &[0, 2, 3]).unwrap();
    assert_eq!(r.sets, 3);
    let sets: i64 = r.prices.iter().sum();
    assert_eq!(sets, 100);
    let out = START - (3 * LOT) as i128;
    assert_eq!(n.holds(VENUE), [START + 300, out, out, out]);

    // Each takes out its own, once. Nobody else's signature does.
    assert!(n.leave(named[0], 2, 2).unwrap_err().contains("nobody signed"));
    for (name, o) in named.iter().zip(ORDERS) {
        n.leave(*name, o.0, o.0).unwrap();
        assert!(n.leave(*name, o.0, o.0).is_err());
    }
    assert!(n.deposits.entries().is_empty());
    let price = |b: (u8, u8)| r.prices[b.0 as usize..=b.1 as usize].iter().sum::<i64>() as i128;
    for (t, o) in all.iter().zip(ORDERS) {
        let fill = r.listed.iter().find(|l| l.terms == *t).map_or(0, |l| l.fill as i128 - if o.2 { o.4 as i128 } else { 0 });
        let mut want = [START; 4];
        want[0] -= fill * price(o.1);
        (o.1.0..=o.1.1).for_each(|g| want[1 + g as usize] += fill * LOT as i128);
        assert_eq!(n.holds(o.0), want, "owner {}", o.0);
    }
    assert_eq!(n.holds(6), [START; 4], "whoever was passed over has its deposit back");
}

/// In a step ledger, with one good: the transaction's digest names the deposits, and the leg moves lamports and the good.
#[test]
fn a_step_ledger_takes_a_market_of_one_good() {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: BinZkProfile::Everyday80, solana: None, floors: None };
    let w = World::default();
    let v = Verifier::of(&w, Form::Step(&of), Stripped::Refuse);
    let k = market(&GOODS[..1], None);
    let named = |d: &Digest| wide(&short(d));
    let (vk, at) = (named(&VkDesc::BasketMarket(Box::new(k.clone())).digest()), solana_key(&MARKET));
    let step = |before: &Deposits, tx: Digest, slot: u64, action: Move| -> Option<Deposits> {
        let (after, deltas) = basket::moved(&k, before, &action, slot).ok()?;
        let st = LegStatement { tx, key: at, nonce: 0, slot, before: named(&basket::commitment(before)), after: named(&basket::commitment(&after)), deltas };
        let leg = |key: &MarketKey| Proof::BasketMarket(Box::new(MarketLeg { key: key.clone(), before: before.clone(), action: action.clone() }));
        // The same leg under another market's key is no proof here.
        assert!(!v.leg(&vk, &st, &leg(&market(&GOODS[1..2], None))));
        v.leg(&vk, &st, &leg(&k)).then_some(after)
    };
    let all = [terms(&k, 1, (0, 0), false, 60, 4), terms(&k, 2, (0, 0), true, 20, 4)];
    let l = all.map(|t| deposit(&k, &t));
    let opening = Opening { exits: vec![], keys: vec![short(&solana_key(&addr(1))), short(&solana_key(&addr(2))), short(&at)] };
    let tx = wide(&tx_of(&basket::pay_in_salt(&at, &l, 7), &opening.exits, opening.keys.iter().copied()));
    let empty = Deposits::default();
    let paid = || Paid::Named { opening: opening.clone(), nonce: 7 };
    // Another owner's name on a deposit is another transaction.
    let theirs = vec![l[0], Deposit { owner: addr(3), ..l[1] }];
    assert!(step(&empty, tx, 9, Move::PayIn { deposits: theirs, paid: paid() }).is_none());
    let s = step(&empty, tx, 9, Move::PayIn { deposits: l.to_vec(), paid: paid() }).unwrap();

    let names = l.map(|d| d.commitment(&k.market));
    let r = s.clear(&k.market, 0, &names.into_iter().zip(all).collect()).unwrap();
    assert_eq!((&r.prices[..], r.sets), (&[20][..], 0));
    let ledger = wide(&of.instance());
    let resolve = |who: &[u32], ledger: &Digest| {
        let certificate = signed_by_members(&basket::result_digest(ledger, &at, &k.market, &r), who);
        Move::Resolve { resolution: r.clone(), certificate }
    };
    assert!(step(&s, [1; 50], 10, resolve(&[0, 1, 2], &[0; 50])).is_none(), "signed for another ledger");
    let s = step(&s, [1; 50], 10, resolve(&[0, 1, 2], &ledger)).unwrap();
    let leave = |i: usize, by: u8, tx: Digest| {
        let signature = key(by).sign(&basket::leave_digest(&ledger, &at, &[2; 50], &names[i..=i])).to_bytes();
        step(&s, tx, 10, Move::Leave { names: vec![names[i]], signature })
    };
    assert!(leave(0, 2, [2; 50]).is_none() && leave(0, 1, [3; 50]).is_none(), "another's signature, and another transaction");
    let s = leave(0, 1, [2; 50]).unwrap();
    assert_eq!(s.claims(), BTreeMap::from([(NATIVE, 80)]));
}
