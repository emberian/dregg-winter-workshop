// SPDX-License-Identifier: AGPL-3.0-or-later
//! A house by itself: its receiver is given legs' statements, and no batch is proved.

use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer, SigningKey};

use super::super::evidence::{Form, Proof, StepChain, Stripped, Verifier, VkDesc, World};
use super::super::fission::{Ask, Filled};
use super::super::{Backend, Delta, solana_key};
use super::*;

const POOL: Address = [0xb0; 32];
const USD: u64 = 7_777;
const SLOT: u64 = 40;
const WARDS: u64 = 2;

fn name(n: u8) -> Name {
    digest50_to_words(&digest50(b"a cell", &[&[n]]))
}

fn holder(n: u8) -> SigningKey {
    SigningKey::from_bytes(&[n; 32])
}

fn account(n: u8) -> Key {
    solana_key(&holder(n).verifying_key().to_bytes())
}

fn turn(cell: Name, caller: u64, tag: u64, seq: u64, operands: Vec<u64>) -> Turn {
    Turn { cell, caller, tag, seq, co: 0, operands, under: None, posted: false }
}

fn buy(amount: u64, least: u64) -> Order {
    order(solana_key(&POOL), USD, Ask { sell: false, amount, least }, 100)
}

fn fill(seq: u64, order: Order) -> Call {
    Call::Fill { cap: name(1), caller: WARDS, seq, order }
}

/// The owner's house with a thousand lamports, whose second member may spend three hundred of them at the pool until slot 50.
fn delegated() -> House {
    let grant = Grant { holder: WARDS, mask: TRADE, offset: 0, cap: 300, expiry: 50 };
    let calls = [
        Call::Join(account(2)),
        Call::Fund { asset: NATIVE, amount: 1_000 },
        Call::Turn(turn(name(0), OWNER, CAP_MINT, 0, mint(&name(0)))),
        Call::Turn(turn(name(1), OWNER, CAP_DERIVE, 0, grant.trades(&name(1), &solana_key(&POOL), NATIVE, &name(0), 0))),
        Call::Vouch { parent: name(0), child: name(1) },
    ];
    let r = House::new(account(1)).run(SLOT, &calls, &[]).unwrap();
    assert_eq!((r.refused.len(), &r.moved[..], r.signers), (0, &[(NATIVE, 1_000)][..], BTreeSet::from([account(1)])));
    r.after
}

fn reasons(r: &Ran) -> Vec<(usize, Reason)> {
    r.refused.iter().map(|(i, x)| (*i, x.reason)).collect()
}

/// `Cap.Why.code`.
const EXPIRED: Reason = Reason::Class(26);
const OUT_OF_SCOPE: Reason = Reason::Class(29);
const OVER_CAP: Reason = Reason::Class(30);
const NOT_VOUCHED: Reason = Reason::Class(31);

#[test]
fn a_trade_stays_inside_its_grant() {
    let h = delegated();
    let ok = h.run(SLOT, &[fill(1, buy(200, 90))], &[95]).unwrap();
    assert_eq!((ok.moved, ok.signers), (vec![(NATIVE, -200), (USD, 95)], BTreeSet::from([account(2)])));
    assert_eq!(ok.after.free, BTreeMap::from([(NATIVE, 800), (USD, 95)]));

    // Each use follows a word of the parent, and the meter keeps what was spent.
    let vouch = Call::Vouch { parent: name(0), child: name(1) };
    let r = ok.after.run(SLOT, &[fill(2, buy(100, 1)), vouch.clone(), fill(2, buy(101, 1)), fill(2, buy(100, 1))], &[40, 40, 40]).unwrap();
    assert_eq!(reasons(&r), [(0, NOT_VOUCHED), (2, OVER_CAP)]);
    assert_eq!(r.after.free, BTreeMap::from([(NATIVE, 700), (USD, 135)]));

    // Nothing is spent by an order the pool did not fill, but the capability was used.
    let r = h.run(SLOT, &[fill(1, buy(200, 90)), fill(2, buy(200, 90))], &[0, 95]).unwrap();
    assert_eq!((reasons(&r), &r.after.free), (vec![(1, NOT_VOUCHED)], &h.free));

    // Late; at another venue; for sale of what it has no grant of; more than the grant; and the owner takes the grant back.
    let elsewhere = Order { pool: solana_key(&[0xb1; 32]), ..buy(200, 90) };
    let sells = Order { ask: Ask { sell: true, amount: 200, least: 1 }, ..buy(0, 0) };
    let late = |slot, o| reasons(&h.run(slot, &[fill(1, o)], &[95]).unwrap());
    assert_eq!(late(51, buy(200, 90)), [(0, EXPIRED)]);
    assert_eq!(late(SLOT, elsewhere), [(0, OUT_OF_SCOPE)]);
    assert_eq!(late(SLOT, sells), [(0, OUT_OF_SCOPE)]);
    assert_eq!(late(SLOT, buy(301, 90)), [(0, OVER_CAP)]);
    let revoke = Call::Turn(turn(name(0), OWNER, CAP_MINT + 3, 1, vec![]));
    let r = ok.after.run(SLOT, &[revoke, vouch, fill(2, buy(1, 1))], &[1]).unwrap();
    assert_eq!(reasons(&r), [(1, Reason::Grant), (2, NOT_VOUCHED)]);

    // A member's own capability is of its own root, and moves nothing of the owner's.
    let own = [
        Call::Turn(turn(name(5), WARDS, CAP_MINT, 0, mint(&name(5)))),
        Call::Fill { cap: name(5), caller: WARDS, seq: 1, order: buy(1, 1) },
    ];
    assert_eq!(reasons(&h.run(SLOT, &own, &[1]).unwrap()), [(1, Reason::Grant)]);
}

/// Refused calls leave the house, move nothing, and are told apart by receipts that whoever has the house makes again.
#[test]
fn a_refused_call_leaves_the_house_and_a_receipt() {
    let h = delegated();
    let calls = [
        Call::Pay { asset: NATIVE, amount: 1_001 },
        Call::Pay { asset: USD, amount: 1 },
        Call::Turn(turn(name(0), OWNER, CAP_MINT, 0, mint(&name(0)))),
        Call::Turn(turn(name(7), OWNER, CAP_MINT, 0, mint(&name(8)))),
        Call::Turn(turn(name(7), OWNER, 99, 0, vec![])),
        Call::Join(account(2)),
    ];
    let r = h.run(SLOT, &calls, &[]).unwrap();
    assert_eq!((&r.after, r.moved.len()), (&h, 0));
    let occupied = Reason::Class(14);
    let why = [Reason::Funds, Reason::Funds, occupied, Reason::Misnamed, Reason::Unnamed, Reason::Member];
    assert_eq!(reasons(&r), why.into_iter().enumerate().collect::<Vec<_>>());
    assert!(r.refused.values().all(|x| (x.commitment, x.caller, x.era) == (h.commitment(), OWNER, SLOT)));
}

/// The operands of an escrow's opening.
fn opening(name: &Name, budget: u64, expiry: u64, payer: u64, payee: u64) -> Vec<u64> {
    let mut p = vec![NATIVE, budget, 5, expiry, payer, payee, 0];
    p.extend([0; 7]);
    p.push(3);
    p.extend(name);
    p
}

/// The operands of a derivation of the use `ops` of the escrow `of`.
fn use_of(name: &Name, holder: u64, root: u64, ops: u64, cap: u64, of: &Name, parent: &Name) -> Vec<u64> {
    [&[holder, ops, 0, cap, 1_000, 2, 3][..], of, name, &[root, 0], parent].concat()
}

/// An escrow of the owner for a payee, who draws it under a capability: a session of many calls in one leg, and the same in a leg each.
#[test]
fn a_session_of_an_escrow_settles_in_one_leg() {
    let (e, own, draw) = (name(10), name(11), name(12));
    let mut calls = vec![
        Call::Join(account(2)),
        Call::Turn(turn(e, OWNER, ESCROW_OPEN, 0, opening(&e, 1_000, 60, OWNER, WARDS))),
        Call::Turn(turn(own, OWNER, CAP_MINT, 0, mint(&own))),
        Call::Turn(turn(draw, OWNER, CAP_DERIVE, 0, use_of(&draw, WARDS, OWNER, 1, 700, &e, &own))),
    ];
    let settle = |i: u64, tick| {
        let t = Turn { under: Some((draw, i)), ..turn(e, WARDS, ESCROW_SETTLE, i, vec![tick]) };
        [Call::Vouch { parent: own, child: draw }, Call::Turn(t)]
    };
    (1..=7).for_each(|i| calls.extend(settle(i, 100 * i)));
    // Past the grant, though not past the escrow; and by nobody's leave.
    calls.extend(settle(8, 701));
    calls.push(Call::Turn(turn(e, WARDS, ESCROW_SETTLE, 8, vec![650])));

    let one = House::new(account(1)).run(SLOT, &calls, &[]).unwrap();
    let moved = net(&one.moved, NATIVE);
    assert_eq!((moved, one.refused.len()), (300, 2));

    let mut h = House::new(account(1));
    let mut sum = 0;
    for c in &calls {
        let r = h.run(SLOT, std::slice::from_ref(c), &[]).unwrap();
        (h, sum) = (r.after, sum + net(&r.moved, NATIVE));
    }
    assert_eq!((h.commitment(), sum), (one.after.commitment(), moved));

    // The payee is gone. The owner takes the rest back alone, when the escrow is over and not before.
    let expire = [Call::Turn(turn(e, OWNER, ESCROW_EXPIRE, 8, vec![]))];
    assert_eq!(h.run(64, &expire, &[]).unwrap().refused.len(), 1);
    let r = h.run(65, &expire, &[]).unwrap();
    assert_eq!((r.moved, r.signers), (vec![(NATIVE, -300)], BTreeSet::from([account(1)])));
}

// --- What a receiver checks ---

struct Ledger {
    w: World,
    of: StepChain,
    key: HouseKey,
}

const HOUSE: Address = [0xd0; 32];

impl Ledger {
    fn new() -> Self {
        let of = StepChain { id: solana_key(&[0xc0; 32]), profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let authors = vec![Author::Signer(holder(3).verifying_key().to_bytes()), Author::Signer(holder(4).verifying_key().to_bytes())];
        Ledger { w: World::default(), of, key: HouseKey { owner: account(1), authors } }
    }

    fn verifier(&self) -> Verifier<'_> {
        Verifier::of(&self.w, Form::Step(&self.of), Stripped::Refuse)
    }

    fn statement(&self, tx: Digest, before: &House, after: &House, moved: &[(Asset, i128)]) -> LegStatement {
        let named = |h: &House| wide(&short(&h.commitment()));
        let mut deltas = vec![Delta { asset: NATIVE, delta: net(moved, NATIVE) as i64 }];
        if moved.iter().any(|m| m.0 == USD) {
            deltas.push(Delta { asset: USD, delta: net(moved, USD) as i64 });
        }
        LegStatement { tx, key: solana_key(&HOUSE), nonce: 3, slot: SLOT, before: named(before), after: named(after), deltas }
    }

    fn vk(&self, d: &VkDesc) -> Digest {
        wide(&short(&d.digest()))
    }

    fn accepts(&self, v: &Verifier<'_>, st: &LegStatement, before: &House, action: Action) -> Result<(), String> {
        let leg = HouseLeg { key: self.key.clone(), before: before.clone(), action };
        if v.leg(&self.vk(&VkDesc::House(self.key.clone())), st, &Proof::House(Box::new(leg))) { Ok(()) } else { Err(v.why.take().unwrap()) }
    }

    /// The posts of `authors`, each of a body.
    fn posts(&self, l: &[(u32, Digest)]) -> Vec<Post> {
        let sign = |&(author, body): &(u32, Digest)| {
            let d = Post::signed(&self.of.instance(), &solana_key(&HOUSE), author, &body);
            Post { author, body, signature: PostSignature::Signer(holder(3 + author as u8).sign(&d).to_bytes()) }
        };
        l.iter().map(sign).collect()
    }
}

/// Posts of two authors, in any order, cut into legs in any way and brought more than once, leave one house; and a posted call is done by
/// whoever brings it.
#[test]
fn posts_need_no_order_and_a_posted_call_needs_nobody() {
    let l = Ledger::new();
    let h = House::new(account(1));
    let (payer, payee) = (AUTHORS, AUTHORS + 1);
    let (e, own, draw) = (name(10), name(11), name(12));
    let posted = |t: Turn| Turn { posted: true, ..t };
    let turns = [
        posted(turn(e, payer, ESCROW_OPEN, 0, opening(&e, 500, 60, payer, payee))),
        posted(turn(own, payer, CAP_MINT, 0, mint(&own))),
        posted(turn(draw, payer, CAP_DERIVE, 0, use_of(&draw, payee, payer, 1, 400, &e, &own))),
        posted(Turn { under: Some((draw, 1)), ..turn(e, payee, ESCROW_SETTLE, 1, vec![150]) }),
    ];
    let posts = l.posts(&turns.iter().map(|t| ((t.caller - AUTHORS) as u32, t.body())).collect::<Vec<_>>());

    let mut ends = BTreeSet::new();
    let runs: [&[&[usize]]; 4] = [&[&[0, 1, 2, 3]], &[&[3], &[2, 1], &[0]], &[&[1, 3, 1], &[0, 2], &[3, 0]], &[&[2], &[2], &[0, 3, 1]]];
    for legs in runs {
        let mut at = h.clone();
        for leg in legs {
            let some: Vec<Post> = leg.iter().map(|i| posts[*i].clone()).collect();
            let after = at.posted(&some);
            let v = l.verifier();
            l.accepts(&v, &l.statement([1; 50], &at, &after, &[]), &at, Action::Posts(some)).unwrap();
            v.orders.settle().unwrap();
            at = after;
        }
        ends.insert(at.commitment());
    }
    assert_eq!(ends.len(), 1);

    // No money comes by a post, and no post by another's hand or for another house.
    let v = l.verifier();
    let after = h.posted(&posts);
    let st = l.statement([1; 50], &h, &after, &[(NATIVE, 1)]);
    assert!(l.accepts(&v, &st, &h, Action::Posts(posts.clone())).unwrap_err().contains("does not move"));
    let mut other = posts.clone();
    other[0].author = 1;
    let st = l.statement([1; 50], &h, &h.posted(&other), &[]);
    assert!(l.accepts(&v, &st, &h, Action::Posts(other)).unwrap_err().contains("did not sign"));
    let mut st = l.statement([1; 50], &h, &after, &[]);
    st.key = solana_key(&[0xd1; 32]);
    assert!(l.accepts(&v, &st, &h, Action::Posts(posts)).unwrap_err().contains("did not sign"));

    // The payer is silent from here on. Whoever has what it posted draws the escrow, and signs nothing.
    let [a, b, c, d] = turns.map(Call::Turn);
    let calls = [a, b, c, Call::Vouch { parent: own, child: draw }, d];
    let r = after.run(SLOT, &calls, &[]).unwrap();
    assert_eq!((r.refused.len(), net(&r.moved, NATIVE), r.signers.len()), (0, 350, 0));
    assert!(h.run(SLOT, &calls, &[]).unwrap_err().contains("not posted"));
}

/// Calls are of the transaction whose salt they are, and on the word of accounts whose legs sign it. An owner whose order for a pool is in
/// somebody else's transaction has a good leg there, and has not called its house.
#[test]
fn an_order_in_a_transaction_is_not_its_owners_word() {
    let l = Ledger::new();
    let before = delegated();
    let calls = vec![Call::Pay { asset: NATIVE, amount: 600 }];
    let owner = holder(1);
    let desc = VkDesc::Signer(owner.verifying_key().to_bytes());
    let touched: Vec<Root> = [account(1), solana_key(&HOUSE)].iter().map(short).collect();
    let tx = wide(&tx_of(&salt(&solana_key(&HOUSE), &calls, 7), &[], touched.iter().copied()));
    let r = before.run(SLOT, &calls, &[]).unwrap();
    let st = l.statement(tx, &before, &r.after, &r.moved);
    let by = |number, touched: &[Root]| Opening::Salt { number, exits: vec![], touched: touched.to_vec() };
    let action = |number| Action::Calls { calls: calls.clone(), paid: vec![], by: by(number, &touched) };
    let theirs = |delta| LegStatement { key: account(1), before: [2; 50], after: [2; 50], deltas: vec![Delta { asset: NATIVE, delta }], ..st.clone() };

    // The owner signs the transaction.
    let v = l.verifier();
    l.accepts(&v, &st, &before, action(7)).unwrap();
    let own = theirs(600);
    let signature = owner.sign(&super::super::step::claims::leg_usage(&l.of.instance(), &l.vk(&desc), &own)).to_bytes();
    assert!(v.leg(&l.vk(&desc), &own, &Proof::Signed { desc: desc.clone(), signature }));
    v.orders.settle().unwrap();

    // It does not, or only an order of its is there.
    let v = l.verifier();
    l.accepts(&v, &st, &before, action(7)).unwrap();
    assert!(v.orders.settle().unwrap_err().contains("does not sign the transaction"));
    let order = Order { fee: 5, ..buy(10, 1) };
    let signature = owner.sign(&order.signed_digest(&l.of.instance(), &short(&account(1)), st.nonce)).to_bytes();
    let filled = Filled { signer: owner.verifying_key().to_bytes(), order, signature, paid: 0 };
    assert!(v.leg(&l.vk(&desc), &theirs(-5), &Proof::Filled(Box::new(filled))));
    assert!(v.orders.settle().unwrap_err().contains("does not sign the transaction"));

    // The calls done twice on one signature.
    let twice: Vec<Root> = [account(1), solana_key(&HOUSE), solana_key(&HOUSE)].iter().map(short).collect();
    let tx = wide(&tx_of(&salt(&solana_key(&HOUSE), &calls, 7), &[], twice.iter().copied()));
    let action2 = Action::Calls { calls: calls.clone(), paid: vec![], by: by(7, &twice) };
    assert!(l.accepts(&l.verifier(), &LegStatement { tx, ..st.clone() }, &before, action2).unwrap_err().contains("two legs"));

    // Other calls than the transaction's.
    assert!(l.accepts(&l.verifier(), &st, &before, action(8)).unwrap_err().contains("another transaction"));
}

/// The bytes a house and its key are committed by, and the programs its cells run.
#[test]
fn a_house_is_of_the_class_lean_emitted() {
    let [step, join] = programs();
    assert_eq!((step.given_words(), join.given_words()), (CELL + ARGS + HEADER, 2 * CELL + 1));
    let l = Ledger::new();
    let mut other = l.key.clone();
    other.authors.swap(0, 1);
    assert_ne!(l.key.digest(), other.digest());
    assert_eq!(VkDesc::House(l.key.clone()).digest(), l.key.digest());
}
