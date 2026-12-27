// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::{Delta, solana_key};
use super::family::{defer, improve};
use super::probe::{CONSERVES, EXITS, FEWER, FOLLOWS, FOLLOWS_BACK, GUARDS, ONE_MESSAGE, ROOM, WITHIN};
use super::*;
use crate::agile_verifier::Num;

fn owner() -> SigningKey {
    SigningKey::from_bytes(&[7; 32])
}

fn key_of(k: &SigningKey) -> Cell {
    Cell::from_be_bytes(&k.verifying_key().to_bytes())
}

/// The terms of a wallet that began empty under the chain's verifier.
fn terms_of(store: Store, reward: u64) -> Terms {
    let state = Wallet { balances: [0; 2], ..rich() }.laid(&chain()).unwrap();
    Terms::new(wallet(), vec![NATIVE, 9], store, reward, [3; 50], [0; 50], 0).unwrap().beginning(chain(), &state).unwrap().0
}

fn terms(reward: u64) -> Terms {
    terms_of(Store::Opened, reward)
}

/// An account begins empty, under the verifier and in the state that its address names.
#[test]
fn an_account_begins_as_its_terms_say() {
    let state = |balances| Wallet { balances, ..rich() }.laid(&chain()).unwrap();
    let f = First { terms: terms(0), by: chain(), state: state([0; 2]), admits: vec![1, 2] };
    assert_eq!(f.held().unwrap().commitment(), f.terms.first);
    same_bytes(&f, First::to_bytes, First::from_bytes);
    let bad = backdoors().remove(1).by;
    assert!(First { by: bad, ..f.clone() }.held().unwrap_err().contains("not how the terms say"));
    assert!(First { state: state([1, 0]), ..f.clone() }.held().unwrap_err().contains("begins with something"));
    // In a committed account the key of that first state is the steward, and the address is another.
    let c = First { terms: terms_of(Store::Committed, 0), ..f.clone() };
    assert_eq!((c.held().unwrap().stewards, f.held().unwrap().stewards), (vec![rich().key], vec![]));
    assert_ne!(c.terms.digest(), f.terms.digest());
    assert!(First { terms: Terms { store: Store::Committed, ..f.terms.clone() }, ..f }.held().unwrap_err().contains("not how the terms say"));
    // Without a key there would be nobody to sign for its root.
    let keyless = Identity { ports: vec![(ASSET, Bits::default())], exit: 0, permitted: vec![] };
    let of = |store| Terms::new(keyless.clone(), vec![NATIVE], store, 0, [3; 50], [0; 50], 0).unwrap().beginning(chain(), &state([0; 2]));
    assert!(of(Store::Opened).is_ok());
    assert!(of(Store::Committed).err().unwrap().contains("only its stewards open"));
}

/// `x` is its bytes: none of their beginnings is one, and neither are they with one more.
#[track_caller]
fn same_bytes<T: PartialEq + std::fmt::Debug>(x: &T, to: impl Fn(&T) -> Vec<u8>, of: impl Fn(&[u8]) -> Option<T>) {
    let b = to(x);
    assert_eq!(of(&b).as_ref(), Some(x));
    assert!((0..b.len()).all(|n| of(&b[..n]).is_none()), "a prefix");
    assert_eq!(of(&[&b[..], &[0]].concat()), None);
}

fn rich() -> Wallet {
    Wallet { balances: [1_000, 20], key: key_of(&owner()) }
}

fn held(w: &Wallet, by: Impl) -> (Held, Vec<Cell>) {
    let state = w.laid(&by).unwrap();
    (Held { root: root(&Production, &by.com, &state).unwrap(), by, bounty: 0, inbox: vec![0; 2], stewards: vec![], written: None }, state)
}

fn all() -> [Impl; 3] {
    [chain(), tree(), fold()]
}

const CTX: Cell = Cell([9, 9, 9, 9]);

/// The account after `m`, if the verifier in force takes it in the context [`CTX`].
fn taken_(now: &Held, t: &Terms, state: &[Cell], m: &Move) -> Result<After, String> {
    let a = now.after(t, Some(state), m)?;
    now.takes(m, a.held.root, CTX).map(|()| a)
}

fn why(r: Result<After, String>) -> String {
    r.err().expect("refused")
}

#[test]
fn a_verifier_is_its_bytes() {
    for i in all().into_iter().chain(backdoors().into_iter().map(|b| b.by)) {
        same_bytes(&i, impl_bytes, impl_of);
        assert!(writable(&i));
    }
    for m in [to_tree(), to_chain(), stay()] {
        same_bytes(&m, mig_bytes, mig_of);
    }
    for t in [chain_to_tree(), tree_to_chain()] {
        same_bytes(&t, translation_bytes, translation_of);
    }
    let whole = |mut b: &[u8]| Terms::read(&mut b).filter(|_| b.is_empty());
    let bytes = |t: &Terms| {
        let mut w = vec![];
        t.write(&mut w);
        w
    };
    for store in [Store::Opened, Store::Committed] {
        same_bytes(&terms_of(store, 4), bytes, whole);
    }
    // Nesting is bounded, so that nobody makes a reader run out of stack.
    let deep = [vec![2; 100_000], vec![0; 10]].concat();
    assert_eq!(read_code(&mut &deep[..], DEEPEST), None);
}

/// The ports and the money are the same under each verifier, and through every replacement of one by another.
#[test]
fn the_verifier_changes_and_the_account_does_not() {
    let t = terms(0);
    let (mut w, all) = (rich(), all());
    let (mut now, mut state) = held(&w, all[0].clone());
    for next in [&all[1], &all[2], &all[0], &all[2], &all[1], &all[0]] {
        // The holder pays 30 out and somebody pays 7 in.
        for (inn, out, by) in [([0, 0], [30, 1], Some(owner())), ([7, 0], [0, 0], None)] {
            let (after, m) = w.step(&now.by, inn, out, None, by.as_ref().map(|k| (k, CTX))).unwrap();
            let a = taken_(&now, &t, &state, &m).unwrap();
            assert_eq!(a.gains, [(NATIVE, inn[0] as i128 - out[0] as i128), (9, -(out[1] as i128))]);
            (now, w, state) = (a.held, after, after.laid(&now.by).unwrap());
        }
        let before = readings(&t, &now.by, &state).unwrap();
        let m = w.replace(&now.by, next).unwrap();
        let a = now.after(&t, Some(&state), &m).unwrap();
        assert_eq!((a.gains, a.needs), (vec![], vec![(2, w.key)]), "nothing moves, and the holder signs");
        (now, state) = (a.held, w.laid(next).unwrap());
        assert_eq!(readings(&t, &now.by, &state).unwrap(), before);
        assert_eq!(now.by, *next);
    }
    assert_eq!(w.balances, [1_000 - 6 * 23, 14]);
}

#[test]
fn a_step_outside_the_floor_has_no_proof() {
    let t = terms(0);
    for by in all() {
        let (now, state) = held(&rich(), by.clone());
        // No signature, somebody else's, and the holder's for another amount.
        let (_, unsigned) = rich().step(&by, [0; 2], [5, 0], None, None).unwrap();
        assert!(why(taken_(&now, &t, &state, &unsigned)).contains("does not take"));
        let (_, thief) = rich().step(&by, [0; 2], [5, 0], None, Some((&SigningKey::from_bytes(&[8; 32]), CTX))).unwrap();
        assert!(why(taken_(&now, &t, &state, &thief)).contains("does not take"));
        let (_, one) = rich().step(&by, [0; 2], [1, 0], None, Some((&owner(), CTX))).unwrap();
        let (_, five) = rich().step(&by, [0; 2], [5, 0], None, None).unwrap();
        let (Move::Step { proof: p1, .. }, mut five) = (one, five) else { unreachable!() };
        if let Move::Step { proof, .. } = &mut five {
            proof[0][6..].copy_from_slice(&p1[0][6..]);
        }
        assert!(why(taken_(&now, &t, &state, &five)).contains("does not take"));
        // A root that nobody can open, and a state that is not the one before.
        let (_, mut m) = rich().step(&by, [5, 0], [0; 2], None, None).unwrap();
        assert!(why(now.after(&t, Some(&[Cell::ONE; 3]), &m)).contains("not the state"));
        assert!(why(now.after(&t, None, &m)).contains("without the state"));
        let Move::Step { to, .. } = &mut m else { unreachable!() };
        *to = Lands::Root(Cell::ONE);
        assert!(why(taken_(&now, &t, &state, &m)).contains("a root without its state"));
        let Move::Step { to, .. } = &mut m else { unreachable!() };
        *to = Lands::State(vec![Cell::ONE; 3]);
        assert!(why(taken_(&now, &t, &state, &m)).contains("does not take"));
    }
}

/// A lamport more in one place and less in another must not pass the protocol that adds the equations up.
#[test]
fn the_two_rounds_do_not_mix_the_assets() {
    let (t, by) = (terms(0), fold());
    let (now, state) = held(&rich(), by.clone());
    let to = Wallet { balances: [rich().balances[0] + 1, rich().balances[1] - 1], ..rich() };
    let (_, mut m) = rich().step(&by, [0; 2], [0; 2], None, None).unwrap();
    let Move::Step { to: lands, proof, .. } = &mut m else { unreachable!() };
    (*lands, proof[0]) = (Lands::State(to.laid(&by).unwrap()), rich().message(&to, [Cell::ZERO; 2]));
    assert!(why(taken_(&now, &t, &state, &m)).contains("does not take"));
}

#[test]
fn a_replacement_that_changes_the_money_has_no_proof() {
    let t = terms(0);
    let (now, state) = held(&rich(), chain());
    let more = Wallet { balances: [1_001, 20], ..rich() };
    let mut m = rich().replace(&now.by, &tree()).unwrap();
    let Move::Replace { to, .. } = &mut m else { unreachable!() };
    *to = Lands::State(more.laid(&tree()).unwrap());
    assert!(why(now.after(&t, Some(&state), &m)).contains("change of layout"));
}

/// Whoever offers the improvements here.
const FINDER: [u8; 32] = [0x99; 32];

/// A leg of an improvement pays its finder on L1, and is [`FINDER`]'s.
fn leg(t: &Terms, before: &Held, state: Option<&[Cell]>, action: Move, tx: u8) -> (AgileLeg, LegStatement) {
    leg_for(t, before, state, action, tx, FINDER)
}

fn leg_for(t: &Terms, before: &Held, state: Option<&[Cell]>, action: Move, tx: u8, finder: [u8; 32]) -> (AgileLeg, LegStatement) {
    use super::super::step::claims::key_of;
    use super::super::step::{short, tx_of, wide};
    use dsig_solana_wire::ledger_run::Crossing;
    let a = before.after(t, state, &action).unwrap();
    let (salt, key) = ([u64::from(tx); 4], solana_key(&[3; 32]));
    let id = match &action {
        Move::Improve { next, .. } | Move::Defer { next, .. } => {
            let prize = before.prize(t, next);
            let exits = if prize > 0 { vec![Crossing::value(key_of(&finder), prize)] } else { vec![] };
            wide(&tx_of(&salt, &exits, std::iter::once(short(&key))))
        }
        _ => [tx; 50],
    };
    let action = action.paying(Payee { finder, salt, payout: KernelPayout::Above });
    let deltas = a.gains.iter().map(|(asset, d)| Delta { asset: *asset, delta: *d as i64 }).collect();
    let st = LegStatement { tx: id, key, nonce: 4, slot: 8, before: before.commitment(), after: a.held.commitment(), deltas };
    (AgileLeg { terms: t.clone(), before: before.clone(), state: state.map(<[_]>::to_vec), action }, st)
}

/// Whether the ledger takes the leg, with no certificates at hand.
fn check(l: &AgileLeg, st: &LegStatement) -> Result<(), String> {
    l.check(None, &|d| *d, st, &st.digest())
}

/// The leg signed by these, each at the place it has.
fn signed(l: &AgileLeg, st: &LegStatement, by: &[(u16, &SigningKey)]) -> AgileLeg {
    let sigs = by.iter().map(|(at, k)| (*at, k.sign(&st.digest()).to_bytes())).collect();
    AgileLeg { action: l.action.clone().signed(sigs), ..l.clone() }
}

/// What a leg lacks when everything but its certificates is in order.
const UNCERTIFIED: &str = "no statements about verifiers";

/// A verifier's signature is over the context, and the context is the ledger's leg with its transaction.
#[test]
fn a_payment_goes_to_whom_its_holder_named() {
    let t = terms(0);
    for by in all() {
        let (now, state) = held(&rich(), by.clone());
        let step = |h| rich().step(&by, [0; 2], [30, 0], None, h).unwrap().1;
        let (l, st) = leg(&t, &now, Some(&state), step(None), 1);
        assert!(check(&l, &st).unwrap_err().contains("does not take"));
        let l = AgileLeg { action: step(Some((&owner(), context(&st.digest())))), ..l };
        check(&l, &st).unwrap();
        same_bytes(&l, AgileLeg::to_bytes, AgileLeg::from_bytes);
        // The same step and signature in a transaction that pays somebody else, and once more when the state is back.
        for other in [LegStatement { tx: [2; 50], ..st.clone() }, LegStatement { nonce: 5, ..st.clone() }] {
            assert!(check(&l, &other).unwrap_err().contains("does not take"));
        }
        let mut lie = st.clone();
        lie.deltas[0].delta += 1;
        assert!(check(&l, &lie).unwrap_err().contains("does not move"));
        // What comes in needs nobody.
        let (l, st) = leg(&t, &now, Some(&state), rich().step(&by, [9, 0], [0; 2], None, None).unwrap().1, 1);
        check(&l, &st).unwrap();
        // A replacement has its holder's signature, and then lacks only its certificates.
        let (l, st) = leg(&t, &now, Some(&state), rich().replace(&by, &fold()).unwrap(), 1);
        assert!(check(&l, &st).unwrap_err().contains("holder of the key at port 2"));
        assert!(check(&signed(&l, &st, &[(2, &SigningKey::from_bytes(&[8; 32]))]), &st).unwrap_err().contains("holder of the key at port 2"));
        let l = signed(&l, &st, &[(2, &owner())]);
        same_bytes(&l, AgileLeg::to_bytes, AgileLeg::from_bytes);
        assert_eq!(check(&l, &st).unwrap_err(), UNCERTIFIED);
    }
}

/* ------------------------------------------ who puts a verifier in force, and for what ------------------------------------------ */

const REWARD: u64 = 100;

/// The rich wallet under `by`, in an account that pays for fewer steps and has a bounty.
fn rewarded(by: Impl) -> (Terms, Held, Vec<Cell>) {
    let (h, state) = held(&rich(), by);
    (terms(REWARD), Held { bounty: 1_000_000, ..h }, state)
}

/// The tree's verifier, which also asks for the factors of a product of two primes.
fn asks_for_factors() -> ([u64; 2], Impl) {
    let [p, q] = [18_446_744_073_709_551_557_u64, 18_446_744_073_709_551_533];
    ([p, q], locked(&Num::from(p).checked_mul(&Num::from(q)).unwrap().cell().unwrap()))
}

/// Whatever the reward, the bounty and the steps: the certificates of a replacement do not say that anybody can take a step of the new verifier.
#[test]
fn a_replacement_that_nobody_signs_is_refused() {
    let (_, lock) = asks_for_factors();
    for (from, to) in [(chain(), tree()), (fold(), tree()), (fold(), lock.clone()), (tree(), chain())] {
        let (t, now, state) = rewarded(from.clone());
        let (l, st) = leg(&t, &now, Some(&state), rich().replace(&from, &to).unwrap(), 1);
        assert!(check(&l, &st).unwrap_err().contains("holder of the key at port 2"));
        // With the holder it is taken as far as the certificates, and pays nothing.
        assert_eq!(check(&signed(&l, &st, &[(2, &owner())]), &st).unwrap_err(), UNCERTIFIED);
        let a = now.after(&t, Some(&state), &l.action).unwrap();
        assert_eq!((a.gains, a.held.bounty), (vec![], now.bounty));
        // A leg that takes the prize for it is not what the account does.
        let prize = LegStatement { deltas: vec![Delta { asset: NATIVE, delta: -1 }], ..st };
        assert!(check(&l, &prize).unwrap_err().contains("does not move"));
    }
    // An account with no key has nobody to sign.
    let keyless = Identity { ports: vec![(ASSET, Bits::default()), (ASSET, Bits::default())], exit: 0, permitted: vec![] };
    let state = rich().laid(&chain()).unwrap();
    let t = Terms { identity: keyless, ..terms(REWARD) };
    assert!(why(held(&rich(), chain()).0.after(&t, Some(&state), &rich().replace(&chain(), &tree()).unwrap())).contains("nobody to sign"));
}

/// It takes fewer steps than the two rounds, the chain with some useless work takes more than it, and Lean admits it.
#[test]
fn a_verifier_that_asks_for_what_its_author_knows_is_no_improvement() {
    let ([p, q], lock) = asks_for_factors();
    assert!(steps(&lock.code) < steps(&fold().code));
    let as_ = |next: &Impl, by| Move::Improve { next: Box::new(next.clone()), by: Box::new(by), admits: vec![], same: vec![], to: Payee::default() };
    let (t, now, state) = rewarded(fold());
    assert!(why(now.after(&t, Some(&state), &as_(&lock, chain_to_tree()))).contains("of one message"));

    // From a verifier of one message the ledger comes to the statement, and the probe shows why it does not hold of these programs.
    let Code::Assert(f) = chain().code else { unreachable!() };
    let idle = (0..8).fold(f, |f, _| Fm::And(Box::new(f), Box::new(Fm::Eq(Tm::Lit(Bits::default()), Tm::Lit(Bits::default())))));
    let slow = Impl { code: Code::Assert(idle), ..chain() };
    let bad = |by: &Translation| improvement(&t, &slow, &lock, by).into_iter().filter(|o| o.holds == Some(false)).map(|o| o.name).collect::<Vec<_>>();
    assert_eq!(bad(&chain_to_tree()), [FOLLOWS]);
    assert_eq!(improvement(&t, &slow, &tree(), &chain_to_tree()).iter().filter(|o| o.holds == Some(false)).count(), 0);
    let (_, now, state) = rewarded(slow.clone());
    let (l, st) = leg(&t, &now, Some(&state), as_(&lock, chain_to_tree()), 1);
    assert_eq!(check(&l, &st).unwrap_err(), UNCERTIFIED);
    // Programs with the factors in them do make its proofs, and then everybody has the factors.
    let mut told = chain_to_tree();
    told.there.wit.extend([p, q].map(|n| Tm::Lit(Bits::of(&Cell::from(n - 2)))));
    assert_eq!(bad(&told), Vec::<&str>::new());
}

/// What the improver earns is the steps saved; and the ledger finds the state itself.
#[test]
fn an_improvement_is_paid_for_and_needs_no_holder() {
    let s = all().map(|i| steps(&i.code));
    println!("steps: chain {}, tree {}, two rounds {}", s[0], s[1], s[2]);
    assert!(s[1] < s[0] && s[1] < s[2]);
    let (t, now, state) = rewarded(chain());
    let m = improve(&chain(), &tree()).unwrap();
    let a = now.after(&t, Some(&state), &m).unwrap();
    let prize = REWARD * (s[0] - s[1]) as u64;
    assert_eq!((a.gains, a.needs, a.held.bounty), (vec![(NATIVE, -(prize as i128))], vec![], 1_000_000 - prize));
    assert_eq!((a.state, a.held.root), (rich().laid(&tree()), held(&rich(), tree()).0.root));
    let (l, st) = leg(&t, &now, Some(&state), m.clone(), 1);
    same_bytes(&l, AgileLeg::to_bytes, AgileLeg::from_bytes);
    assert_eq!(check(&l, &st).unwrap_err(), UNCERTIFIED);
    // A bounty that does not reach pays what it has.
    let poor = Held { bounty: 7, ..now.clone() }.after(&t, Some(&state), &m).unwrap();
    assert_eq!((poor.gains, poor.held.bounty), (vec![(NATIVE, -7)], 0));

    // Without a reward there is none; nor for a verifier of as many steps, or for one that has its work elsewhere.
    assert!(why(now.after(&terms(0), Some(&state), &m)).contains("no reward"));
    let to = |next: Impl| Move::Improve { next: Box::new(next), by: Box::new(chain_to_tree()), admits: vec![], same: vec![], to: Payee::default() };
    assert!(why(now.after(&t, Some(&state), &to(chain()))).contains("fewer steps"));
    let hidden = (0..20).fold(Fm::Tt, |f, _| Fm::And(Box::new(f), Box::new(Fm::Tt)));
    assert!(why(now.after(&t, Some(&state), &to(Impl { inv: hidden, ..tree() }))).contains("fewer steps"));
    // Nor of the two rounds, though the tree takes fewer steps.
    let (t, two, s2) = rewarded(fold());
    assert!(why(two.after(&t, Some(&s2), &to(tree()))).contains("of one message"));
}

/// Another program than the certified one is another statement, and a state that is not the account's is none.
#[test]
fn an_improvement_is_from_the_state_there_is() {
    let (t, now, state) = rewarded(chain());
    let m = improve(&chain(), &tree()).unwrap();
    for shown in [None, Some(vec![Cell::ONE; 3]), Wallet { balances: [1_001, 20], ..rich() }.laid(&chain()), rich().laid(&tree())] {
        assert!(why(now.after(&t, shown.as_deref(), &m)).contains("the state that the root opens to"));
    }
    // The balances the other way round. The ledger computes another root than the certified programs have, and there is no certificate of these.
    let Move::Improve { next, mut by, .. } = m else { unreachable!() };
    by.there.to.swap(1, 2);
    let bad = improvement(&t, &chain(), &tree(), &by).into_iter().filter(|o| o.holds == Some(false)).map(|o| o.name).collect::<Vec<_>>();
    assert_eq!(bad, [FOLLOWS]);
    let m = Move::Improve { next, by, admits: vec![], same: vec![], to: Payee::default() };
    assert_ne!(now.after(&t, Some(&state), &m).unwrap().held.root, held(&rich(), tree()).0.root);
}

/// The statement is about numbers. These verifiers do what the tree's does, in Lean, and here take nothing or not everything.
#[test]
fn a_verifier_that_the_machine_has_no_room_for_is_not_put_in_force() {
    let big = || Box::new(Tm::Lit(Bits([vec![false; 1023], vec![true]].concat())));
    let word = || Box::new(Tm::Rd(Box::new(Tm::Lit(Bits::of(&Cell::from(5)))), Box::new(Tm::Lit(Bits::default()))));
    let square = |t: Box<Tm>| Box::new(Tm::Mul(t.clone(), t));
    let Code::Assert(f) = tree().code else { unreachable!() };
    for t in [square(big()), square(square(square(word())))] {
        let next = Impl { code: Code::Assert(Fm::And(Box::new(f.clone()), Box::new(Fm::Eq((*t).clone(), *t)))), ..tree() };
        // Under a verifier with as much idle work, so that the steps are not what refuses it.
        let idle = (0..40).fold(f.clone(), |f, _| Fm::And(Box::new(f), Box::new(Fm::Eq(Tm::Lit(Bits::default()), Tm::Lit(Bits::default())))));
        let slow = Impl { code: Code::Assert(idle), ..tree() };
        let (t, now, state) = rewarded(slow.clone());
        let m = Move::Improve { next: Box::new(next.clone()), by: Box::new(chain_to_tree()), admits: vec![], same: vec![], to: Payee::default() };
        assert!(why(now.after(&t, Some(&state), &m)).contains("no room"));
        assert!(why(now.after(&t, Some(&state), &rich().replace(&slow, &next).unwrap())).contains("no room"));
        let empty = Wallet { balances: [0; 2], ..rich() }.laid(&next).unwrap();
        assert!(terms(0).beginning(next.clone(), &empty).err().unwrap().contains("no room"));
        assert!(obligations(&t, &next).iter().any(|o| o.name == ROOM && o.holds == Some(false)));
    }
    // A translator whose message is no word for some states.
    let (t, now, state) = rewarded(chain());
    let Move::Improve { next, mut by, .. } = improve(&chain(), &tree()).unwrap() else { unreachable!() };
    by.there.wit.push(Tm::Add(word(), word()));
    assert!(why(now.after(&t, Some(&state), &Move::Improve { next, by, admits: vec![], same: vec![], to: Payee::default() })).contains("no room"));
}

/// Whoever had a proof for the verifier in force has one for the next, by the programs in the move and the same holder's signature.
#[test]
fn the_programs_of_an_improvement_make_its_proofs() {
    let t = terms(REWARD);
    let k = owner();
    let sign = |_: usize, d: &Cell| Some(sign_words(&k, d));
    for (was, is) in [(chain(), tree()), (tree(), chain())] {
        let Some(Move::Improve { by, .. }) = improve(&was, &is) else { unreachable!() };
        let (now, state) = held(&rich(), was.clone());
        let (then, _) = held(&rich(), is.clone());
        let made = |way: &Way, m: &Move, sign: &dyn Fn(usize, &Cell) -> Option<[Cell; 2]>| {
            let (s, m) = translated(&t, way, [&was, &is], &state, m, CTX, sign)?;
            taken_(&then, &t, &s, &m).map(|a| (a, m))
        };
        let new = Cell::from_be_bytes(&SigningKey::from_bytes(&[9; 32]).verifying_key().to_bytes());
        for (inn, out, key, holder) in [([7, 1], [0, 0], None, None), ([0, 0], [30, 20], None, Some((&k, CTX))), ([4, 0], [0, 1], Some(new), Some((&k, CTX)))] {
            let (after, m) = rich().step(&was, inn, out, key, holder).unwrap();
            let old = taken_(&now, &t, &state, &m).unwrap();
            let (a, m) = made(&by.there, &m, &sign).unwrap();
            assert_eq!((a.state, &a.gains), (after.laid(&is), &old.gains));
            // It is the step that the wallet makes for the verifier by itself.
            let own = rich().step(&is, inn, out, key, Some((&k, CTX))).unwrap().1;
            assert_eq!(m, own);
        }
        // The programs do not sign: with the signature of the step before, or none, a payment has no proof.
        let (_, m) = rich().step(&was, [0, 0], [30, 10], None, Some((&k, CTX))).unwrap();
        let Move::Step { proof, .. } = &m else { unreachable!() };
        let stale = [proof[0][6], proof[0][7]];
        let (none, old) = (|_: usize, _: &Cell| None, |_: usize, _: &Cell| Some(stale));
        let without: [&dyn Fn(usize, &Cell) -> Option<[Cell; 2]>; 2] = [&none, &old];
        for sign in without {
            assert!(made(&by.there, &m, sign).err().unwrap().contains("does not take"));
        }
        // One word elsewhere, in any of the three, and some step has none.
        for (l, i) in (0..3).flat_map(|l| (0..3).map(move |i| (l, i))) {
            let mut way = by.there.clone();
            [&mut way.to, &mut way.nxt, &mut way.wit][l][i] = Tm::Lit(Bits::default());
            assert!(made(&way, &m, &sign).is_err(), "program {l}, word {i}");
        }
        let other = Translation { there: by.back.clone(), back: by.there.clone() };
        let bad = improvement(&t, &was, &is, &other).into_iter().filter(|o| o.holds == Some(false)).map(|o| o.name).collect::<Vec<_>>();
        assert!(bad.contains(&FOLLOWS) && bad.contains(&FOLLOWS_BACK), "{bad:?}");
    }
    let rounds = improvement(&t, &chain(), &fold(), &chain_to_tree());
    assert_eq!(rounds.into_iter().filter(|o| o.holds == Some(false)).map(|o| o.name).collect::<Vec<_>>(), [FEWER, ONE_MESSAGE]);
}

/* ------------------------------------------ an account whose state is not public ------------------------------------------ */

/// A step of the wallet `w` as a committed account has it, whose stewards after it are `stewards`.
fn private(w: &Wallet, t: &Terms, by: &Impl, inn: [u64; 2], out: [u64; 2], key: Option<Cell>, stewards: &[Cell], ctx: Option<Cell>) -> (Wallet, Move) {
    let k = owner();
    let (next, m) = w.step(by, inn, out, key, ctx.map(|c| (&k, c))).unwrap();
    (next, m.stored(t, by, stewards).unwrap())
}

#[test]
fn the_root_of_a_committed_account_moves_with_its_stewards() {
    let t = terms_of(Store::Committed, REWARD);
    let (us, them) = (rich().key, SigningKey::from_bytes(&[9; 32]));
    let (now, state) = held(&rich(), chain());
    let now = Held { stewards: vec![us], bounty: 1_000_000, ..now };
    // A payment, which its verifier and its steward each ask a signature for.
    let pay = |ctx| private(&rich(), &t, &chain(), [0; 2], [30, 0], None, &[us], ctx).1;
    let (l, st) = leg(&t, &now, None, pay(None), 1);
    let l = AgileLeg { action: pay(Some(context(&st.digest()))), ..l };
    assert!(check(&l, &st).unwrap_err().contains("the signature of steward 0"));
    let l = signed(&l, &st, &[(0, &owner())]);
    check(&l, &st).unwrap();
    same_bytes(&l, AgileLeg::to_bytes, AgileLeg::from_bytes);
    // No leg that has the state is taken.
    assert!(check(&AgileLeg { state: Some(state.clone()), ..l.clone() }, &st).unwrap_err().contains("only its root public"));
    let open = rich().step(&chain(), [5, 0], [0; 2], None, None).unwrap().1;
    assert!(why(now.after(&t, None, &open)).contains("only its root public"));

    // A stranger's proof that he pays in is good for the verifier. It would leave a root that only he can open.
    let (l, st) = leg(&t, &now, None, private(&rich(), &t, &chain(), [5, 0], [0; 2], None, &[us], None).1, 1);
    now.takes(&l.action, now.after(&t, None, &l.action).unwrap().held.root, CTX).unwrap();
    assert!(check(&signed(&l, &st, &[(0, &them)]), &st).unwrap_err().contains("steward 0"));

    // A second steward comes in with both signatures, and nobody goes without his own.
    let new = Cell::from_be_bytes(&them.verifying_key().to_bytes());
    let turn = |from: &Held, to: &[Cell]| leg(&t, from, None, private(&rich(), &t, &chain(), [0; 2], [0; 2], None, to, None).1, 1);
    let (l, st) = turn(&now, &[us, new]);
    for by in [&[(0, &owner())][..], &[(1, &them)], &[(0, &them), (1, &owner())]] {
        assert!(check(&signed(&l, &st, by), &st).unwrap_err().contains("the signature of steward"));
    }
    check(&signed(&l, &st, &[(0, &owner()), (1, &them)]), &st).unwrap();
    let two = now.after(&t, None, &l.action).unwrap().held;
    for (left, one) in [(new, (0, &owner())), (us, (1, &them)), (us, (0, &them))] {
        let (l, st) = turn(&two, &[left]);
        assert!(check(&signed(&l, &st, &[one]), &st).unwrap_err().contains("the signature of steward"));
        check(&signed(&l, &st, &[(0, &owner()), (1, &them)]), &st).unwrap();
    }
    assert!(why(now.after(&t, None, &turn_to(&t, &[]))).contains("only its stewards open"));
    assert!(why(now.after(&t, None, &turn_to(&t, &[us, us]))).contains("only its stewards open"));

    // A replacement is the stewards' to sign too, and an improvement shows the state.
    let m = rich().replace(&chain(), &tree()).unwrap().stored(&t, &tree(), &[]).unwrap();
    let (l, st) = leg(&t, &two, None, m, 1);
    assert!(check(&signed(&l, &st, &[(0, &owner())]), &st).unwrap_err().contains("steward 1"));
    assert_eq!(check(&signed(&l, &st, &[(0, &owner()), (1, &them)]), &st).unwrap_err(), UNCERTIFIED);
    let m = improve(&chain(), &tree()).unwrap();
    assert!(why(two.after(&t, None, &m)).contains("without the state"));
    let a = two.after(&t, Some(&state), &m).unwrap();
    assert_eq!((a.state, a.held.root, a.held.stewards), (None, held(&rich(), tree()).0.root, two.stewards));
}

/// A stranger puts a better verifier in force over a root that he cannot open. The root stays, the steward goes on as before, and moves it when he likes.
#[test]
fn a_better_verifier_comes_without_the_state() {
    let t = terms_of(Store::Committed, REWARD);
    let (now, state) = held(&rich(), chain());
    let now = Held { stewards: vec![rich().key], bounty: 1_000_000, ..now };
    let m = defer(&chain(), &tree()).unwrap();
    let a = now.after(&t, None, &m).unwrap();
    let after = a.held;
    // Nobody signs, no state is in it, and what the root is of has not changed.
    assert_eq!((a.state, a.needs, after.root), (None, vec![], now.root));
    assert_eq!((&after.by, after.written.as_deref()), (&tree(), Some(&chain())));
    let prize = now.prize(&t, &tree());
    assert_eq!((prize > 0, after.bounty, a.gains), (true, now.bounty - prize, vec![(NATIVE, -(prize as i128))]));
    assert_eq!(after.holds(&t, &state).unwrap()[&9], 20);
    assert_ne!(after.commitment(), Held { written: None, ..after.clone() }.commitment());
    let (l, st) = leg(&t, &now, None, m.clone(), 1);
    same_bytes(&l, AgileLeg::to_bytes, AgileLeg::from_bytes);
    assert_eq!(check(&l, &st).unwrap_err(), UNCERTIFIED);
    assert!(check(&AgileLeg { state: Some(state.clone()), ..l }, &st).unwrap_err().contains("only its root public"));
    // The prize is for fewer steps, once.
    assert!(why(after.after(&t, None, &m)).contains("fewer steps"));
    // In an open account the state is there.
    let open = Held { stewards: vec![], ..now.clone() };
    assert!(why(open.after(&terms(REWARD), Some(&state), &m)).contains("there to be moved"));

    // Until he moves the root, the steward's steps are those of the verifier that it is written for, and of no other.
    let us = [rich().key];
    let pay = |by: &Impl, ctx| private(&rich(), &t, by, [0; 2], [30, 0], None, &us, ctx);
    let (_, st) = leg(&t, &after, None, pay(&chain(), None).1, 1);
    let ctx = Some(context(&st.digest()));
    let (left, step) = pay(&chain(), ctx);
    let l = signed(&AgileLeg { terms: t.clone(), before: after.clone(), state: None, action: step }, &st, &[(0, &owner())]);
    check(&l, &st).unwrap();
    same_bytes(&l, AgileLeg::to_bytes, AgileLeg::from_bytes);
    let wrong = pay(&tree(), None).1;
    let to = after.after(&t, None, &wrong).unwrap().held.root;
    assert!(after.takes(&wrong, to, CTX).is_err());
    let paid = after.after(&t, None, &l.action).unwrap().held;
    assert_eq!(paid.written.as_deref(), Some(&chain()));

    // Then he moves it, with the verifier that came with the improvement, and the next step is the new verifier's.
    let settle = left.replace(&chain(), &tree()).unwrap().stored(&t, &tree(), &[]).unwrap();
    let (Move::Defer { moves, .. }, Move::Replace { by, .. }) = (&m, &settle) else { unreachable!() };
    assert_eq!(moves, by);
    let (l, st) = leg(&t, &paid, None, settle.clone(), 1);
    assert!(check(&l, &st).unwrap_err().contains("steward 0"));
    assert_eq!(check(&signed(&l, &st, &[(0, &owner())]), &st).unwrap_err(), UNCERTIFIED);
    let there = paid.after(&t, None, &settle).unwrap().held;
    assert_eq!((there.written.clone(), there.root), (None, held(&left, tree()).0.root));
    let next = private(&left, &t, &tree(), [5, 0], [0; 2], None, &us, None).1;
    there.takes(&next, there.after(&t, None, &next).unwrap().held.root, CTX).unwrap();
    // A root that is not the one of the state in the new layout is not taken.
    let Move::Replace { next, by, proof, admits, carries, holders, .. } = settle else { unreachable!() };
    let elsewhere = Move::Replace { next, by, to: Lands::Root(paid.root), proof, admits, carries, holders };
    assert!(why(paid.after(&t, None, &elsewhere)).contains("the change of layout does not take"));
}

fn turn_to(t: &Terms, stewards: &[Cell]) -> Move {
    private(&rich(), t, &chain(), [0; 2], [0; 2], None, stewards, None).1
}

/// A deposit by anybody waits outside the root, and one step takes it, once.
#[test]
fn what_is_paid_in_waits_for_a_step() {
    for store in [Store::Opened, Store::Committed] {
        let t = terms_of(store, 0);
        let (now, state) = held(&rich(), chain());
        let us = if store == Store::Committed { vec![rich().key] } else { vec![] };
        let (now, state) = (Held { stewards: us.clone(), ..now }, (store == Store::Opened).then_some(state));
        let (l, st) = leg(&t, &now, state.as_deref(), Move::Deposit { amounts: vec![40, 3] }, 1);
        check(&l, &st).unwrap();
        same_bytes(&l, AgileLeg::to_bytes, AgileLeg::from_bytes);
        let after = now.after(&t, state.as_deref(), &l.action).unwrap();
        assert_eq!((after.held.root, &after.held.inbox, &after.gains), (now.root, &vec![40, 3], &vec![(NATIVE, 40), (9, 3)]));
        let now = after.held;
        // 45 come in, of which 40 waited.
        let sweep = |w: &Wallet, inn, swept: [u64; 2]| private(w, &t, &chain(), inn, [0; 2], None, &us, None).1.sweeping(swept.to_vec());
        let (l, st) = leg(&t, &now, state.as_deref(), sweep(&rich(), [45, 0], [40, 0]), 1);
        assert_eq!(st.deltas.iter().map(|d| (d.asset, d.delta)).collect::<Vec<_>>(), [(NATIVE, 5), (9, 0)]);
        if store == Store::Committed {
            assert!(check(&l, &st).unwrap_err().contains("steward 0"));
        }
        check(&signed(&l, &st, &[(0, &owner())]), &st).unwrap();
        let swept = now.after(&t, state.as_deref(), &l.action).unwrap();
        assert_eq!(swept.held.inbox, [0, 3]);
        // The leg does not move it again, and it is not there again.
        let twice = LegStatement { deltas: vec![Delta { asset: NATIVE, delta: 45 }], ..st };
        assert!(check(&l, &twice).unwrap_err().contains("does not move"));
        let rich_ = Wallet { balances: [1_045, 20], ..rich() };
        assert!(why(swept.held.after(&t, swept.state.as_deref(), &sweep(&rich_, [40, 0], [40, 0]))).contains("more than waits"));
        assert!(why(now.after(&t, state.as_deref(), &sweep(&rich(), [39, 0], [40, 0]))).contains("more than comes in"));
        assert!(why(now.after(&t, state.as_deref(), &Move::Deposit { amounts: vec![1] })).contains("not an amount for each"));
        assert!(why(now.after(&t, state.as_deref(), &Move::Deposit { amounts: vec![u64::MAX, 0] })).contains("more of an asset"));
    }
}

/// **What a reader checks**: along a history, what the ledger moved is what the port reads, what waits and the bounty.
#[test]
fn the_ledger_has_what_the_account_says() {
    for store in [Store::Opened, Store::Committed] {
        let t = terms_of(store, REWARD);
        let mut w = Wallet { balances: [0; 2], ..rich() };
        let (terms, mut now) = Terms { first: [0; 50], ..t.clone() }.beginning(chain(), &w.laid(&chain()).unwrap()).unwrap();
        assert_eq!(terms, t);
        let mut ledger = BTreeMap::from([(NATIVE, 0_i128), (9, 0)]);
        let mut seed = 0x9e37_79b9_u64;
        let mut draw = |n: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % n
        };
        let mut seen = [0; 6];
        for _ in 0..300 {
            let laid = w.laid(&now.by).unwrap();
            let kind = draw(6) as usize;
            let mut next = w;
            let m = match kind {
                0 => Move::Fund { bounty: draw(5_000) },
                1 => Move::Deposit { amounts: vec![draw(100), draw(9)] },
                // In, with some of what waits.
                2 => {
                    let swept = [draw(now.inbox[0] + 1), draw(now.inbox[1] + 1)];
                    let (n, m) = w.step(&now.by, [swept[0] + draw(50), swept[1]], [0; 2], None, None).unwrap();
                    next = n;
                    m.sweeping(swept.to_vec())
                }
                // Out, with all that waits.
                3 => {
                    let [a, b] = [now.inbox[0], now.inbox[1]];
                    let out = [draw(w.balances[0] + a + 1), draw(w.balances[1] + b + 1)];
                    let (n, m) = w.step(&now.by, [a, b], out, None, Some((&owner(), CTX))).unwrap();
                    next = n;
                    m.sweeping(vec![a, b])
                }
                4 => w.replace(&now.by, &all()[draw(3) as usize]).unwrap(),
                _ => match improve(&now.by, &tree()) {
                    Some(m) => m,
                    None => continue,
                },
            };
            let layout = if let Move::Replace { next, .. } = &m { (**next).clone() } else { now.by.clone() };
            let m = m.stored(&t, &layout, &now.stewards).unwrap();
            let shown = (store == Store::Opened || kind == 5).then_some(&laid[..]);
            let a = now.after(&t, shown, &m).unwrap();
            now.takes(&m, a.held.root, CTX).unwrap();
            for (asset, n) in &a.gains {
                *ledger.get_mut(asset).unwrap() += n;
            }
            (now, w) = (a.held, next);
            let state = w.laid(&now.by).unwrap();
            assert_eq!(a.state, (store == Store::Opened).then(|| state.clone()));
            assert_eq!(root(&Production, &now.by.com, &state).unwrap(), now.root);
            assert_eq!(now.holds(&t, &state).unwrap(), ledger.iter().map(|(a, n)| (*a, *n as u128)).collect());
            seen[kind] += 1;
        }
        assert!(seen.iter().all(|n| *n > 3), "{seen:?}");
    }
}

/* ------------------------------------------ with the certificates ------------------------------------------ */

/// What a receiver makes of its own verifiers and programs is word for word what Lean states of them.
#[test]
fn the_statements_are_lean_s() {
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts");
    if !dir.join("zklean_agile_pareto_a_b.zlpub").exists() {
        println!("no statements in {}: nothing is checked here", dir.display());
        return;
    }
    let text = |name: &str| std::fs::read_to_string(dir.join(name)).unwrap();
    let face = |of: &str| ZkLeanFace::parse(&text(&format!("zklean_agile{of}.zlface"))).unwrap();
    let (a, m, p) = (face(""), face("_migrates"), face("_pareto"));
    let of = Formers { names: AgileNames::parse(&text("zklean_agile.zlnames")).unwrap(), goals: GoalNames::parse(&text("zklean_agile.zlnames")).unwrap(), admits: a.head, migrates: m.head, pareto: p.head };
    let lean = |face: &ZkLeanFace, name: &str| face.goal_pub(&crate::zklean::parse_zlpub(&text(&format!("zklean_agile_{name}.zlpub"))).unwrap()).unwrap();
    let id = wallet();
    for (name, i) in [("direct", chain()), ("tree", tree()), ("fold", fold())] {
        assert_eq!(of.admits(&id, &i).unwrap(), lean(&a, name), "{name}");
    }
    for (name, by, x, y) in [("migrate_a_b", to_tree(), chain(), tree()), ("migrate_b_a", to_chain(), tree(), chain()), ("migrate_same", stay(), tree(), fold())] {
        assert_eq!(of.migrates(&by, &x, &y).unwrap(), lean(&m, name), "{name}");
    }
    for (name, by, x, y) in [("pareto_a_b", chain_to_tree(), chain(), tree()), ("pareto_b_a", tree_to_chain(), tree(), chain())] {
        assert_eq!(of.pareto(&id, &x, &y, &by).unwrap(), lean(&p, name), "{name}");
        assert_ne!(of.pareto(&id, &x, &y, &by.turned()).unwrap(), lean(&p, name), "{name}");
    }
    // A number that no kernel term writes is refused, and does not end the receiver.
    let far = Impl { com: Tm::Reg(5_000), ..tree() };
    assert!(of.admits(&id, &far).is_err() && of.migrates(&stay(), &far, &tree()).is_err() && of.pareto(&id, &chain(), &far, &chain_to_tree()).is_err());
}

/// The statements and the certificates that `scripts/emit-all panzk/zklean-agile` and a prover left, if they are here.
fn certified() -> Option<(Statements, Offers)> {
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm"));
    let dir = root.join("artifacts");
    if !dir.join("zklean_agile_proofs.export").exists() {
        println!("no statements in {}: nothing is checked here", dir.display());
        return None;
    }
    let kept = std::env::var_os("SSQ_ADMISSIONS").map_or_else(|| root.join("../../../target/solana-squared-certs"), Into::into);
    Some((Statements::read(&dir).unwrap(), Offers::load(&dir, &FINDER, Some(&kept)).unwrap()))
}

/// The book packs the levels, expressions, shared facts and ports into separate u16
/// counts. Executing each witness checks the actual counts, including which facts
/// need cut slots. Also compare every import to the earlier shard that exports it.
#[test]
fn agile_shards_fit_the_book_and_prove_the_receivers_goals() {
    use crate::zolean::{BusPortDir, ZOLEAN_PROP_BUS_SCHEMA, ZoleanSmoothBucket, zklean_semvm_program};
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm"));
    let dir = root.join("artifacts");
    assert!(dir.join("zklean_agile_proofs.export").is_file(), "missing Agile proof export in {}", dir.display());
    let s = Statements::read(&dir).unwrap();
    let compiler = super::offers::ShardCompiler::read(&dir, &s, &FINDER).unwrap();
    let mut goals = std::collections::HashMap::new();
    let mut exports = std::collections::HashMap::new();
    let prog = zklean_semvm_program();
    let mut max_facts = 0usize;
    let mut max_exprs = 0usize;
    let mut max_id = "";
    for spec in super::offers::AGILE_SHARDS {
        let wit = compiler.witness(spec).unwrap();
        assert!(u16::try_from(wit.exprs.len()).is_ok(), "agile shard {} E={} exceeds u16", spec.id, wit.exprs.len());
        assert_eq!(wit.bus_ports.len(), spec.imports.len() + usize::from(spec.export), "{}", spec.id);
        for (&parent, port) in spec.imports.iter().zip(&wit.bus_ports) {
            assert_eq!(port.direction, BusPortDir::ImportHyp);
            assert_eq!(port.schema, ZOLEAN_PROP_BUS_SCHEMA);
            assert_eq!(exports.get(parent), Some(&port.commit48()), "{} imports {parent}", spec.id);
        }
        if spec.export {
            let port = wit.bus_ports.last().unwrap();
            assert_eq!(port.direction, BusPortDir::Export);
            assert_eq!(port.schema, ZOLEAN_PROP_BUS_SCHEMA);
            assert!(exports.insert(spec.id, port.commit48()).is_none());
        }
        let (exec, goal) = wit.execute(s.env()).unwrap_or_else(|e| panic!("shard {} execute failed: {e:?}", spec.id));
        assert_eq!(exec.statement.outcome, crate::sem_vm::SemOutcome::Ok, "shard {} outcome != Ok", spec.id);
        assert!(goals.insert(spec.id, goal).is_none());
        let bucket = ZoleanSmoothBucket::for_execution(prog, &exec);
        let envelope = bucket.to_envelope();
        let policy = crate::sem_vm::SemHidingPolicy::oblivious(FLOOR_PROFILE, dsig_binfield::Destination::Offchain, &envelope);
        let shape = prog.zk_opening_shape(&exec, &policy).unwrap();
        eprintln!("{} data_words={} bank_words={} word_vars={} rate_log={}",
            spec.id, shape.data_words, shape.bank_words, shape.params.word_vars, shape.params.log_inv_rate);
        let nf = wit.facts.len();
        let ne = wit.exprs.len();
        let nl = wit.levels.len();
        let ports = wit.bus_ports.len();
        eprintln!(
            "AGILE_SHARD {:20} L={:4} E={:5} F={:5} ports={} arena=2^{} hash=2^{} r8..11={:?}",
            spec.id,
            nl,
            ne,
            nf,
            ports,
            bucket.arena_log_k,
            bucket.hash_log_instances,
            &bucket.region_lane_vars[8..12.min(bucket.region_lane_vars.len())],
        );
        if nf > max_facts {
            max_facts = nf;
            max_id = spec.id;
        }
        max_exprs = max_exprs.max(ne);
    }
    // Verify every exported agile statement's terminal shard proves the exact goal digest
    // computed by the receiver from `Formers` (`AdmitsVerifier`, `Migrates`, `ParetoEquiv`).
    let text = |name: &str| std::fs::read_to_string(dir.join(name)).unwrap();
    let face = |of: &str| ZkLeanFace::parse(&text(&format!("zklean_agile{of}.zlface"))).unwrap();
    let (a, m, p) = (face(""), face("_migrates"), face("_pareto"));
    let of = Formers {
        names: AgileNames::parse(&text("zklean_agile.zlnames")).unwrap(),
        goals: GoalNames::parse(&text("zklean_agile.zlnames")).unwrap(),
        admits: a.head,
        migrates: m.head,
        pareto: p.head,
    };
    let id = wallet();
    for (name, goal_term) in [
        ("direct", of.admits(&id, &chain()).unwrap()),
        ("tree", of.admits(&id, &tree()).unwrap()),
        ("fold", of.admits(&id, &fold()).unwrap()),
        ("migrate_a_b", of.migrates(&to_tree(), &chain(), &tree()).unwrap()),
        ("migrate_b_a", of.migrates(&to_chain(), &tree(), &chain()).unwrap()),
        ("migrate_same", of.migrates(&stay(), &tree(), &fold()).unwrap()),
        ("pareto_a_b", of.goals.named(of.pareto(&id, &chain(), &tree(), &chain_to_tree()).unwrap(), &FINDER)),
        ("pareto_b_a", of.goals.named(of.pareto(&id, &tree(), &chain(), &tree_to_chain()).unwrap(), &FINDER)),
    ] {
        let got = goals[name];
        let want = crate::zolean_statement::term_hash(&goal_term, &std::collections::BTreeSet::new());
        assert_eq!(got, want, "shard {name} goal_expr_hash != receiver statement digest");
    }
    // The two intentionally unsuitable offers have different goals from the three admitted ones.
    for (name, interface) in [("dead_caged", "_caged"), ("attested", "")] {
        let words = crate::zklean::parse_zlpub(&text(&format!("zklean_agile_{name}.zlpub"))).unwrap();
        let term = face(interface).goal_pub(&words).unwrap();
        assert_eq!(goals[name], term_hash(&term, &std::collections::BTreeSet::new()), "{name}");
    }
    println!(
        "AGILE_SHARDS_SUMMARY count={} max_F={} ({}) max_E={}",
        goals.len(),
        max_facts,
        max_id,
        max_exprs
    );
}

#[test]
fn zolean_cert_dag_wire_and_policy_refusals() {
    use crate::zolean::{ZOLEAN_DAG_WIRE_MAGIC, ZoleanCertDag, ZoleanError};
    use dsig_binfield::BinZkProfile;

    // Empty / malformed / zero-shard / trailing-byte wire inputs are rejected cleanly.
    assert!(ZoleanCertDag::from_bytes(&[]).is_none());
    assert!(ZoleanCertDag::from_bytes(b"NOTADAG!").is_none());
    let mut zero_shards = ZOLEAN_DAG_WIRE_MAGIC.to_vec();
    zero_shards.extend_from_slice(&0u64.to_le_bytes());
    assert!(ZoleanCertDag::from_bytes(&zero_shards).is_none());
    let empty_dag = ZoleanCertDag { shards: Vec::new() };
    assert!(ZoleanCertDag::from_bytes(&empty_dag.to_bytes()).is_none());
    assert!(matches!(
        empty_dag.verify_closed(&[0u8; 48], &[0u8; 48], true, BinZkProfile::Standard128, None),
        Err(ZoleanError::InvalidWitness(_))
    ));
}

/// Of the certificates that there are, an improvement takes the one of its own two verifiers and its own programs.
#[test]
#[ignore = "proves the certificates that nobody has kept, which takes more memory than most machines have"]
fn an_improvement_is_certified() {
    let Some((mut s, o)) = certified() else { return };
    let (t, now, state) = rewarded(chain());
    let t = Terms { statements: s.digest(), ..t };
    let with = |by: Translation, next: &Impl, admits: &[u8], same: &[u8]| Move::Improve { next: Box::new(next.clone()), by: Box::new(by), admits: admits.to_vec(), same: same.to_vec(), to: Payee::default() };
    let mut try_ = |now: &Held, state: &[Cell], m: Move| {
        let (l, st) = leg(&t, now, Some(state), m, 1);
        l.check(Some(&mut s), &|d| *d, &st, &st.digest())
    };
    let (by, same) = o.same(&chain(), &tree()).unwrap();
    let admits = &o.good("tree").unwrap().cert;
    try_(&now, &state, with(by.clone(), &tree(), admits, same)).unwrap();
    // It is of one finder: another who hands it in under their own name has no certificate, and one who has it paid elsewhere has another transaction.
    let thief = [0x98; 32];
    let (l, st) = leg_for(&t, &now, Some(&state), with(by.clone(), &tree(), admits, same), 1, thief);
    assert!(l.check(Some(&mut s), &|d| *d, &st, &st.digest()).unwrap_err().contains("ParetoEquiv"));
    let (l, _) = leg(&t, &now, Some(&state), with(by.clone(), &tree(), admits, same), 1);
    assert!(l.check(Some(&mut s), &|d| *d, &st, &st.digest()).unwrap_err().contains("credit the finder"));
    let mut try_ = |now: &Held, state: &[Cell], m: Move| {
        let (l, st) = leg(&t, now, Some(state), m, 1);
        l.check(Some(&mut s), &|d| *d, &st, &st.digest())
    };
    // The certificate of the change of layout, of the way back, and none.
    for same in [&o.to_tree[..], &o.chain_as_tree, &[]] {
        assert!(try_(&now, &state, with(by.clone(), &tree(), admits, same)).unwrap_err().contains("ParetoEquiv"));
    }
    assert!(try_(&now, &state, with(by.clone(), &tree(), &o.good("chain").unwrap().cert, same)).unwrap_err().contains("AdmitsVerifier"));
    // The balances the other way round.
    let mut turned = by.clone();
    turned.there.to.swap(1, 2);
    assert!(try_(&now, &state, with(turned, &tree(), admits, same)).unwrap_err().contains("ParetoEquiv"));
    // A replacement with a holder's signature has the certificate of the change of layout.
    let Some(Move::Replace { next, by, to, proof, .. }) = rich().replace(&chain(), &tree()) else { unreachable!() };
    let m = Move::Replace { next, by, to, proof, admits: admits.clone(), carries: o.to_tree.clone(), holders: vec![] };
    let (l, st) = leg(&t, &now, Some(&state), m, 1);
    assert!(l.check(Some(&mut s), &|d| *d, &st, &st.digest()).unwrap_err().contains("holder of the key"));
    signed(&l, &st, &[(2, &owner())]).check(Some(&mut s), &|d| *d, &st, &st.digest()).unwrap();
}

/// A run takes no more steps than the count says.
#[test]
fn the_count_of_steps_is_a_bound() {
    use crate::agile_verifier::MAX_STEPS;
    for i in all() {
        assert!(steps(&i.code) < MAX_STEPS as u128);
    }
    let twice = Code::Loop(Bits::of(&Cell::from(2)), Box::new(Code::Set(Tm::Lit(Bits::default()))));
    assert_eq!(steps(&twice), 1 + 2 * 2);
}

#[test]
fn what_a_backdoor_breaks_is_named() {
    let t = terms(0);
    let bad = |i: &Impl| obligations(&t, i).into_iter().filter(|o| o.holds == Some(false)).map(|o| o.name).collect::<Vec<_>>();
    for i in all() {
        assert_eq!(bad(&i), Vec::<&str>::new());
        assert!(obligations(&t, &i).iter().any(|o| o.holds.is_none()), "that it is good is for a proof to show");
    }
    let of = |name: &str| bad(&backdoors().into_iter().find(|b| b.name == name).unwrap().by);
    assert_eq!(of("never-exits"), [EXITS]);
    assert_eq!(of("inflates"), [CONSERVES]);
    assert_eq!(of("skips-key-guard"), [GUARDS]);
    assert_eq!(of("smuggles-assumption"), [WITHIN]);
}

/// A funded chain wallet first hides its balance, then a finder changes
/// the implementation, and a single signed step sweeps and exits.
#[test]
fn private_bounty_and_one_hidden_step() {
    let t = terms_of(Store::Committed, REWARD);
    let empty = Wallet { balances: [0, 0], key: rich().key };
    let now = Held { stewards: vec![empty.key], bounty: 1_000_000, ..held(&empty, chain()).0 };
    let private = PrivateWallet { wallet: empty, nonce: None };
    let transact = |now: &Held, prepared: PrivateStep, tx| {
        let (_, st) = leg(&t, now, None, prepared.draft().clone(), tx);
        let (next, m) = prepared.prove(context(&st.digest()), &owner()).unwrap();
        let l = AgileLeg { terms: t.clone(), before: now.clone(), state: None, action: m };
        let l = signed(&l, &st, &[(0, &owner())]);
        let bytes = l.to_bytes();
        let parsed = AgileLeg::from_bytes(&bytes).unwrap();
        assert_eq!(l, parsed);
        check(&parsed, &st).unwrap();
        let a = now.after(&t, None, &l.action).unwrap();
        assert!(a.state.is_none());
        assert_ne!(a.held.root, held(&next.wallet, a.held.by.clone()).0.root);
        let nonce = next.nonce.unwrap().to_be_bytes();
        assert!(!bytes.windows(32).any(|w| w == nonce));
        eprintln!("private wallet leg {tx}: {} bytes", bytes.len());
        (a.held, next, l, st)
    };
    let plan = private.prepare(&now, [1991, 77], [0; 2], [0; 2]).unwrap();
    let (rich, private, _, _) = transact(&now, plan, 10);
    // Before any improvement the routed five-row proof already works.
    let (cleared, drained, _, _) = transact(&rich, private.sweep_exit(&rich).unwrap(), 13);
    assert_eq!(drained.wallet.balances, [0; 2]);
    assert_eq!(cleared.by, chain());
    let m = defer(&chain(), &tree()).unwrap();
    let (l, st) = leg(&t, &rich, None, m.clone(), 11);
    assert_eq!(check(&l, &st).unwrap_err(), UNCERTIFIED);
    let a = rich.after(&t, None, &m).unwrap();
    assert!(a.state.is_none() && a.needs.is_empty());
    assert!(a.held.bounty < rich.bounty && a.held.root == rich.root);
    let pending = a.held.after(&t, None, &Move::Deposit { amounts: vec![7, 2] }).unwrap().held;
    let mut wrong = private.clone();
    wrong.nonce = None;
    assert!(wrong.prepare(&pending, [0; 2], [0; 2], [0; 2]).is_err());
    let plan = private.prepare(&pending, [7, 2], [1998, 79], [7, 2]).unwrap();
    let (paid, empty, mut l, st) = transact(&pending, plan, 12);
    assert_eq!((paid.by.clone(), &paid.written, &paid.inbox, empty.wallet.balances), (tree(), &None, &vec![0, 0], [0; 2]));
    assert_eq!(paid.bounty, pending.bounty);
    assert_ne!(paid.root, pending.root);
    let bytes = l.to_bytes();
    for value in [1991u64, 77] {
        assert!(!bytes.windows(32).any(|w| w == Cell::from(value).to_be_bytes()));
    }
    assert!(pending.takes(&l.action, paid.root, CTX).is_err());
    let mut unsigned = l.clone();
    unsigned.action = unsigned.action.signed(vec![]);
    assert!(check(&unsigned, &st).unwrap_err().contains("steward"));
    let Move::Step { proof, .. } = &mut l.action else { unreachable!() };
    proof[1][3].0[0] ^= 1;
    assert!(check(&l, &st).is_err());
    let plan = empty.prepare(&paid, [5, 1], [0; 2], [0; 2]).unwrap();
    let (funded, next, _, _) = transact(&paid, plan, 13);
    assert_eq!(next.wallet.balances, [5, 1]);
    // Even a pending layout without a pinned private migration must
    // preserve the original verifier's exit. It must not clear written.
    let waiting = Held { by: chain(), written: Some(Box::new(tree())), ..funded };
    let plan = next.prepare(&waiting, [0; 2], [5, 1], [0; 2]).unwrap();
    let (still, exited, _, _) = transact(&waiting, plan, 18);
    assert_eq!(still.written, waiting.written);
    assert_eq!(exited.wallet.balances, [0; 2]);
    // Report the test process itself, separate from compilation. Run this
    // filter alone to exclude the other provers in the library test binary.
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        if let Some(peak) = status.lines().find(|l| l.starts_with("VmHWM:")) {
            eprintln!("hidden wallet {peak}");
        }
    }
}

/// Check the actual .zolean offer at the ledger boundary too. Generating
/// uncached admission certificates is a separate, much larger prover job.
#[test]
#[ignore = "needs the Agile admission shards or their prover"]
fn certified_defer_and_private_exit() {
    let (mut s, o) = certified().expect("Agile export");
    let first = o.first(rich().key, 9, Store::Committed, REWARD, 1).unwrap();
    first.check(&mut s).unwrap();
    let t = first.terms.clone();
    let initial = first.held().unwrap();
    let (fund, fs) = leg(&t, &initial, None, Move::Fund { bounty: 1_000_000 }, 14);
    check(&fund, &fs).unwrap();
    let funded = initial.after(&t, None, &fund.action).unwrap().held;
    let start = PrivateWallet { wallet: Wallet { key: rich().key, balances: [0; 2] }, nonce: None };
    let plan = start.prepare(&funded, [12, 8], [0; 2], [0; 2]).unwrap();
    let (mut deposit, ds) = leg(&t, &funded, None, plan.draft().clone(), 15);
    let (opened, m) = plan.prove(context(&ds.digest()), &owner()).unwrap();
    deposit.action = m;
    check(&signed(&deposit, &ds, &[(0, &owner())]), &ds).unwrap();
    let before = funded.after(&t, None, &deposit.action).unwrap().held;
    let mut offer = defer(&chain(), &tree()).unwrap();
    let Move::Defer { admits, same, carries, .. } = &mut offer else { unreachable!() };
    *admits = o.good("tree").unwrap().cert.clone();
    *same = o.same(&chain(), &tree()).unwrap().1.to_vec();
    *carries = o.carries(&chain(), &tree()).to_vec();
    let (l, st) = leg(&t, &before, None, offer, 16);
    l.check(Some(&mut s), &|d| *d, &st, &st.digest()).unwrap();
    let change = before.after(&t, None, &l.action).unwrap();
    assert!(change.needs.is_empty() && change.state.is_none());
    let pending = change.held;
    assert_eq!(pending.root, before.root);
    assert!(pending.bounty < before.bounty);
    let plan = opened.prepare(&pending, [0; 2], [12, 8], [0; 2]).unwrap();
    let (mut exit, es) = leg(&t, &pending, None, plan.draft().clone(), 17);
    let (next, m) = plan.prove(context(&es.digest()), &owner()).unwrap();
    exit.action = m;
    check(&signed(&exit, &es, &[(0, &owner())]), &es).unwrap();
    assert_eq!(next.wallet.balances, [0; 2]);
    let final_state = pending.after(&t, None, &exit.action).unwrap();
    assert!(final_state.held.written.is_none() && final_state.state.is_none());
    assert_eq!(final_state.held.by, tree());
}

use super::super::bounty_hunter::Ticket;
use super::super::slot_encrypt::{GgmTicketMaster, Release, Setup, TicketLease, TicketName, Vector, verify_all_ticket_columns};

/// Fixed test committee. The sender and receiver build the same public
/// columns independently. Only the receiver issues the three releases.
struct EscrowCommittee {
    setup: Setup,
    masters: Vec<GgmTicketMaster>,
    keys: Vec<Vector>,
}

const SLOT: TicketName = TicketName { vault: [42; 32], epoch: 7, slab_id: 3, ticket_j: 2 };

fn bob() -> SigningKey {
    SigningKey::from_bytes(&[0x99; 32])
}

fn seats() -> [SigningKey; 4] {
    [11, 12, 13, 14].map(|i| SigningKey::from_bytes(&[i; 32]))
}

fn sealed_statements(dir: &Path) -> Statements {
    let members = seats().map(|sk| sk.verifying_key().to_bytes());
    Statements::read(dir).unwrap().sealed_deferrals(SLOT.vault, members.to_vec(), 1, BTreeSet::new()).unwrap()
}

impl EscrowCommittee {
    fn new() -> Self {
        let setup = Setup::new_single_use([0x51; 32], 4).unwrap();
        let masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, SLOT.epoch, [i as u8 + 1; 32])).collect();
        let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, SLOT.slab_id, 8).unwrap()).collect();
        let roots: Vec<_> = trees.iter().map(|tree| tree.root()).collect();
        let columns: Vec<_> = trees.iter().map(|tree| tree.open_column(SLOT.ticket_j).unwrap()).collect();
        let keys = verify_all_ticket_columns(&setup, SLOT.epoch, SLOT.slab_id, SLOT.ticket_j, 8, &roots, &columns).unwrap();
        Self { setup, masters, keys }
    }

    fn ticket(&self) -> Ticket<'_> {
        Ticket { setup: &self.setup, epoch: SLOT.epoch, slab: SLOT.slab_id, index: SLOT.ticket_j, threshold: 3, keys: &self.keys, token: None }
    }

    fn seal(&self, s: &Statements, t: &Terms, offer: Move) -> Vec<u8> {
        let finder = bob().verifying_key().to_bytes();
        let offer = offer.paying(Payee { finder, salt: [22; 4], payout: KernelPayout::Above });
        let signatures = seats().into_iter().take(3).enumerate().map(|(i, sk)| (i as u32, sk.sign(&SLOT.lease_word(&finder)).to_bytes())).collect();
        let lease = TicketLease { owner: finder, signatures };
        s.seal_deferral(t, &solana_key(&[3; 32]), &offer, self.ticket(), lease, &bob()).unwrap().to_bytes()
    }

    fn releases(setup: &Setup, masters: &mut [GgmTicketMaster]) -> Vec<Release> {
        masters.iter_mut().take(3).map(|m| {
            let share = m.release_and_puncture(setup, SLOT.slab_id, SLOT.ticket_j).unwrap();
            assert!(m.release_and_puncture(setup, SLOT.slab_id, SLOT.ticket_j).is_err());
            share.into_release()
        }).collect()
    }
}

#[test]
fn sealed_deferral_requires_a_locked_ticket_and_quorum() {
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts"));
    let mut s = sealed_statements(dir);
    assert_ne!(s.digest(), Statements::read(dir).unwrap().digest());
    let t = Terms { statements: s.digest(), ..terms_of(Store::Committed, REWARD) };
    let offer = defer(&chain(), &tree()).unwrap();
    let before = Held { stewards: vec![rich().key], bounty: 1_000_000, ..held(&rich(), chain()).0 };
    let (plain, st) = leg_for(&t, &before, None, offer.clone(), 22, bob().verifying_key().to_bytes());
    assert_eq!(plain.check(Some(&mut s), &|d| *d, &st, &st.digest()).unwrap_err(), "a sealed deferral is required");
    let mut committee = EscrowCommittee::new();
    let mut masters = std::mem::take(&mut committee.masters);
    assert!(s.lock_deferral(&plain.action.to_bytes(), committee.ticket()).is_err());
    let wire = committee.seal(&s, &t, offer);
    let mut changed = wire.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(s.lock_deferral(&changed, committee.ticket()).is_err());
    let locked = s.lock_deferral(&wire, committee.ticket()).unwrap();
    assert_eq!(locked.name(), SLOT);
    assert!(s.lock_deferral(&wire, committee.ticket()).is_err());
    let shares = EscrowCommittee::releases(&committee.setup, &mut masters);
    assert!(matches!(locked.open(&shares[..2]), Err(e) if e.contains("TooFewReleases")));
}

/// Linux reports KiB. Run the filter alone for a high-water mark of this process.
fn peak_kib() -> String {
    std::fs::read_to_string("/proc/self/status").ok().and_then(|s| {
        s.lines().find_map(|l| l.strip_prefix("VmHWM:"))?.split_whitespace().next().map(str::to_owned)
    }).unwrap_or_else(|| "unavailable".into())
}

/// A two-asset guarded escrow. The old commitment is H(a,H(b,H(key,0))),
/// the new one H(H(a,b),key). The tree pairs the balances and moves the
/// steward to slot zero. Both layouts have three words.
fn packed_escrow(first: First, upgrade: Option<(&mut Statements, Vec<u8>)>) {
    use std::time::Instant;

    let mut initial = first.held().unwrap();
    let t = &first.terms;
    let (fund, fs) = leg(t, &initial, None, Move::Fund { bounty: 1_000_000 }, 20);
    check(&fund, &fs).unwrap();
    initial = initial.after(t, None, &fund.action).unwrap().held;

    let submit = |now: &Held, plan: PrivateStep, tx| {
        let (mut l, st) = leg(t, now, None, plan.draft().clone(), tx);
        let start = Instant::now();
        let (next, m) = plan.prove(context(&st.digest()), &owner()).unwrap();
        let prove_us = start.elapsed().as_micros();
        l.action = m;
        let wire = signed(&l, &st, &[(0, &owner())]).to_bytes();
        let parsed = AgileLeg::from_bytes(&wire).unwrap();
        let start = Instant::now();
        check(&parsed, &st).unwrap();
        let verify_us = start.elapsed().as_micros();
        let Move::Step { proof, .. } = &parsed.action else { unreachable!() };
        // hidden::pack stores the unpadded byte count before the proof rows.
        let proof_bytes = proof[0][2].as_u64().unwrap();
        let a = now.after(t, None, &parsed.action).unwrap();
        assert!(a.state.is_none() && parsed.state.is_none());
        assert_ne!(a.held.root, held(&next.wallet, a.held.by.clone()).0.root);
        let nonce = next.nonce.unwrap().to_be_bytes();
        assert!(!wire.windows(32).any(|w| w == nonce));
        let metrics = format!("proof_bytes={proof_bytes} leg_bytes={} prove_us={prove_us} verify_us={verify_us}", wire.len());
        (a, next, parsed, st, metrics)
    };

    let empty = PrivateWallet { wallet: Wallet { balances: [0; 2], key: rich().key }, nonce: None };
    let plan = empty.prepare(&initial, [1_991, 77], [0; 2], [0; 2]).unwrap();
    let (opened, private, _, _, _) = submit(&initial, plan, 21);
    let before = opened.held;
    let old = private.wallet.laid(&chain()).unwrap();
    let moved = chain_to_tree().there.state(&Production, &old).unwrap();
    assert_eq!(moved, [old[2], old[0], old[1]]);
    assert_eq!(moved, private.wallet.laid(&tree()).unwrap());
    assert_eq!(readings(t, &chain(), &old).unwrap(), readings(t, &tree(), &moved).unwrap());

    let certified = upgrade.is_some();
    let slbc = upgrade.as_ref().is_some_and(|(s, _)| s.slbc_escrow);
    let mut shards = 0;
    let deferred = if let Some((s, envelope)) = upgrade {
        let mut committee = EscrowCommittee::new();
        let mut masters = std::mem::take(&mut committee.masters);
        let start = Instant::now();
        let locked = s.lock_deferral(&envelope, committee.ticket()).unwrap();
        assert_eq!(locked.name(), SLOT);
        let lock_us = start.elapsed().as_micros();
        let shares = EscrowCommittee::releases(&committee.setup, &mut masters);
        let start = Instant::now();
        let opened = locked.open(&shares).unwrap();
        let open_us = start.elapsed().as_micros();
        assert!(s.lock_deferral(&envelope, committee.ticket()).is_err());
        let finder = bob().verifying_key().to_bytes();
        let (plain, st) = leg_for(t, &before, None, opened.action().clone(), 22, finder);
        assert_eq!(plain.action, *opened.action());
        assert_eq!(plain.check(Some(s), &|d| *d, &st, &st.digest()).unwrap_err(), "a sealed deferral is required");
        let delivery = opened.deliver(s, t, &before, &st).unwrap();
        let wire = delivery.to_bytes();
        let mut parsed = AgileLeg::from_bytes(&wire).unwrap();
        assert_eq!(parsed, plain);
        let (theirs, paid) = leg_for(t, &before, None, parsed.action.clone(), 22, [0x98; 32]);
        assert_eq!(theirs.check(Some(s), &|d| *d, &paid, &paid.digest()).unwrap_err(), "a sealed deferral is required");
        let start = Instant::now();
        parsed.check(Some(s), &|d| *d, &st, &st.digest()).unwrap();
        let verify_us = start.elapsed().as_micros();
        assert_eq!(parsed.check(Some(s), &|d| *d, &st, &st.digest()).unwrap_err(), "a sealed deferral is required");
        assert_eq!(before.prize(t, &tree()), 400);
        eprintln!("ESCROW_TICKET bytes={} lock_us={lock_us} open_us={open_us} threshold=3 members=4 prize=400", envelope.len());
        let a = before.after(t, None, &parsed.action).unwrap();
        assert!(a.needs.is_empty() && a.state.is_none());
        assert_eq!(a.held.bounty, before.bounty - before.prize(t, &tree()));
        assert!(a.held.bounty < before.bounty);
        let Move::Defer { admits, same, carries, .. } = &parsed.action else { unreachable!() };
        if s.slbc_escrow {
            assert!(admits.starts_with(b"SLBC") && carries.starts_with(b"SLRN"));
            let (rewrite, cert) = escrow::split_proof(same, &finder).unwrap();
            shards = escrow_shards(cert);
            assert_eq!(shards, 1);
            eprintln!("SLBC_SHARD proof_bytes={} rewrite_bytes={}", cert.len(), rewrite.len());
            // The very same bytes must earn the same amount under the
            // existing KernelFloor checker, independently of Agile.
            use super::super::bounty::{KernelContract, KernelTerms};
            use super::super::slbc_upgrade::FloorTerms;
            let (old, old_order) = escrow::bytes(true);
            let previous = KernelContract {
                slbc: old.to_vec(), slrn: old_order.to_vec(), principal: 1991, bounty: before.bounty,
            };
            let floor = FloorTerms {
                kernel: KernelTerms {
                    owner: owner().verifying_key().to_bytes(), sponsor: [2; 32], reward: t.reward, given: 4,
                    weights: Default::default(), max_steps: 2, max_nodes: 52, number: t.number,
                },
                ident: escrow::exit_identity(),
            };
            let (new, prize) = floor.improved(&previous, admits, carries, cert, &finder).unwrap();
            assert_eq!((prize, new.bounty, new.principal), (400, a.held.bounty, previous.principal));
            assert!(floor.improved(&previous, admits, carries, cert, &[0x98; 32]).is_err());
            let capped = KernelContract { bounty: 17, ..previous };
            let (new, prize) = floor.improved(&capped, admits, carries, cert, &finder).unwrap();
            assert_eq!((new.bounty, prize), (0, 17));
            // Give the alternate finder its own valid rewrite. The proof
            // must still name it independently of the public explanation.
            let mut switched = parsed.clone();
            let Move::Defer { same: joint, to, .. } = &mut switched.action else { unreachable!() };
            to.finder = [0x98; 32];
            *joint = escrow::explanation(&to.finder).unwrap().1;
            joint.extend_from_slice(cert);
            assert!(escrow::verify(&switched).unwrap_err().contains("escrow SlbcAdmits"));

            // A complete closed .zolean must consume the entire suffix.
            use crate::zolean::{BusPortDir, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusPort, ZoleanCert};
            let mut with_port = ZoleanCert::from_bytes(cert).unwrap();
            with_port.bus_port_commits.push(ZoleanBusPort {
                direction: BusPortDir::Export, schema: ZOLEAN_PROP_BUS_SCHEMA, commit: [0; 48],
            });
            let reject = |parts: &[&[u8]]| {
                let mut changed = parsed.clone();
                let Move::Defer { same, .. } = &mut changed.action else { unreachable!() };
                *same = parts.concat();
                escrow::verify(&changed).unwrap_err()
            };
            assert!(reject(&[rewrite, cert, cert]).contains("single SlbcAdmits"));
            assert!(reject(&[rewrite, cert, &[0]]).contains("single SlbcAdmits"));
            assert!(reject(&[rewrite, &with_port.to_bytes()]).contains("must be closed"));
            // Independently damage a row, the proof, the schedule and the explanation.
            for field in 0..4 {
                let mut bad = parsed.clone();
                let Move::Defer { admits, same, carries, .. } = &mut bad.action else { unreachable!() };
                match field {
                    0 => *admits.last_mut().unwrap() ^= 1,
                    1 => *same.last_mut().unwrap() ^= 1,
                    2 => *carries.last_mut().unwrap() ^= 1,
                    _ => same[0] ^= 1,
                }
                assert!(escrow::verify(&bad).is_err());
            }
        } else {
            let counts = [admits.as_slice(), same.as_slice(), carries.as_slice()].map(escrow_shards);
            assert_eq!(counts, [2, 5, 1]);
            shards = counts.iter().sum::<usize>();
        }
        let proof_bytes = admits.len() + same.len() + carries.len();
        eprintln!("ESCROW_DEFER shards={shards} proof_bytes={proof_bytes} leg_bytes={} verify_us={verify_us}", wire.len());
        // The certificate is of its finder. The same leg for another payee has a goal that nobody proved.
        assert!(theirs.check_opened(Some(s), &|d| *d, &paid, &paid.digest()).unwrap_err().contains("ParetoEquiv"));
        assert!(parsed.check_opened(Some(s), &|d| *d, &paid, &paid.digest()).unwrap_err().contains("credit the finder"));
        let Move::Defer { carries, .. } = &mut parsed.action else { unreachable!() };
        // Admission and equivalence alone cannot authorize this deferral.
        carries.clear();
        assert!(parsed.check_opened(Some(s), &|d| *d, &st, &st.digest()).unwrap_err().contains("Migrates"));
        a.held
    } else {
        // The short test starts the migration at a pending root. It makes
        // no claim about checking the offer that installed the tree.
        Held { written: Some(Box::new(chain())), by: tree(), ..before.clone() }
    };
    assert_eq!(deferred.root, before.root);
    assert_eq!(deferred.layout(), &chain());
    assert_eq!(deferred.by, tree());

    // A third party deposits while the steward is offline. The only
    // subsequent steward move migrates, sweeps and withdraws both assets.
    let (deposit, ds) = leg(t, &deferred, None, Move::Deposit { amounts: vec![7, 2] }, 23);
    check(&deposit, &ds).unwrap();
    let pending = deferred.after(t, None, &deposit.action).unwrap().held;
    // Keep the original ten-proof benchmark's private step as a control.
    let plan = if slbc {
        private.sweep_exit(&pending).unwrap()
    } else {
        private.prepare(&pending, [7, 2], [1_998, 79], [7, 2]).unwrap()
    };
    let (paid, empty, mut l, st, metrics) = submit(&pending, plan, 24);
    assert_eq!(paid.gains, [(NATIVE, -1_998), (9, -79)]);
    assert_eq!(empty.wallet.balances, [0; 2]);
    assert_eq!(paid.held.inbox, [0; 2]);
    assert!(paid.held.written.is_none());
    assert_eq!(paid.held.by, tree());
    assert_eq!(paid.held.bounty, pending.bounty);
    assert_ne!(paid.held.root, pending.root);
    assert!(pending.takes(&l.action, paid.held.root, CTX).is_err());
    if slbc {
        let mut short = l.action.clone();
        let Move::Step { swept, .. } = &mut short else { unreachable!() };
        swept[0] -= 1;
        assert!(pending.takes(&short, paid.held.root, context(&st.digest())).unwrap_err().contains("complete inbox"));
        let mut retagged = l.action.clone();
        let Move::Step { proof, .. } = &mut retagged else { unreachable!() };
        proof[0][0] = Cell::from(u64::from_le_bytes(*b"SSQHIDE1"));
        assert!(pending.takes(&retagged, paid.held.root, context(&st.digest())).is_err());
    }
    let Move::Step { proof, .. } = &mut l.action else { unreachable!() };
    assert_eq!(proof[0][1], Cell::ONE); // the prior opening was already blinded
    proof[1][3].0[0] ^= 1;
    assert!(pending.takes(&l.action, paid.held.root, context(&st.digest())).is_err());
    assert!(check(&l, &st).is_err());
    let tag = if slbc { "SLBC_EXIT" } else { "ESCROW_RESULT" };
    eprintln!("{tag} certified={certified} shards={shards} vmhwm_kib={} {metrics} old_steps={} new_steps={}",
        peak_kib(), steps(&chain().code), steps(&tree().code));
}

fn escrow_shards(cert: &[u8]) -> usize {
    use crate::zolean::{ZOLEAN_DAG_WIRE_MAGIC, ZoleanCert, ZoleanCertDag};
    if cert.starts_with(ZOLEAN_DAG_WIRE_MAGIC) {
        ZoleanCertDag::from_bytes(cert).unwrap().shards.len()
    } else {
        assert!(ZoleanCert::from_bytes(cert).is_some());
        1
    }
}

#[test]
fn packed_escrow_one_hidden_move() {
    let state = Wallet { key: rich().key, balances: [0; 2] }.laid(&chain()).unwrap();
    packed_escrow(First { terms: terms_of(Store::Committed, REWARD), by: chain(), state, admits: vec![] }, None);
}

/// The certificate factory can be much larger than the receiver. Report both.
/// The receiver starts in a fresh process so its checks cannot hit the
/// process-local certificate cache. The pipe carries only the public bytes.
#[test]
#[ignore = "needs the Agile admission shards or their prover"]
fn certified_packed_escrow_upgrade() {
    use std::io::{Read, Write};
    use std::process::{Command, Stdio};
    use std::time::Instant;

    const CHILD: &str = "SSQ_ESCROW_RECEIVER";
    const DONE: &str = "ESCROW_RECEIVER_CHECKED";
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm"));
    let export = std::env::var_os("PRAOD_EXPORT");
    let dir = export.as_ref().map_or_else(|| root.join("artifacts"), std::path::PathBuf::from);
    let mut s = sealed_statements(&dir);
    if std::env::var_os(CHILD).is_some() {
        let mut packet = Vec::new();
        std::io::stdin().read_to_end(&mut packet).unwrap();
        let mut r = packet.as_slice();
        let first = First::from_bytes(&read_blob(&mut r).unwrap()).unwrap();
        let offer = r.to_vec();
        drop(packet);
        let start = Instant::now();
        first.check(&mut s).unwrap();
        let verify_us = start.elapsed().as_micros();
        let shards = escrow_shards(&first.admits);
        assert_eq!(shards, 2);
        eprintln!("ESCROW_GENESIS shards={shards} proof_bytes={} verify_us={verify_us}", first.admits.len());
        packed_escrow(first, Some((&mut s, offer)));
        println!("{DONE}");
        return;
    }

    // Skip unrelated fold, reverse and deliberately inadmissible offers.
    let kept = std::env::var_os("SSQ_ADMISSIONS").map_or_else(|| root.join("../../../target/solana-squared-certs"), Into::into);
    let mut made = Vec::new();
    let start = Instant::now();
    let cache = export.is_none().then_some(kept.as_path());
    let finder = bob().verifying_key().to_bytes();
    let (mut proofs, source) = super::offers::escrow_shards(&dir, &mut s, &finder, cache, &mut made).unwrap();
    let prepare_us = start.elapsed().as_micros();
    if export.is_some() {
        assert_eq!(source, "cold");
        assert_eq!(made.iter().map(|(id, _)| *id).collect::<BTreeSet<_>>().len(), 10);
    }
    for (id, dur) in &made {
        eprintln!("ESCROW_SHARD id={id} prove_us={}", dur.as_micros());
    }
    let state = Wallet { key: rich().key, balances: [0; 2] }.laid(&chain()).unwrap();
    let terms = Terms { statements: s.digest(), ..terms_of(Store::Committed, REWARD) };
    let first = First { terms, by: chain(), state, admits: proofs.remove("direct").unwrap() };
    let mut offer = defer(&chain(), &tree()).unwrap();
    let Move::Defer { admits, same, carries, .. } = &mut offer else { unreachable!() };
    *admits = proofs.remove("tree").unwrap();
    *same = proofs.remove("pareto_a_b").unwrap();
    *carries = proofs.remove("migrate_a_b").unwrap();
    assert!(proofs.is_empty());
    let mut packet = Vec::new();
    write_blob(&mut packet, &first.to_bytes());
    let committee = EscrowCommittee::new();
    let start = Instant::now();
    packet.extend(committee.seal(&s, &first.terms, offer));
    eprintln!("ESCROW_SEAL seal_us={}", start.elapsed().as_micros());
    eprintln!("ESCROW_FACTORY source={source} constructed={} prepare_us={prepare_us} vmhwm_kib={}", made.len(), peak_kib());

    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "solana_squared::agile::tests::certified_packed_escrow_upgrade", "--ignored", "--nocapture", "--test-threads=1"])
        .env(CHILD, "1")
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(&packet).unwrap();
    let result = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(result.status.success() && stdout.contains(DONE), "{stdout}");
}

/// Run the real compiler and the native book before padding or proving.
/// An activation, a fact, a sponge call and a constraint row are different units.
#[test]
#[ignore = "compile and execute the escrow certificate DAG"]
fn escrow_shard_census() {
    use super::offers::{AGILE_SHARDS, ShardCompiler};
    let dir = std::env::var_os("PRAOD_EXPORT").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts"),
        std::path::PathBuf::from,
    );
    let s = sealed_statements(&dir);
    let compiler = ShardCompiler::read(&dir, &s, &bob().verifying_key().to_bytes()).unwrap();
    for id in ["direct_admitted", "direct", "tree_admitted", "tree", "migrate_a_b",
               "binding_a_b", "follows_a_b", "binding_b_a", "follows_b_a", "pareto_a_b"] {
        let spec = AGILE_SHARDS.iter().find(|spec| spec.id == id).unwrap();
        let w = compiler.witness(spec).unwrap();
        let (run, _) = w.execute(s.env()).unwrap();
        let mut substitutions = [0usize; 4];
        for f in w.facts.iter().filter(|f| f.cls == 4) {
            substitutions[f.op_tag as usize] += 1;
        }
        // Distinct argument pairs are a lower bound on distinct call
        // records. The real call bus also commits fuel and multiplicity.
        let keys = |k: usize| run.region_lane_inputs[k].iter().map(|r| (r[1], r[2]))
            .collect::<std::collections::HashSet<_>>().len();
        use crate::zolean::{ZoleanExprKind as E, ZoleanFactRule as Rule};
        use crate::zolean_export::fvar_bit_mask;
        let mut bloom = Vec::<u64>::with_capacity(w.exprs.len());
        for e in &w.exprs {
            bloom.push(match *e {
                E::Fvar(x) => fvar_bit_mask(x),
                E::OpaqueSubterm { has_fvar: true, .. } => u64::MAX,
                E::App(a, b) | E::Lam(a, b) | E::ForallE(a, b) => bloom[a as usize] | bloom[b as usize],
                E::LetE(a, b, c) => bloom[a as usize] | bloom[b as usize] | bloom[c as usize],
                E::Proj { expr, .. } => bloom[expr as usize],
                E::Const { .. } | E::Sort(_) | E::Bvar(_) | E::LitNat(_) | E::OpaqueSubterm { .. } => 0,
            });
        }
        let mut keep = [0usize; 4];
        let mut could_skip = 0;
        for f in w.facts.iter().filter(|f| f.cls == 4) {
            if matches!(f.rule, Rule::CongSubstApp { sub: 7, .. }) {
                keep[f.op_tag as usize] += 1;
            } else if f.op_tag == 2 && bloom[f.a_expr as usize] & fvar_bit_mask(f.f3_lo.into()) == 0 {
                assert_eq!(f.a_expr, f.b_expr);
                could_skip += 1;
            }
        }
        eprintln!("ESCROW_LOOKUPS id={id} open={} premise={} unique_open={} unique_premise={} keep={keep:?} bloom_extra={could_skip}",
            run.activation_counts[12], run.activation_counts[13], keys(12), keys(13));
        let a = &run.activation_counts;
        println!("ESCROW_TRACE id={id} levels={} exprs={} facts={} activations={} hashes={} words={} queries={} subst={substitutions:?} regions={a:?}",
            w.levels.len(), w.exprs.len(), w.facts.len(), a.iter().sum::<usize>(),
            run.hash_ops.len(), run.arena_words.len(), run.arena_queries.len());
    }
}


/// Start from an existing chain wallet. Exercise delivery, replay, payment,
/// pending migration and the hidden SLBC exit, excluding genesis admission.
#[test]
#[ignore = "proves the closed SLBC exit statement and a hidden step"]
fn sealed_slbc_escrow_upgrade() {
    use std::time::Instant;
    use std::io::{Read, Write};
    use std::process::{Command, Stdio};
    const CHILD: &str = "SSQ_SLBC_RECEIVER";
    let dir = std::env::var_os("PRAOD_EXPORT").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts"),
        std::path::PathBuf::from,
    );
    let ordinary = sealed_statements(&dir);
    assert!(Statements::read(&dir).unwrap().with_slbc_escrow().is_err());
    let mut s = sealed_statements(&dir).with_slbc_escrow().unwrap();
    assert_ne!(ordinary.digest(), s.digest());
    let state = Wallet { balances: [0; 2], ..rich() }.laid(&chain()).unwrap();
    let terms = Terms::new(wallet(), vec![NATIVE, 9], Store::Committed, REWARD, s.digest(), [0; 50], 0)
        .unwrap().beginning(chain(), &state).unwrap().0;
    let first = First { terms, by: chain(), state, admits: vec![] };
    if std::env::var_os(CHILD).is_some() {
        let mut envelope = Vec::new();
        std::io::stdin().read_to_end(&mut envelope).unwrap();
        packed_escrow(first, Some((&mut s, envelope)));
        println!("SLBC_CHECKED");
        return;
    }
    let start = Instant::now();
    let offer = s.escrow_offer(&dir, Payee { finder: bob().verifying_key().to_bytes(), salt: [22; 4], payout: KernelPayout::Above }).unwrap();
    let offer_us = start.elapsed().as_micros();
    let committee = EscrowCommittee::new();
    let start = Instant::now();
    let envelope = committee.seal(&s, &first.terms, offer);
    eprintln!("SLBC_ESCROW offer_us={offer_us} seal_us={} old_weight=48 new_weight=44 vmhwm_kib={}",
        start.elapsed().as_micros(), peak_kib());
    assert!(ordinary.escrow_offer(&dir, Payee::default()).is_err());
    // The receiver has no access to the factory's process-local verdicts.
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "solana_squared::agile::tests::sealed_slbc_escrow_upgrade", "--ignored", "--nocapture", "--test-threads=1"])
        .env(CHILD, "1")
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(&envelope).unwrap();
    let result = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(result.status.success() && stdout.contains("SLBC_CHECKED"), "{stdout}");
}

#[test]
fn slbc_exit_matches_receivers_statement() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts");
    let finder = bob().verifying_key().to_bytes();
    let (w, face) = escrow::witness(&dir, &finder).unwrap();
    let (run, _) = w.execute(&face).unwrap();
    assert!(w.bus_ports.is_empty());
    eprintln!("SLBC_WITNESS exprs={} facts={} activations={} hashes={} queries={}",
        w.exprs.len(), w.facts.len(), run.activation_counts.iter().sum::<usize>(), run.hash_ops.len(), run.arena_queries.len());
}

/// Diagnostic only. A conjunction is a single closed goal. All three
/// components must be proved in this witness, with no open proposition ports.
#[test]
#[ignore = "measure a monolithic cold theorem"]
fn escrow_cold_conjunction() {
    use crate::named_goal::name_theorem;
    use crate::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};
    use super::offers::AGILE_SHARDS;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts");
    let s = sealed_statements(&dir);
    let finder = bob().verifying_key().to_bytes();
    let spec = |id: &str| AGILE_SHARDS.iter().find(|z| z.id == id).unwrap().decl;
    let mut file = LeanExportFile::parse(&read(&dir, "zklean_agile_proofs.export").unwrap()).unwrap();
    let names = read(&dir, "zklean_agile.zlnames").unwrap();
    let env = HolographicExportEnv::from_zlface_and_export(s.env(), &names, &file).unwrap();
    let named = name_theorem(&mut file, spec("pareto_a_b"), &finder).unwrap();
    let and = file.constant("And", &[]).unwrap();
    let intro = file.constant("And.intro", &[]).unwrap();
    let mut goal = file.theorem_type(&named).unwrap();
    let mut term = file.constant(&named, &[]).unwrap();
    for part in ["migrate_a_b", "tree"] {
        let needed = file.theorem_type(spec(part)).unwrap();
        let val = file.constant(spec(part), &[]).unwrap();
        term = file.apply(intro, &[needed, goal, val, term]);
        goal = file.apply(and, &[needed, goal]);
    }
    let joint = "PanZk.ZkLean.AgileVerifier.Proofs.fullEscrowDeferral";
    file.add_theorem(joint, goal, term).unwrap();
    let started = std::time::Instant::now();
    let wit = ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, joint, &[], None, true).unwrap().witness;
    let both = |p, q| applied(id_of(&names, "And").unwrap(), vec![p, q]);
    let expected = both(s.of.admits(&wallet(), &tree()).unwrap(), both(
        s.of.migrates(&to_tree(), &chain(), &tree()).unwrap(),
        s.of.goals.named(s.of.pareto(&wallet(), &chain(), &tree(), &chain_to_tree()).unwrap(), &finder)));
    assert_eq!(wit.compute_goal_hash().unwrap(), term_hash(&expected, &BTreeSet::new()));
    assert!(wit.bus_ports.is_empty());
    eprintln!("ESCROW_COLD_CONJUNCTION exprs={} facts={} elapsed_us={} max={} fits={}", wit.exprs.len(),
        wit.facts.len(), started.elapsed().as_micros(), u16::MAX, u16::try_from(wit.exprs.len()).is_ok());
}
