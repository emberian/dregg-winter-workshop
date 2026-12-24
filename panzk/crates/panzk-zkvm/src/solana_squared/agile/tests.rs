// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::{Delta, solana_key};
use super::probe::{CONSERVES, EXITS, GUARDS, WITHIN};
use super::*;

fn owner() -> SigningKey {
    SigningKey::from_bytes(&[7; 32])
}

fn key_of(k: &SigningKey) -> Cell {
    Cell::from_be_bytes(&k.verifying_key().to_bytes())
}

fn terms(reward: u64) -> Terms {
    let first = Held { root: root(&Production, &chain().com, &Wallet { balances: [0; 2], ..rich() }.laid(&chain()).unwrap()).unwrap(), by: chain(), bounty: 0 };
    Terms::new(wallet(), vec![NATIVE, 9], reward, [3; 50], first.commitment(), 0).unwrap()
}

/// An account begins empty, under the verifier and in the state that its address names.
#[test]
fn an_account_begins_as_its_terms_say() {
    let state = |balances| Wallet { balances, ..rich() }.laid(&chain()).unwrap();
    let f = First { terms: terms(0), by: chain(), state: state([0; 2]), admits: vec![1, 2] };
    assert_eq!(f.held().unwrap().commitment(), f.terms.first);
    assert_eq!(First::from_bytes(&f.to_bytes()), Some(f.clone()));
    let bad = backdoors().remove(1).by;
    assert!(First { by: bad, ..f.clone() }.held().unwrap_err().contains("not how the terms say"));
    assert!(First { state: state([1, 0]), ..f }.held().unwrap_err().contains("begins with something"));
}

fn rich() -> Wallet {
    Wallet { balances: [1_000, 20], key: key_of(&owner()) }
}

fn held(w: &Wallet, by: Impl) -> (Held, Vec<Cell>) {
    let state = w.laid(&by).unwrap();
    (Held { root: root(&Production, &by.com, &state).unwrap(), by, bounty: 0 }, state)
}

fn all() -> [Impl; 3] {
    [chain(), tree(), fold()]
}

const CTX: Cell = Cell([9, 9, 9, 9]);

/// The account after `m`, if the verifier in force takes it in the context [`CTX`].
fn taken_(now: &Held, t: &Terms, state: &[Cell], m: &Move) -> Result<After, String> {
    let a = now.after(t, state, m)?;
    now.takes(m, a.held.root, CTX).map(|()| a)
}

fn why(r: Result<After, String>) -> String {
    r.err().expect("refused")
}

#[test]
fn a_verifier_is_its_bytes() {
    for i in all().into_iter().chain(backdoors().into_iter().map(|b| b.by)) {
        let b = impl_bytes(&i);
        assert_eq!(impl_of(&b), Some(i.clone()));
        assert!(writable(&i));
        for n in 0..b.len() {
            assert_eq!(impl_of(&b[..n]), None, "a prefix is no verifier");
        }
        assert_eq!(impl_of(&[&b[..], &[0]].concat()), None);
    }
    for m in [to_tree(), to_chain(), stay()] {
        assert_eq!(mig_of(&mig_bytes(&m)), Some(m));
    }
    let (t, mut w) = (terms(4), vec![]);
    t.write(&mut w);
    assert_eq!(Terms::read(&mut &w[..]), Some(t));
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
        let a = now.after(&t, &state, &m).unwrap();
        assert_eq!((a.gains, a.needs), (vec![(NATIVE, 0)], vec![(2, w.key)]), "nothing moves, and the holder signs");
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
        let (Move::Step { proof, .. }, Move::Step { inn, out, state: s5, proof: p5, .. }) = (one, five) else { unreachable!() };
        let mut p5 = p5;
        p5[0][6..].copy_from_slice(&proof[0][6..]);
        assert!(why(taken_(&now, &t, &state, &Move::Step { inn, out, state: s5, proof: p5})).contains("does not take"));
        // A root that nobody can open, and a state that is not the one before.
        let (_, m) = rich().step(&by, [5, 0], [0; 2], None, None).unwrap();
        assert!(why(now.after(&t, &[Cell::ONE; 3], &m)).contains("not the state"));
        let Move::Step { inn, out, proof, .. } = m else { unreachable!() };
        assert!(why(taken_(&now, &t, &state, &Move::Step { inn, out, proof, state: vec![Cell::ONE; 3]})).contains("does not take"));
    }
}

/// A lamport more in one place and less in another must not pass the protocol that adds the equations up.
#[test]
fn the_two_rounds_do_not_mix_the_assets() {
    let (t, by) = (terms(0), fold());
    let (now, state) = held(&rich(), by.clone());
    let to = Wallet { balances: [rich().balances[0] + 1, rich().balances[1] - 1], ..rich() };
    let state_ = to.laid(&by).unwrap();
    let m = Move::Step { inn: vec![Cell::ZERO; 3], out: vec![Cell::ZERO; 3], state: state_, proof: vec![rich().message(&to, [Cell::ZERO; 2]), vec![], vec![]]};
    assert!(why(taken_(&now, &t, &state, &m)).contains("does not take"));
}

#[test]
fn a_replacement_that_changes_the_money_has_no_proof() {
    let t = terms(0);
    let (now, state) = held(&rich(), chain());
    let more = Wallet { balances: [1_001, 20], ..rich() };
    let Some(Move::Replace { next, by, proof, .. }) = rich().replace(&now.by, &tree()) else { unreachable!() };
    let m = Move::Replace { next, by, state: more.laid(&tree()).unwrap(), proof, admits: vec![], carries: vec![], holders: vec![] };
    assert!(why(now.after(&t, &state, &m)).contains("change of layout"));
}

fn leg(t: &Terms, before: &Held, state: &[Cell], action: Move, tx: u8) -> (AgileLeg, LegStatement) {
    let a = before.after(t, state, &action).unwrap();
    let deltas = a.gains.iter().map(|(asset, d)| Delta { asset: *asset, delta: *d as i64 }).collect();
    let st = LegStatement { tx: [tx; 50], key: solana_key(&[3; 32]), nonce: 4, slot: 8, before: before.commitment(), after: a.held.commitment(), deltas };
    (AgileLeg { terms: t.clone(), before: before.clone(), state: state.to_vec(), action }, st)
}

/// A verifier's signature is over the context, and the context is the ledger's leg with its transaction.
#[test]
fn a_payment_goes_to_whom_its_holder_named() {
    let t = terms(0);
    for by in all() {
        let (now, state) = held(&rich(), by.clone());
        let check = |l: &AgileLeg, st: &LegStatement| l.check(None, &|d| *d, st, &st.digest());
        let step = |h| rich().step(&by, [0; 2], [30, 0], None, h).unwrap().1;
        let (l, st) = leg(&t, &now, &state, step(None), 1);
        assert!(check(&l, &st).unwrap_err().contains("does not take"));
        let l = AgileLeg { action: step(Some((&owner(), context(&st.digest())))), ..l };
        check(&l, &st).unwrap();
        assert_eq!(AgileLeg::from_bytes(&l.to_bytes()), Some(l.clone()));
        // The same step and signature in a transaction that pays somebody else, and once more when the state is back.
        for other in [LegStatement { tx: [2; 50], ..st.clone() }, LegStatement { nonce: 5, ..st.clone() }] {
            assert!(check(&l, &other).unwrap_err().contains("does not take"));
        }
        let mut lie = st.clone();
        lie.deltas[0].delta += 1;
        assert!(check(&l, &lie).unwrap_err().contains("does not move"));
        // What comes in needs nobody.
        let (l, st) = leg(&t, &now, &state, rich().step(&by, [9, 0], [0; 2], None, None).unwrap().1, 1);
        check(&l, &st).unwrap();
        // A replacement has its holder's signature, and then lacks only its certificates.
        let (mut l, st) = leg(&t, &now, &state, rich().replace(&by, &fold()).unwrap(), 1);
        assert_eq!(AgileLeg::from_bytes(&l.to_bytes()), Some(l.clone()));
        assert!(check(&l, &st).unwrap_err().contains("holder of the key at port 2"));
        if let Move::Replace { holders, .. } = &mut l.action {
            *holders = vec![(2, owner().sign(&st.digest()).to_bytes())];
        }
        assert_eq!(check(&l, &st).unwrap_err(), "no statements about verifiers");
    }
}

#[test]
fn fewer_steps_are_paid_for_and_need_no_holder() {
    let s = all().map(|i| steps(&i.code));
    println!("steps: chain {}, tree {}, two rounds {}", s[0], s[1], s[2]);
    assert!(s[1] < s[0] && s[1] < s[2]);
    let t = terms(100);
    let (mut now, state) = held(&rich(), chain());
    now = now.after(&t, &state, &Move::Fund { bounty: 1_000_000 }).unwrap().held;
    let a = now.after(&t, &state, &rich().replace(&chain(), &tree()).unwrap()).unwrap();
    let prize = 100 * (s[0] - s[1]) as u64;
    assert_eq!((a.gains, a.needs, a.held.bounty), (vec![(NATIVE, -(prize as i128))], vec![], 1_000_000 - prize));
    // One that costs more is for the holder to want, and earns nothing.
    let a = now.after(&t, &state, &rich().replace(&chain(), &fold()).unwrap()).unwrap();
    assert_eq!((a.gains, a.needs), (vec![(NATIVE, 0)], vec![(2, rich().key)]));
    // Without a reward in the terms the holder signs every one.
    assert_eq!(now.after(&terms(0), &state, &rich().replace(&chain(), &tree()).unwrap()).unwrap().needs.len(), 1);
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
