// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the receiver of [`super`] takes and refuses, with real proofs of the spends.

use ed25519_dalek::{Signer as _, SigningKey};

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::Wallet;

use super::*;
use crate::solana_squared::partition_split::split_circuits;
use crate::solana_squared::shielded_note::{CIRCUITS, receive};
use crate::solana_squared::step::tx_of;

const INST: Root = [7; 4];
const TO: Root = [9; 4];
const P: BinZkProfile = BinZkProfile::Everyday80;

fn at() -> Key {
    wide(&[3, 1, 4, 1])
}

fn signer(i: u8) -> SigningKey {
    SigningKey::from_bytes(&[i; 32])
}

/// Lean `loan`: sets of 100 atoms, 50 of which are worth the number; the lender is owed 300.
fn loan() -> MarketKey {
    let signers = (1..4).map(|i| signer(i).verifying_key().to_bytes()).collect();
    MarketKey { basis: Basis::Waterfall { unit: 50, owed: vec![300] }, q: 100, signers, quorum: 3, opens: 1_000, deadline: 2_000, epoch_slots: 100_000 }
}

fn word(m: &Market, i: u16, number: u64) -> Word {
    Word { signer: i, number, signature: signer(i as u8 + 1).sign(&word_digest(&m.scope(), number)).to_bytes() }
}

/// Holder `i`: what spends its notes, and what finds them.
fn holder(i: usize) -> (Hash, Wallet) {
    let sk = [i as u8 + 40; 32];
    (sk, Wallet::from_seed(&[i as u8 + 1; 32], &pool5_pk_prf(&sk)))
}

/// An address of holder `i`.
fn address(i: usize) -> PayTo {
    let (_, w) = holder(i);
    w.address(&w.index(&[i as u8; 8]))
}

/// What holder `i` finds among `records`.
fn finds(i: usize, records: &[NoteRecord]) -> Vec<Owned> {
    let (sk, w) = holder(i);
    receive(&w, &sk, records).into_iter().map(|x| x.1).collect()
}

fn opening() -> Opening {
    Opening { exits: vec![], keys: vec![short(&at()), [5; 4]] }
}

fn tx_of_split(notes: &[NoteRecord], nonce: u64) -> Digest {
    wide(&tx_of(&split_salt(notes, nonce), &[], opening().keys.into_iter()))
}

/// A split with leg `i` for holder `i`, and what each finds.
fn split(m: &Market, sets: u64, nonce: u64) -> (Move, Digest, Vec<Owned>) {
    let s = m.splitting(sets, address, &[nonce as u8; 32]).unwrap();
    let proof = Box::new(s.prove(P, [nonce as u8 + 100; 32]).unwrap());
    let tx = tx_of_split(&s.records, nonce);
    let owned = (0..m.key.basis.legs()).map(|i| {
        let mine = finds(i, &s.records);
        assert_eq!((mine.len(), mine[0].note), (1, s.notes[i]));
        mine[0]
    });
    let owned = owned.collect();
    (Move::Split { sets, notes: s.records, proof, nonce, opening: opening() }, tx, owned)
}

/// The transaction that pays what leaves by `a` to whom it names, `lamports` of it.
fn tx_out(a: &Move, lamports: u64) -> Digest {
    let (Move::Merge { payout: p, .. } | Move::Redeem { payout: p, .. }) = a else { unreachable!() };
    match p.to {
        To::Above(to) => wide(&tx_of(&p.salt, &[Crossing::value(to, lamports)], [short(&at())].into_iter())),
        To::Here(to) => wide(&tx_of(&p.salt, &[], [short(&at()), to].into_iter())),
    }
}

fn statement(m: &Market, made: &Made, tx: Digest, slot: u64) -> LegStatement {
    let deltas = if made.moved == 0 { vec![] } else { vec![Delta { asset: NATIVE, delta: made.moved }] };
    LegStatement { tx, key: at(), nonce: 0, slot, before: m.state.commitment(), after: made.after.state.commitment(), deltas }
}

/// Take a move the receiver takes.
fn go(m: &mut Market, action: Move, tx: Digest, slot: u64) -> i64 {
    let made = m.leg(action, slot).unwrap();
    // A leg goes to its receivers as bytes, and a market to a node that comes late.
    let leg = MarketLeg::from_bytes(&made.leg.to_bytes()).unwrap();
    leg.verify(&INST, &statement(m, &made, tx, slot), P).unwrap();
    let back = Market::from_bytes(made.after.key.clone(), &INST, &short(&at()), &made.after.to_bytes()).unwrap();
    assert_eq!((back.state.commitment(), back.to_bytes()), (made.after.state.commitment(), made.after.to_bytes()));
    *m = back;
    made.moved
}

/// The tables of Lean `loan_table` and `forecast_table`, and every basis at many numbers.
#[test]
fn legs_are_paid_a_set_together() {
    let k = loan();
    let table = [(200, [75, 25]), (150, [100, 0]), (100, [100, 0]), (0, [100, 0])];
    table.iter().for_each(|(x, p)| assert_eq!(k.pays(&Outcome::Valid(*x)).unwrap(), p));
    assert_eq!(k.pays(&Outcome::Failure).unwrap(), [50, 50]);
    let forecast = Basis::Spline { cells: 4, width: 10, degree: 2 };
    assert_eq!(forecast.pays(1_000, 25).unwrap(), [0, 0, 125, 750, 125, 0]);

    let q = 999_999_937;
    let mut all = vec![
        Basis::Ranges { cuts: vec![10, 20, 20, 70] },
        Basis::Tranches { attach: vec![5, 5, 400_000_000, 2_000_000_000] },
        Basis::Waterfall { unit: 1_000_003, owed: vec![17, 90_000, u64::MAX / 1_000_003] },
        Basis::Escrow,
    ];
    all.extend((0..=MAX_DEGREE).map(|degree| Basis::Spline { cells: 5, width: 13, degree }));
    for b in &all {
        assert!(b.sound(q), "{b:?}");
        for x in (0..100).chain([399_999_999, q, u64::MAX]) {
            let p = b.pays(q, x).unwrap();
            assert_eq!((p.len(), p.iter().sum::<u64>()), (b.legs(), q), "{b:?} at {x}");
        }
    }
    (2..=MAX_LEGS).for_each(|n| assert_eq!(even(n, q).iter().sum::<u64>(), q));
    let not = [
        Basis::Ranges { cuts: vec![3, 2] },
        Basis::Spline { cells: 0, width: 1, degree: 2 },
        Basis::Spline { cells: 4, width: u64::MAX, degree: 4 },
        Basis::Waterfall { unit: 2, owed: vec![u64::MAX] },
    ];
    not.iter().for_each(|b| assert!(!b.sound(q) && b.pays(q, 1).is_none(), "{b:?}"));
}

#[test]
fn a_loan_from_its_first_set_to_its_last_note() {
    let mut m = Market::new(loan(), &INST, &short(&at()), 0);
    let (a, tx, mine) = split(&m, 20, 1);
    assert_eq!(go(&mut m, a, tx, 5), 2_000);
    let out = (To::Above(TO), 10);

    // Half of the sets leave before there is a price. What is left goes to holder 9.
    let (merge, records) = m.merge(&mine, 10, out, &address(9), P, [1; 32]).unwrap();
    let rest = finds(9, &records);
    assert_eq!(rest.iter().map(|o| (o.note.asset_id, o.note.amount)).collect::<Vec<_>>(), [0, 1].map(|i| (leg_asset(&m.scope(), i), 10)));
    let tx = tx_out(&merge, 990);
    assert_eq!(go(&mut m, merge, tx, 6), -1_000);
    assert_eq!(m.state.sets, 10);
    // Nothing is redeemed yet, and the merged notes are gone.
    let early = m.redeem(&rest[0], 0, 10, out, &address(9), P, [2; 32]).unwrap().0;
    assert!(m.leg(early, 7).is_err());
    let again = m.merge(&mine, 10, out, &address(9), P, [1; 32]).unwrap().0;
    assert!(m.leg(again, 7).is_err());

    // The lender sells three of its ten, which nobody sees; then the median of three says the price.
    let (sale, records) = m.pay(&rest[0], 3, &address(5), &address(9), P, [3; 32]).unwrap();
    let (sold, kept) = (finds(5, &records)[0], finds(9, &records)[0]);
    assert_eq!((sold.note.amount, kept.note.amount), (3, 7));
    let tx = wide(&tx_of(&spend_salt(&records), &[], [short(&at())].into_iter()));
    // Whoever passes the payment on cannot leave its records out: the spend is bound to them.
    let Move::Pay { spend, .. } = &sale else { unreachable!() };
    let bare = m.leg(Move::Pay { spend: spend.clone(), salt: spend_salt(&[]) }, 8).unwrap();
    let other = wide(&tx_of(&spend_salt(&[]), &[], [short(&at())].into_iter()));
    assert!(bare.leg.verify(&INST, &statement(&m, &bare, other, 8), P).is_err());
    assert_eq!(go(&mut m, sale, tx, 8), 0);
    let words = vec![word(&m, 0, 200), word(&m, 1, 90_000), word(&m, 2, 200)];
    go(&mut m, Move::Resolve { number: 200, words }, [0; 50], 1_500);

    // The lender's leg is worth 75 of 100 and the borrower's 25: each is paid whenever it comes, above or in an account of the ledger, and the hoard is then empty.
    let mut paid = 0;
    let here = (To::Here([5; 4]), 10);
    for (n, (o, leg, amount, worth, to)) in [(sold, 0, 3, 225, out), (rest[1], 1, 10, 250, here), (kept, 0, 7, 525, out)].into_iter().enumerate() {
        let r = m.redeem(&o, leg, amount, to, &address(9), P, [20 + n as u8; 32]).unwrap().0;
        let tx = tx_out(&r, worth - 10);
        assert_eq!(go(&mut m, r, tx, 9_000_000 + n as u64), -(worth as i64));
        paid += worth;
    }
    assert_eq!(paid, 1_000);
}

#[test]
fn a_receiver_takes_no_more_than_the_rules() {
    let mut m = Market::new(loan(), &INST, &short(&at()), 0);
    let (a, tx, mine) = split(&m, 4, 1);

    // A leg short; one twice; one more of a leg than was paid for; the legs in another order; and another market's: each with the proof its payer can make.
    type Edit = fn(&mut Splitting);
    let edits: [Edit; 5] = [
        |s| {
            s.notes.pop();
            s.records.pop();
            s.of.pop();
        },
        |s| { s.notes[1] = s.notes[0]; },
        |s| { s.notes[0].amount += 1; },
        |s| { s.notes.swap(0, 1); },
        |s| {
            s.scope[0] ^= 1;
            s.notes.iter_mut().enumerate().for_each(|(i, n)| n.asset_id = leg_asset(&s.scope, i));
        },
    ];
    let taken = |mut s: Splitting| {
        s.records.iter_mut().zip(&s.notes).for_each(|(r, n)| r.cm = n.commitment());
        let cms: Vec<Hash> = s.records.iter().map(|r| r.cm).collect();
        let proof = Box::new(s.proof(&cms, P, [3; 32])?);
        let tx = tx_of_split(&s.records, 1);
        let made = m.leg(Move::Split { sets: 4, notes: s.records, proof, nonce: 1, opening: opening() }, 5)?;
        made.leg.verify(&INST, &statement(&m, &made, tx, 5), P)
    };
    let good = || m.splitting(4, address, &[1; 32]).unwrap();
    taken(good()).unwrap();
    for (i, edit) in edits.into_iter().enumerate() {
        let mut bad = good();
        edit(&mut bad);
        assert!(taken(bad).is_err(), "edit {i}");
    }
    // Whoever passes the split on changes neither a commitment nor a record: the payer signed another transaction.
    let Move::Split { notes, .. } = &a else { unreachable!() };
    for byte in 0..3 {
        let mut other = notes.clone();
        match byte { 0 => other[1].kem[700] ^= 1, 1 => other[1].body[3] ^= 1, _ => other[1].cm[3] ^= 1 }
        assert_ne!(tx_of_split(&other, 1), tx);
        let mut b = a.clone();
        if let Move::Split { notes, .. } = &mut b { *notes = other }
        let made = m.leg(b, 5).unwrap();
        assert!(made.leg.verify(&INST, &statement(&m, &made, tx, 5), P).is_err());
    }
    let made = m.leg(a.clone(), 5).unwrap();
    assert!(made.leg.verify(&INST, &statement(&m, &made, [8; 50], 5), P).is_err());
    let mut cheap = statement(&m, &made, tx, 5);
    cheap.deltas[0].delta -= 1;
    assert!(made.leg.verify(&INST, &cheap, P).is_err());
    go(&mut m, a, tx, 5);

    // Words: too few, one signer twice, not the median, another market's, too early and too late.
    let try_ = |m: &Market, number, words: Vec<Word>, slot| {
        let made = m.leg(Move::Resolve { number, words }, slot)?;
        made.leg.verify(&INST, &statement(m, &made, [0; 50], slot), P)
    };
    let good = vec![word(&m, 0, 200), word(&m, 1, 210), word(&m, 2, 90_000)];
    let other = Market::new(loan(), &INST, &[1; 4], 0);
    assert!(try_(&m, 200, good[..2].to_vec(), 1_500).is_err());
    assert!(try_(&m, 210, vec![good[0], good[1], good[1]], 1_500).is_err());
    assert!(try_(&m, 200, good.clone(), 1_500).is_err() && try_(&m, 90_000, good.clone(), 1_500).is_err());
    assert!(try_(&m, 210, vec![good[0], word(&other, 1, 210), good[2]], 1_500).is_err());
    assert!(try_(&m, 210, good.clone(), 999).is_err() && try_(&m, 210, good.clone(), 2_000).is_err());
    try_(&m, 210, good.clone(), 1_999).unwrap();
    // Nobody says so before the deadline.
    assert!(m.leg(Move::Unwind, 1_999).is_err());
    go(&mut m, Move::Unwind, [0; 50], 2_000);
    assert!(try_(&m, 210, good, 1_999).is_err() && m.leg(Move::Unwind, 2_001).is_err());

    // No oracle: each leg has half. A note is redeemed as its own leg, for its own amount, to who its owner named, once.
    let out = (To::Above(TO), 0);
    let (r, _) = m.redeem(&mine[0], 0, 4, out, &address(0), P, [2; 32]).unwrap();
    let Move::Redeem { spend, payout, .. } = &r else { unreachable!() };
    let lie = |leg, amount, payout: Payout, paid| {
        let action = Move::Redeem { leg, amount, spend: spend.clone(), payout };
        let tx = tx_out(&action, paid);
        let made = m.leg(action, 2_500)?;
        made.leg.verify(&INST, &statement(&m, &made, tx, 2_500), P)
    };
    assert!(lie(1, 4, *payout, 200).is_err());
    assert!(lie(0, 5, *payout, 250).is_err());
    assert!(lie(0, 4, *payout, 201).is_err());
    let others = [Payout { to: To::Above([6; 4]), ..*payout }, Payout { to: To::Here(TO), ..*payout }, Payout { salt: [1; 4], ..*payout }];
    others.into_iter().for_each(|p| assert!(lie(0, 4, p, 200).is_err(), "{p:?}"));
    lie(0, 4, *payout, 200).unwrap();
    let tx = tx_out(&r, 200);
    assert_eq!(go(&mut m, r.clone(), tx, 2_500), -200);
    assert!(m.leg(r, 2_501).is_err());
    let (r, _) = m.redeem(&mine[1], 1, 4, out, &address(1), P, [4; 32]).unwrap();
    let tx = tx_out(&r, 200);
    assert_eq!(go(&mut m, r, tx, 3_000), -200);
}

/// The digests that a wallet has, which holds no circuit.
#[test]
fn the_key_names_the_circuits() {
    let splits = split_circuits().each_ref().map(|c| *c.digest50());
    assert!(CIRCUITS[0] == *spend_circuit().digest50() && splits == SPLITS, "{splits:?}");
}

/// Markets of 2, 5, 7 and 32 legs, one for each circuit: every holder finds its own leg and nobody else's, and what is published has no owner and no salt in it.
#[test]
fn a_split_says_whose_its_notes_are_to_their_owners_alone() {
    for (legs, circuit) in [2usize, 5, 7, 32].into_iter().zip(SIZES) {
        let key = MarketKey { basis: Basis::Ranges { cuts: (1..legs as u64).collect() }, ..loan() };
        let mut m = Market::new(key, &INST, &short(&at()), 0);
        let (a, tx, mine) = split(&m, 9, 2);
        let Move::Split { notes, proof, .. } = &a else { unreachable!() };
        let proof = proof.to_bytes();
        println!("a split of {legs} legs, in {circuit} places: a proof of {} bytes, and {} of records", proof.len(), notes.len() * (32 + 40 + notes[0].kem.len()));
        let made = m.leg(a.clone(), 5).unwrap();
        let seen: Vec<u8> = notes.iter().flat_map(|n| [&n.cm[..], &n.body, &n.kem[..]].concat()).chain(proof).chain(made.leg.to_bytes()).collect();
        let told = format!("{a:?}");
        for o in &mine {
            for secret in [&o.note.owner_root[..], &o.note.salt[..], &o.guard, &o.key] {
                assert!(!seen.windows(8).any(|w| w == &secret[..8]));
                assert!(!told.contains(&format!("{:?}", &secret[..8]).trim_matches(['[', ']']).to_string()));
            }
        }
        assert_eq!(finds(legs, notes).len(), 0);
        assert_eq!(go(&mut m, a, tx, 5), 900);
    }
}
