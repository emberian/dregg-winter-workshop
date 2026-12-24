// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the receiver of [`super`] takes and refuses, with real proofs of the spends.

use ed25519_dalek::{Signer as _, SigningKey};

use super::*;
use crate::solana_squared::shielded_note::owner_of;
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

/// Who owns the note of leg `i`: its key, no guardian, and a salt.
fn own(i: usize) -> (Hash, [u8; 24]) {
    ([i as u8 + 40; 32], [i as u8 + 1; 24])
}

fn owned(note: DrgPool5Note, i: usize) -> Owned {
    Owned { note, key: own(i).0, guard: [0; 32] }
}

fn split(m: &Market, sets: u64, nonce: u64) -> (Move, Digest, Vec<DrgPool5Note>) {
    let notes = m.set(sets, |i| {
        let mut salt = own(i).1;
        salt[9] = nonce as u8;
        (owner_of(&own(i).0, &[0; 32]), salt)
    });
    let opening = Opening { exits: vec![], keys: vec![short(&at()), [5; 4]] };
    let tx = wide(&tx_of(&shield_salt(&notes, nonce), &opening.exits, opening.keys.iter().copied()));
    (Move::Split { sets, notes: notes.clone(), nonce, opening }, tx, notes)
}

fn tx_out(lamports: u64, p: &Payout) -> Digest {
    wide(&tx_of(&p.salt, &[Crossing::value(p.to, lamports)], [short(&at())].into_iter()))
}

fn statement(m: &Market, made: &Made, tx: Digest, slot: u64) -> LegStatement {
    let deltas = if made.moved == 0 { vec![] } else { vec![Delta { asset: NATIVE, delta: made.moved }] };
    LegStatement { tx, key: at(), nonce: 0, slot, before: m.state.commitment(), after: made.after.state.commitment(), deltas }
}

/// Take a move the receiver takes.
fn go(m: &mut Market, action: Move, tx: Digest, slot: u64) -> i64 {
    let made = m.leg(action, slot).unwrap();
    made.leg.verify(&INST, &statement(m, &made, tx, slot), P).unwrap();
    *m = made.after;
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
    let (a, tx, notes) = split(&m, 20, 1);
    assert_eq!(go(&mut m, a, tx, 5), 2_000);
    let out = Payout { to: TO, fee: 10, salt: [1; 4] };

    // Half of the sets leave before there is a price.
    let mine: Vec<Owned> = notes.iter().enumerate().map(|(i, n)| owned(*n, i)).collect();
    let merge = m.merge(&mine, 10, out, [77; 24], P, [1; 32]).unwrap();
    let rest: Vec<Owned> = mine.iter().enumerate().map(|(i, o)| {
        let mut salt = [77; 24];
        salt[1] ^= i as u8;
        Owned { note: Market::change(o, 10, salt).unwrap()[0], ..*o }
    }).collect();
    assert_eq!(go(&mut m, merge, tx_out(990, &out), 6), -1_000);
    assert_eq!(m.state.sets, 10);
    // Nothing is redeemed yet, and the merged notes are gone.
    let early = m.redeem(&rest[0], 0, 10, out, [5; 24], P, [2; 32]).unwrap();
    assert!(m.leg(early, 7).is_err());
    let again = m.merge(&mine, 10, out, [78; 24], P, [1; 32]).unwrap();
    assert!(m.leg(again, 7).is_err());

    // The lender sells three of its ten, which nobody sees; then the median of three says the price.
    let buyer: (Hash, [u8; 24]) = ([90; 32], [91; 24]);
    let sale = m.pay(&rest[0], 3, (owner_of(&buyer.0, &[0; 32]), buyer.1), [6; 24], [2; 4], P, [3; 32]).unwrap();
    let tx = wide(&tx_of(&[2; 4], &[], [short(&at())].into_iter()));
    assert_eq!(go(&mut m, sale, tx, 8), 0);
    let words = vec![word(&m, 0, 200), word(&m, 1, 90_000), word(&m, 2, 200)];
    go(&mut m, Move::Resolve { number: 200, words }, [0; 50], 1_500);

    // The lender's leg is worth 75 of 100 and the borrower's 25: each is paid whenever it comes, and the hoard is then empty.
    let kept = Owned { note: Market::change(&rest[0], 3, [6; 24]).unwrap()[0], ..rest[0] };
    let sold = Owned { note: DrgPool5Note::standard(kept.note.asset_id, 3, owner_of(&buyer.0, &[0; 32]), buyer.1), key: buyer.0, guard: [0; 32] };
    let mut paid = 0;
    for (n, (o, leg, amount, worth)) in [(sold, 0, 3, 225), (rest[1], 1, 10, 250), (kept, 0, 7, 525)].into_iter().enumerate() {
        let r = m.redeem(&o, leg, amount, out, [20 + n as u8; 24], P, [9; 32]).unwrap();
        assert_eq!(go(&mut m, r, tx_out(worth - out.fee, &out), 9_000_000 + n as u64), -(worth as i64));
        paid += worth;
    }
    assert_eq!(paid, 1_000);
}

#[test]
fn a_receiver_takes_no_more_than_the_rules() {
    let mut m = Market::new(loan(), &INST, &short(&at()), 0);
    let (a, tx, notes) = split(&m, 4, 1);

    // A leg short, a leg twice, more of one than was paid for, and notes the payer did not sign for.
    type Edit = fn(&mut Vec<DrgPool5Note>);
    let edits: [Edit; 3] = [|n| drop(n.pop()), |n| n[1] = n[0], |n| n[0].amount += 1];
    for edit in edits {
        let (_, _, mut bad) = split(&m, 4, 1);
        edit(&mut bad);
        let opening = Opening { exits: vec![], keys: vec![short(&at()), [5; 4]] };
        let tx = wide(&tx_of(&shield_salt(&bad, 1), &[], opening.keys.iter().copied()));
        let made = m.leg(Move::Split { sets: 4, notes: bad, nonce: 1, opening }, 5).unwrap();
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
    let out = Payout { to: TO, fee: 0, salt: [1; 4] };
    let lender = owned(notes[0], 0);
    let r = m.redeem(&lender, 0, 4, out, [5; 24], P, [2; 32]).unwrap();
    let Move::Redeem { spend, .. } = &r else { unreachable!() };
    let lie = |leg, amount, payout: Payout, tx| {
        let made = m.leg(Move::Redeem { leg, amount, spend: spend.clone(), payout }, 2_500)?;
        made.leg.verify(&INST, &statement(&m, &made, tx, 2_500), P)
    };
    let thief = Payout { to: [6; 4], ..out };
    assert!(lie(1, 4, out, tx_out(200, &out)).is_err());
    assert!(lie(0, 5, out, tx_out(250, &out)).is_err());
    assert!(lie(0, 4, thief, tx_out(200, &thief)).is_err());
    assert!(lie(0, 4, out, tx_out(201, &out)).is_err());
    lie(0, 4, out, tx_out(200, &out)).unwrap();
    assert_eq!(go(&mut m, r.clone(), tx_out(200, &out), 2_500), -200);
    assert!(m.leg(r, 2_501).is_err());
    assert_eq!(go_other(&mut m, &owned(notes[1], 1), out), -200);
}

fn go_other(m: &mut Market, o: &Owned, out: Payout) -> i64 {
    let r = m.redeem(o, 1, 4, out, [15; 24], P, [4; 32]).unwrap();
    go(m, r, tx_out(200, &out), 3_000)
}
