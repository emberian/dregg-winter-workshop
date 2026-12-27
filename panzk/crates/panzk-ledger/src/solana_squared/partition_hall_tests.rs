// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hall of a market of claims, with real proofs: legs that are bought without a seller, sold again and paid, until the account has only what was burned.

use panzk_unimodular_clearing::ticket::Ticket;

use super::*;

const FEE: u64 = 1;

/// Lean `loan`, with a hall whose prices are parts of a hundred of a set, and one more for whoever would have a leg at any price, a batch every ten slots.
fn traded() -> MarketKey {
    MarketKey { hall: Some(HallTerms { lot: 1, level: 1, levels: 102, start: 0, open: 10, clear: 1_000 }), ..loan() }
}

/// Holder `i`'s order, and its deposit.
fn order(m: &Market, i: u8, batch: u64, sell: bool, basket: (u8, u8), limit: u64, lots: u64) -> (Terms, Deposit) {
    let t = Ticket { batch, limit, lots, sell, basket, owner: signer(i).verifying_key().to_bytes(), salt: [i ^ batch as u8; 24] };
    t.open(&partition_hall::market(&m.key).unwrap()).unwrap()
}

fn bid(m: &mut Market, i: u8, batch: u64, leg: u8, limit: u64, lots: u64) -> (Hash, i64) {
    let (terms, deposit) = order(m, i, batch, false, (leg, leg), limit, lots);
    let tx = wide(&tx_of(&short(&ticket::pay_in(&at(), &[deposit], None, 1)), &[], opening().keys.into_iter()));
    let moved = go(m, Move::Bid { deposit, terms, nonce: 1, opening: opening() }, tx, batch * 10);
    (deposit.commitment(&partition_hall::market(&m.key).unwrap()), moved)
}

fn alone(salt: &Root) -> Digest {
    wide(&tx_of(salt, &[], [short(&at())].into_iter()))
}

/// Holder `i` takes the deposit `name` out: what it paid, and the notes it found.
fn take_out(m: &mut Market, i: u8, name: Hash, slot: u64) -> (i64, Vec<Owned>) {
    let (_, money, legs) = m.comes_to(&name, slot).unwrap();
    let s = Splitting::new(m.scope(), legs.clone(), |_| address(i.into()), &[i; 32]).unwrap();
    let proof = (!legs.is_empty()).then(|| Box::new(s.prove(P, [i; 32]).unwrap()));
    let salt = take_salt(&name, &s.records);
    let to = (money != 0).then_some((To::Above(TO), FEE));
    let tx = if money == 0 { alone(&salt) } else { wide(&tx_of(&salt, &[Crossing::value(TO, money - FEE)], [short(&at())].into_iter())) };
    let sign = |k: u8| signer(k).sign(&take_digest(&m.scope(), &tx, &name)).to_bytes();
    let action = |signature, notes: &[NoteRecord]| Move::Take { name, notes: notes.to_vec(), proof: proof.clone(), to, signature };
    // Neither somebody else, nor whoever passes it on with another record.
    let refused = |a: Move| {
        let made = m.leg(a, slot).unwrap();
        made.leg.verify(&INST, &statement(m, &made, tx, slot), &Seen::default(), P).unwrap_err()
    };
    refused(action(sign(i + 1), &s.records));
    if !s.records.is_empty() {
        let mut other = s.records.clone();
        other[0].body[0] ^= 1;
        refused(action(sign(i), &other));
    }
    let paid = go(m, action(sign(i), &s.records), tx, slot);
    (paid, finds(i.into(), &s.records))
}

fn clear(m: &mut Market, batch: u64) -> Resolution {
    let r = m.clearing(batch).unwrap();
    assert_eq!(r.prices.iter().sum::<i64>(), 100, "the legs' prices are a set's: {r:?}");
    assert_eq!(go(m, Move::Clear { resolution: r.clone() }, [0; 50], batch * 10 + 10), 0);
    r
}

#[test]
fn a_loan_is_made_by_two_who_never_met_and_what_nobody_took_is_burned() {
    let mut m = Market::new(traded(), &INST, &short(&at()), 0);
    let mut port = 0;
    // A lender pays up to 80 for its leg and a borrower up to 30 for the other. Nobody sells: the batch makes five sets.
    let (lender, a) = bid(&mut m, 1, 0, 0, 80, 5);
    let (borrower, b) = bid(&mut m, 2, 0, 1, 30, 5);
    assert_eq!((a, b), (400, 150));
    port += a + b;
    // Not before the batch has closed, and not without one of them.
    let r = m.clearing(0).unwrap();
    assert!(m.leg(Move::Clear { resolution: r.clone() }, 9).is_err());
    let mut without = r.clone();
    without.listed.pop();
    assert!(m.leg(Move::Clear { resolution: without }, 10).is_err());
    let mut dear = r;
    dear.prices[0] += 1;
    assert!(m.leg(Move::Clear { resolution: dear }, 10).is_err());
    let r = clear(&mut m, 0);
    assert_eq!((r.sets, m.state.sets), (5, 5));
    let (paid, lent) = take_out(&mut m, 1, lender, 11);
    assert_eq!((paid, lent[0].note.asset_id, lent[0].note.amount), (-(400 - 5 * r.prices[0]), leg_asset(&m.scope(), 0), 5));
    port += paid;
    let (paid, borrowed) = take_out(&mut m, 2, borrower, 12);
    port += paid;
    assert_eq!(port, 500, "what the account has is the sets'");

    // Later the borrower sells two of its leg, by a proof that says of no note that it was the borrower's; and a third buys them.
    let (terms, deposit) = order(&m, 2, 2, true, (1, 1), 10, 2);
    let (offer, left) = m.offer(&borrowed, deposit, terms, &address(2), P, [5; 32]).unwrap();
    let Move::Offer { salt, spends, .. } = &offer else { unreachable!() };
    let tx = alone(salt);
    // For another order the same spend is none.
    let (t2, d2) = order(&m, 3, 2, true, (1, 1), 10, 2);
    let stolen = m.leg(Move::Offer { deposit: d2, terms: t2, spends: spends.clone(), salt: *salt }, 20).unwrap();
    assert!(stolen.leg.verify(&INST, &statement(&m, &stolen, tx, 20), &Seen::default(), P).is_err());
    assert_eq!(go(&mut m, offer, tx, 20), 0);
    let sold = deposit.commitment(&partition_hall::market(&m.key).unwrap());
    let (third, paid) = bid(&mut m, 3, 2, 1, 40, 2);
    port += paid;
    let r = clear(&mut m, 2);
    assert_eq!((r.sets, m.state.sets), (0, 5));
    let (paid, none) = take_out(&mut m, 2, sold, 31);
    assert_eq!((paid, none.len()), (-2 * r.prices[1], 0));
    port += paid;
    let (paid, bought) = take_out(&mut m, 3, third, 32);
    port += paid;
    assert_eq!((port, bought[0].note.amount), (500, 2));

    // Somebody would have the lender's leg at any price, and pays the whole of a set and no more. The other leg finds nobody for nothing, and is stranded.
    let (whole, paid) = bid(&mut m, 4, 4, 0, 101, 3);
    port += paid;
    let r = clear(&mut m, 4);
    assert_eq!((r.prices.clone(), r.sets, m.state.hall.as_ref().unwrap().stranded.clone()), (vec![100, 0], 3, vec![0, 3]));
    // Not before there is an outcome.
    assert!(m.leg(Move::Burn { leg: 1 }, 50).is_err());
    let (paid, rest) = take_out(&mut m, 4, whole, 51);
    port += paid;
    assert_eq!((paid, port), (-3, 800));

    // The outcome. No order comes in any more; everybody is paid, and what is stranded is burned.
    let (seen, shown) = history();
    let says = m.resolve(shown[..4].to_vec(), &INST, &seen).unwrap();
    go(&mut m, says, [0; 50], 1_500);
    let (terms, deposit) = order(&m, 1, 150, false, (0, 0), 50, 1);
    assert!(m.leg(Move::Bid { deposit, terms, nonce: 1, opening: opening() }, 1_501).is_err());
    let kept = finds(2, &left);
    for (o, leg, worth) in [(lent[0], 0, 375), (kept[0], 1, 75), (bought[0], 1, 50), (rest[0], 0, 225)] {
        let r = m.redeem(&o, leg, o.note.amount, (To::Above(TO), FEE), &address(9), P, [60; 32]).unwrap().0;
        let tx = tx_out(&r, worth - FEE);
        port += go(&mut m, r, tx, 1_600);
    }
    assert_eq!(port, 75);
    // Three of the borrower's leg, 25 each. No receiver takes a burn that pays them out, to anybody.
    let burn = || Move::Burn { leg: 1 };
    let made = m.leg(burn(), 1_601).unwrap();
    let mut pays = statement(&m, &made, [0; 50], 1_601);
    pays.deltas[0].delta = -75;
    assert!(made.leg.verify(&INST, &pays, &history().0, P).is_err());
    let before = m.clone();
    port += go(&mut m, burn(), [0; 50], 1_601);
    let hall = m.state.hall.as_ref().unwrap();
    assert_eq!((port, hall.burned, hall.stranded.clone()), (75, 75, vec![0, 0]), "the account has what was burned, for good");
    assert_eq!((m.leaves(), m.spent(), m.state.sets, &hall.book), (before.leaves(), before.spent(), before.state.sets, &before.state.hall.as_ref().unwrap().book));
    assert_ne!(m.state.commitment(), before.state.commitment());
    // Once, and only of a leg that has some.
    assert!([0, 1, 2].iter().all(|leg| m.leg(Move::Burn { leg: *leg }, 1_602).is_err()));
}

/// Whoever has a set can sell it whole: with nobody else there the market takes it back at its price.
#[test]
fn a_set_for_sale_goes_back_to_the_market() {
    let mut m = Market::new(traded(), &INST, &short(&at()), 0);
    let s = m.splitting(4, |_| address(6), &[1; 32]).unwrap();
    let proof = Box::new(s.prove(P, [2; 32]).unwrap());
    let tx = tx_of_split(&s.records, 3);
    let mine = finds(6, &s.records);
    assert_eq!(go(&mut m, Move::Split { sets: 4, notes: s.records, proof, nonce: 3, opening: opening(), with: vec![] }, tx, 0), 400);
    let (terms, deposit) = order(&m, 6, 0, true, (0, 1), 90, 4);
    let (offer, _) = m.offer(&mine, deposit, terms, &address(6), P, [5; 32]).unwrap();
    let Move::Offer { salt, .. } = &offer else { unreachable!() };
    let tx = alone(salt);
    go(&mut m, offer, tx, 1);
    let r = clear(&mut m, 0);
    assert_eq!((r.sets, m.state.sets), (-4, 0));
    let name = deposit.commitment(&partition_hall::market(&m.key).unwrap());
    assert_eq!(take_out(&mut m, 6, name, 11).0, -400);
}

/// A deposit whose batch nobody resolved goes back, legs as notes.
#[test]
fn a_late_deposit_leaves_as_it_came() {
    let mut m = Market::new(traded(), &INST, &short(&at()), 0);
    let (name, paid) = bid(&mut m, 7, 0, 1, 20, 2);
    assert_eq!(paid, 40);
    assert!(m.comes_to(&name, 1_009).is_err());
    assert_eq!(take_out(&mut m, 7, name, 1_010).0, -40);
}
