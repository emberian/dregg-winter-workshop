// SPDX-License-Identifier: AGPL-3.0-or-later
//! A cell from its ask to its last note, with real proofs, and what its receiver refuses.

use dsig_dark_coord::dark_dispatch::{Custodian, Limits, Payee, PieceSum, Plant, Provider, collect};
use dsig_field::rng::XofRng;

use super::*;
use crate::solana_squared::credentials::{Credential, CredentialPolicy, Issuer, Presentation, present};
use crate::solana_squared::shielded_note::owner_of;
use crate::solana_squared::step::tx_of;

const INST: Root = [7; 4];
const P: BinZkProfile = BinZkProfile::Everyday80;
const GRID: Shape = Shape { periods: 4, buses: 3 };
const FIVE: Committee = Committee { threshold: 3, seats: 5 };
const PRICES: [u16; 12] = [5; 12];

fn at() -> Key {
    wide(&[2, 7, 1, 8])
}

fn out_tx(to: Root, lamports: u64, salt: Root) -> Digest {
    wide(&tx_of(&salt, &[Crossing::value(to, lamports)], [short(&at())].into_iter()))
}

fn statement(c: &Cell, m: &Made, tx: Digest, slot: u64) -> LegStatement {
    let deltas = if m.moved == 0 { vec![] } else { vec![Delta { asset: NATIVE, delta: m.moved }] };
    LegStatement { tx, key: at(), nonce: 0, slot, before: c.state.commitment(), after: m.after.state.commitment(), deltas }
}

fn tried(c: &Cell, a: Move, tx: Digest, slot: u64) -> Result<Made, String> {
    let m = c.leg(a, slot)?;
    m.leg.verify(&INST, &statement(c, &m, tx, slot), P)?;
    Ok(m)
}

fn go(c: &mut Cell, a: Move, tx: Digest, slot: u64) -> i64 {
    let m = tried(c, a, tx, slot).unwrap();
    *c = m.after;
    m.moved
}

/// Four periods and three buses, and any three custodians of five: a unit at bus 0 in the first period and the third, one at bus 2 in the second, two in the last.
fn key(issuer: &Issuer) -> CellKey {
    let policy = CredentialPolicy {
        venue: [0x5A; 32], issuer: issuer.key(), schema_id: 7, must_show: 0b10, shown: [0, 42, 0, 0, 0, 0], range: (1, 9), association: None, profile: P,
    };
    CellKey { shape: GRID, committee: FIVE, demand: vec![1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2], epsilon: 12, cap: 10, policy: policy.into(), era: 40, asker: [6; 4], freezes: 100, deadline: 200, epoch_slots: 1_000 }
}

/// An operator of grid 42 who is enrolled.
fn operator(issuer: &mut Issuer, blind: u64) -> (u64, [u64; 3]) {
    let held = [blind, blind ^ 0x1111, blind.rotate_left(17)];
    (issuer.enroll([3, 42, 0, 0, blind, 0], crate::uniform_blind_vc::vc_hold(&held)).unwrap(), held)
}

fn enrol(c: &Cell, who: &Credential, word: &IssuerEraHeartbeat, plant: Digest, seed: u8) -> Move {
    let presentation = present(&c.key.policy.policy, who, &enrol_scope(&c.key, &c.scope()), &enrol_subject(&c.scope(), &plant), None, [seed; 32]).unwrap();
    Move::Enroll { plant, admission: Box::new(Admission { presentation: Presentation::UniformBlind(presentation), innocence: None }), word: Box::new(word.clone()) }
}

/// The answers of these custodians for every piece they hold.
fn answers(custodians: &[Custodian], who: &[usize], m: &dark_dispatch::Market, plans: &[PlanCertificate], rng: &mut XofRng) -> Vec<(usize, PieceSum)> {
    who.iter().flat_map(|i| custodians[*i].holds().into_iter().map(|a| (*i, a)).collect::<Vec<_>>())
        .map(|(i, a)| (a, custodians[i].answer(m, plans, a, P, rng).unwrap())).collect()
}

#[test]
fn two_operators_serve_a_grid_and_three_custodians_of_five_clear_it() {
    let mut issuer = Issuer::new([3; 32], 7, 40).unwrap();
    let slots = [operator(&mut issuer, 0xA11CE), operator(&mut issuer, 0xB0B)];
    let who = slots.map(|(s, b)| issuer.credential(s, b).unwrap().unwrap());
    let word = issuer.word().unwrap().1;
    let mut c = Cell::new(key(&issuer), &INST, &short(&at()), 0);
    assert_eq!(go(&mut c, Move::Ask, [1; 50], 1), 50);
    assert!(c.leg(Move::Ask, 2).is_err());

    // Two plants, at buses 0 and 2: levels 1 to 4 for 4, 8, 15 and 22 a period, up and down by two.
    let mut rng = XofRng::from_seed([11; 32]);
    let epoch = epoch_of(&c.scope());
    let mut providers = Vec::new();
    for i in 0..2 {
        let v = Plant::limited(2 * i as u16, 0, Limits { minimum: 1, capacity: 4, up: 2, down: 2 }, 15, [4, 8, 15, 22]);
        let (p, plant) = Provider::enroll(GRID, epoch, i, v, &mut rng).unwrap();
        let e = enrol(&c, &who[i], &word, plant, i as u8 + 1);
        // Neither with another's plant in its place, nor again with another plant, nor when the cell is frozen.
        let Move::Enroll { admission, word: w, .. } = &e else { unreachable!() };
        assert!(tried(&c, Move::Enroll { plant: [9; 50], admission: admission.clone(), word: w.clone() }, [0; 50], 5).is_err());
        assert!(tried(&c, e.clone(), [0; 50], 100).is_err());
        go(&mut c, e, [0; 50], 5);
        assert!(tried(&c, enrol(&c, &who[i], &word, [9; 50], 7), [0; 50], 6).is_err());
        providers.push(p);
    }

    let m = c.key.market(&c.scope(), PRICES.to_vec());
    let mut custodians: Vec<_> = (0..5).map(|s| Custodian::new(s, FIVE, GRID).unwrap()).collect();
    let keys = [[0x51; 32], [0x52; 32]];
    let (mut plans, mut notes) = (Vec::new(), Vec::new());
    for (i, plan) in [[1, 0, 1, 0], [0, 1, 0, 2]].into_iter().enumerate() {
        let to = Payee { owner: owner_of(&keys[i], &[0; 32]), salt: [i as u8 + 1; 24] };
        let (certificate, packets, note) = providers[i].certify(&m, FIVE, Some(&plan), to, P, &mut rng).unwrap();
        custodians.iter_mut().zip(packets).for_each(|(c, p)| c.ingest(&certificate, p).unwrap());
        plans.push(certificate);
        notes.push(note);
    }
    assert_eq!([notes[0].amount, notes[1].amount], [10, 15]);
    // Two custodians are silent. Two are too few.
    let few = answers(&custodians, &[1, 4], &m, &plans, &mut rng);
    assert!(collect(&m, FIVE, &plans, few.clone(), P).is_err());
    let more = answers(&custodians, &[3], &m, &plans, &mut rng);
    let balance = collect(&m, FIVE, &plans, few.into_iter().chain(more), P).unwrap();
    let certificates = Certificates(Arc::new((plans, balance)));
    let clear = |prices: &[u16]| Move::Clear { prices: prices.to_vec(), certificates: certificates.clone() };
    assert!(tried(&c, clear(&PRICES), [0; 50], 99).is_err() && tried(&c, clear(&PRICES), [0; 50], 200).is_err());
    let with = |k: usize, p: u16| std::array::from_fn::<u16, 12, _>(|i| if i == k { p } else { PRICES[i] });
    assert!(tried(&c, clear(&with(4, 6)), [0; 50], 120).is_err(), "a price that nobody certified");
    assert!(tried(&c, clear(&with(4, 11)), [0; 50], 120).is_err(), "over the cap");
    assert!(tried(&c, clear(&PRICES[..6]), [0; 50], 120).is_err(), "prices of another shape");
    // The same enrolments and proofs in a cell of another shape, committee, or bound.
    let other = |f: &dyn Fn(&mut CellKey)| {
        let mut o = c.clone();
        f(&mut o.key);
        assert!(o.key.sound());
        tried(&o, clear(&PRICES), [0; 50], 120).is_err()
    };
    let (two, small) = (Committee { threshold: 2, seats: 3 }, Shape { periods: 3, buses: 2 });
    assert!(other(&|k| (k.committee, k.shape, k.demand) = (two, small, vec![1, 0, 0, 1, 1, 0])));
    assert!(other(&|k| k.committee = two));
    assert!(other(&|k| k.demand[1] = 1));
    assert!(other(&|k| k.epsilon = 0));
    assert_eq!(go(&mut c, clear(&PRICES), [0; 50], 120), 0);
    assert!(c.leg(clear(&PRICES), 121).is_err());

    // The asker spends 25 of 50, whoever makes the leg.
    let back = Move::Refund { salt: [4; 4] };
    assert!(tried(&c, back.clone(), out_tx([5; 4], 25, [4; 4]), 121).is_err());
    assert_eq!(go(&mut c, back.clone(), out_tx([6; 4], 25, [4; 4]), 121), -25);
    assert!(c.leg(back, 122).is_err());

    // Each has its note from the clearing, and takes it out: the port has paid out just what was paid in.
    for (i, note) in notes.into_iter().enumerate() {
        let o = Owned { note, key: keys[i], guard: [0; 32] };
        let e = c.exit(&o, [8; 4], note.amount - 1, 1, [i as u64; 4], [77; 24], P, [21; 32]).unwrap();
        assert_eq!(go(&mut c, e.clone(), out_tx([8; 4], note.amount - 1, [i as u64; 4]), 5_000), -(note.amount as i64));
        assert!(c.leg(e, 5_001).is_err());
    }
}

#[test]
fn an_ask_that_nobody_answers_goes_back() {
    let issuer = Issuer::new([3; 32], 7, 40).unwrap();
    let mut c = Cell::new(key(&issuer), &INST, &short(&at()), 0);
    go(&mut c, Move::Ask, [1; 50], 1);
    let back = Move::Refund { salt: [4; 4] };
    assert!(c.leg(back.clone(), 199).is_err());
    assert_eq!(go(&mut c, back.clone(), out_tx([6; 4], 50, [4; 4]), 200), -50);
    assert!(c.leg(back, 201).is_err() && c.state.phase == Phase::Dead);
}
