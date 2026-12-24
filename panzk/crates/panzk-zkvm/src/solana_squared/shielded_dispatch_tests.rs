// SPDX-License-Identifier: AGPL-3.0-or-later
//! A cell from its ask to its last note, with real proofs, and what its receiver refuses.

use dsig_dark_coord::dark_dispatch::{DispatchCustodian, Plant, Provider, certify_balance};

use super::*;
use crate::solana_squared::credentials::{Credential, CredentialPolicy, Issuer, Presentation, present};
use crate::solana_squared::shielded_note::owner_of;
use crate::solana_squared::step::tx_of;

const INST: Root = [7; 4];
const P: BinZkProfile = BinZkProfile::Everyday80;
const PRICES: Prices = [[5; 2]; 3];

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

/// One unit of bus 0 in the first period and the last, and one of bus 1 between them.
fn key(issuer: &Issuer) -> CellKey {
    let policy = CredentialPolicy {
        venue: [0x5A; 32], issuer: issuer.key(), schema_id: 7, must_show: 0b10, shown: [0, 42, 0, 0, 0, 0], range: (1, 9), association: None, profile: P,
    };
    CellKey { demand: [[1, 0], [0, 1], [1, 0]], epsilon: 9, cap: 10, policy: policy.into(), era: 40, asker: [6; 4], freezes: 100, deadline: 200, epoch_slots: 1_000 }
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

#[test]
fn two_operators_serve_a_demand_and_collect_in_notes() {
    let mut issuer = Issuer::new([3; 32], 7, 40).unwrap();
    let slots = [operator(&mut issuer, 0xA11CE), operator(&mut issuer, 0xB0B)];
    let who = slots.map(|(s, b)| issuer.credential(s, b).unwrap().unwrap());
    let word = issuer.word().unwrap().1;
    let mut c = Cell::new(key(&issuer), &INST, &short(&at()), 0);
    assert_eq!(go(&mut c, Move::Ask, [1; 50], 1), 30);
    assert!(c.leg(Move::Ask, 2).is_err());

    // Two plants, one a bus: up to four units at 4 for the first two and 7 for the others, one at least when it runs.
    let mut rng = XofRng::from_seed([11; 32]);
    let epoch = epoch_of(&c.scope());
    let mut providers = Vec::new();
    for i in 0..2 {
        let g = Plant { bus: i as u8, minimum: 1, capacity: 4, up: 2, down: 2, initial: 0, available: [true; 3], first_width: 2, marginal: [4, 7] };
        let (p, plant) = Provider::enroll(epoch, i, g, &mut rng).unwrap();
        let e = enrol(&c, &who[i], &word, plant, i as u8 + 1);
        // Neither with another's plant in its place, nor again with another plant, nor when the cell is frozen.
        let Move::Enroll { admission, word: w, .. } = &e else { unreachable!() };
        assert!(tried(&c, Move::Enroll { plant: [9; 50], admission: admission.clone(), word: w.clone() }, [0; 50], 5).is_err());
        assert!(tried(&c, e.clone(), [0; 50], 100).is_err());
        go(&mut c, e, [0; 50], 5);
        assert!(tried(&c, enrol(&c, &who[i], &word, [9; 50], 7), [0; 50], 6).is_err());
        providers.push(p);
    }

    let m = c.key.market(&c.scope(), PRICES);
    let mut custodians: [DispatchCustodian; 3] = Default::default();
    let (mut locals, mut ports) = (Vec::new(), Vec::new());
    for (i, plan) in [[1, 0, 1], [0, 1, 0]].into_iter().enumerate() {
        let (local, packets) = providers[i].certify(&m, c.state.plants[i], Some(plan), &mut rng).unwrap();
        ports.push(Port::of(&packets));
        custodians.iter_mut().zip(packets).for_each(|(c, p)| c.ingest(p));
        locals.push(local);
    }
    assert_eq!([0, 1].map(|i| ports[i].credit(&PRICES)), [Some(10), Some(5)]);
    // Each could have made 2 a period: the plans are 4 and 5 short of that, and the cell takes 9.
    let mut tight = m.clone();
    tight.epsilon = 8;
    assert!(certify_balance(&tight, &locals, custodians.each_ref(), &mut rng).is_err());
    let balance = certify_balance(&m, &locals, custodians.each_ref(), &mut rng).unwrap();
    let certificates = Certificates(Arc::new((locals, balance)));
    let clear = |prices| Move::Clear { prices, certificates: certificates.clone() };
    assert!(tried(&c, clear(PRICES), [0; 50], 99).is_err() && tried(&c, clear(PRICES), [0; 50], 200).is_err());
    assert!(tried(&c, clear([[5, 5], [5, 6], [5, 5]]), [0; 50], 120).is_err());
    assert!(tried(&c, clear([[5, 5], [5, 11], [5, 5]]), [0; 50], 120).is_err());
    assert_eq!(go(&mut c, clear(PRICES), [0; 50], 120), 0);

    // The asker spends 15 of 30, whoever makes the leg.
    let back = Move::Refund { salt: [4; 4] };
    assert!(tried(&c, back.clone(), out_tx([5; 4], 15, [4; 4]), 121).is_err());
    assert_eq!(go(&mut c, back.clone(), out_tx([6; 4], 15, [4; 4]), 121), -15);
    assert!(c.leg(back, 122).is_err());

    // Each makes a note of its own credit, once.
    let keys = [[0x51; 32], [0x52; 32]];
    let note = |i: usize, amount| DrgPool5Note::standard(note_asset(NATIVE), amount, owner_of(&keys[i], &[0; 32]), [i as u8 + 1; 24]);
    let port_of = |c: &Cell, i: usize| if let Phase::Cleared { ports, .. } = &c.state.phase { ports[i].unwrap() } else { unreachable!() };
    let notes = [note(0, 10), note(1, 5)];
    let mut collected = Vec::new();
    for i in 0..2 {
        let port = port_of(&c, i);
        assert!(ports[i].prove(&c.scope(), i as u32, &PRICES, &port, &note(i, 11), P, [1; 32]).is_err());
        let proof = Box::new(ports[i].prove(&c.scope(), i as u32, &PRICES, &port, &notes[i], P, [i as u8 + 9; 32]).unwrap());
        // Not for another note, nor in another's place.
        assert!(tried(&c, Move::Collect { at: i as u32, cm: note(i, 100).commitment(), proof: proof.clone() }, [0; 50], 130).is_err());
        assert!(tried(&c, Move::Collect { at: 1 - i as u32, cm: notes[i].commitment(), proof: proof.clone() }, [0; 50], 130).is_err());
        let take = Move::Collect { at: i as u32, cm: notes[i].commitment(), proof };
        assert_eq!(go(&mut c, take.clone(), [0; 50], 130), 0);
        assert!(c.leg(take, 131).is_err());
        collected.push(Owned { note: notes[i], key: keys[i], guard: [0; 32] });
    }
    // And takes it out: the port has paid out just what was paid in.
    for (i, o) in collected.iter().enumerate() {
        let e = c.exit(o, [8; 4], o.note.amount - 1, 1, [i as u64; 4], [77; 24], P, [21; 32]).unwrap();
        assert_eq!(go(&mut c, e.clone(), out_tx([8; 4], o.note.amount - 1, [i as u64; 4]), 5_000), -(o.note.amount as i64));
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
    assert_eq!(go(&mut c, back.clone(), out_tx([6; 4], 30, [4; 4]), 200), -30);
    assert!(c.leg(back, 201).is_err() && c.state.phase == Phase::Dead);
}
