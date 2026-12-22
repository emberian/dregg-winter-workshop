//! Cold-audit probes (not part of the crate under audit).
use crate::bft::*;
use crate::dkg::*;
use crate::params::*;
use crate::pool::PoolPublic;
use crate::sim::*;
use crate::tests::*;
use pqtr_core::keccak;
use std::sync::Arc;

/// Which dealer committees `Setup::new` admits.
#[test]
fn audit_setup_admits_committees_below_any_privacy_floor() {
    // A single dealer at n = 7 (f = 2): admitted.
    let (vks, _) = roster(b"audit-one", 7);
    let one = Setup::new(9, 1, 0, vks.clone(), vec![0], slots(1..2, &[0]));
    println!("n=7, dealers=[0]: admitted = {}", one.is_ok());
    // Two dealers (= f) at n = 7: admitted.
    let two = Setup::new(9, 1, 0, vks, vec![0, 1], slots(1..2, &[0]));
    println!("n=7, dealers=[0,1] (= f): admitted = {}", two.is_ok());
    // Largest n at which every validator may deal.
    let mut last_all = 0;
    for n in 4..=400usize {
        let f = (n - 1) / 3;
        if inflation_bound(n, f) <= NOISE_CAP {
            last_all = n;
        }
    }
    println!("largest n with all validators dealing: {last_all}");
    let (vks106, _) = roster(b"audit-106", 106);
    let all106 = Setup::new(9, 1, 0, vks106, (0..106).collect(), slots(1..2, &[0]));
    println!("n=106 all dealing: {:?}", all106.as_ref().err());
    assert_eq!(all106.err(), Some(SetupError::Inflation));
    for n in [106usize, 200, 500, 1000, 2000, 16384] {
        let f = (n - 1) / 3;
        let max_d = (1..=n).filter(|&d| inflation_bound(d, f) <= NOISE_CAP).max();
        println!("n={n} f={f} 2f={}: largest admitted committee {:?}", 2 * f, max_d);
    }
}

/// An opening that arrives first in an honest dealer's name and does not match
/// its commitment makes the honest receiver complain "missing", and the honest
/// dealer then opens that receiver's shares on the public board.
#[test]
fn audit_forged_first_opening_publishes_an_honest_share() {
    let tag = "audit-forged";
    let world = World::new(tag, 7, None, slots(1..2, &[0]));
    let setup = world.setup.clone();
    let mut vals = world.honest_except(tag, &[]);
    let mut board = Board::default();
    for v in vals.iter_mut() {
        let p = v.commit().unwrap();
        assert!(board.post(&setup, p));
    }
    board.beacon1 = keccak(&[b"b1"]);
    let mut public = Public::after_commit(&setup, &board);
    for v in vals.iter_mut() {
        let p = v.deal(&public).unwrap();
        assert!(board.post(&setup, p));
    }
    // Seat 1 first gets a garbage opening that claims to come from dealer 0.
    let mut forged = vals[0].opening_for(1).unwrap();
    forged.shares[0] = crate::field::add(forged.shares[0], 1);
    vals[1].receive(forged);
    for d in 0..7usize {
        for to in 0..7u16 {
            let o = vals[d].opening_for(to).unwrap();
            vals[to as usize].receive(o);
        }
    }
    public.after_deal(&setup, &board);
    for v in vals.iter_mut() {
        if let Some(p) = v.complain(&public) {
            assert!(board.post(&setup, p));
        }
    }
    let c = board.get(Phase::Complain, 1);
    println!("seat 1 complaint: {:?}", c.map(|b| match b {
        Body::Complain { missing, bad } => (missing.clone(), bad.len()),
        _ => (vec![], 0),
    }));
    for v in vals.iter_mut() {
        if let Some(p) = v.answer(&board, &public) {
            assert!(board.post(&setup, p));
        }
    }
    let real = vals[0].opening_for(1).unwrap();
    let on_board = match board.get(Phase::Answer, 0) {
        Some(Body::Answer { openings }) => openings.iter().any(|o| o.to == 1 && o.shares == real.shares),
        _ => false,
    };
    println!("honest seat 1's shares from honest dealer 0 are on the board: {on_board}");
    assert!(on_board);
}

/// A certificate made of one seat's vote repeated is not a quorum.
#[test]
fn audit_cert_of_repeated_votes_is_rejected() {
    let (vks, keys) = roster(b"audit-cert", 7);
    let chain = Chain { chain_id: 9, roster: vks };
    let block = Block { chain_id: 9, height: 1, parent: [0; 32], outcome: 1, carried: vec![], nonce: 1 };
    let v = Vote::sign(9, &keys[3], 3, VoteKind::Precommit, 1, 0, Some(block.hash()));
    let cert = Cert { height: 1, round: 0, block: block.hash(), votes: vec![v; 5] };
    println!("cert of one vote repeated 5 times verifies: {}", cert.verify(&chain));
    assert!(!cert.verify(&chain));
}

/// An honest release relabelled with another block, slot or cert no longer
/// carries a valid signature, so it is not evidence against the seat.
#[test]
fn audit_relabelled_honest_release_is_not_evidence() {
    let tag = "audit-relabel";
    let world = World::new(tag, 7, None, slots(1..2, &[0, 1]));
    let mut out = run_dkg(&world.setup, world.honest_except(tag, &[]), &mut Silent, beacons(tag)).unwrap();
    let chain = Chain { chain_id: 9, roster: world.setup.roster.clone() };
    let pools: Vec<Arc<PoolPublic>> = vec![out.pool.clone()];
    // A block at height 1 that is decided by every seat.
    let block = Block { chain_id: 9, height: 1, parent: [0; 32], outcome: 0, carried: vec![], nonce: 1 };
    let votes: Vec<Vote> = (0..7u16)
        .map(|s| Vote::sign(9, &world.keys[s as usize], s, VoteKind::Precommit, 1, 0, Some(block.hash())))
        .collect();
    let cert = Cert { height: 1, round: 0, block: block.hash(), votes };
    assert!(cert.decides(&chain, &block));
    let won = 0usize;
    let r = out.books[0].release(&world.keys[0], won, block.hash(), cert.digest()).unwrap();
    let honest = Evidence::LosingRelease { release: r.clone(), block: block.clone(), cert: cert.clone() };
    assert_eq!(honest.verify(&chain, &pools), None);
    let mut moved = r.clone();
    moved.rel.block = keccak(&[b"other"]);
    let ev = Evidence::LosingRelease { release: moved, block: block.clone(), cert: cert.clone() };
    println!("relabelled block -> evidence names {:?}", ev.verify(&chain, &pools));
    assert_eq!(ev.verify(&chain, &pools), None);
    let mut slot_moved = r.clone();
    slot_moved.rel.slot = 1;
    let ev = Evidence::BadRelease(slot_moved.clone());
    println!("relabelled slot -> BadRelease names {:?}", ev.verify(&chain, &pools));
    assert_eq!(ev.verify(&chain, &pools), None);
    let ev = Evidence::LosingRelease { release: slot_moved, block: block.clone(), cert: cert.clone() };
    assert_eq!(ev.verify(&chain, &pools), None);
    // A "decided" block without a quorum certificate is not usable.
    let fork = Block { nonce: 2, outcome: 1, ..block.clone() };
    let ev = Evidence::LosingRelease { release: r.clone(), block: fork, cert: cert.clone() };
    assert_eq!(ev.verify(&chain, &pools), None);
}

/// A vote moved to another round no longer verifies; an uncertified block
/// that carries an honest release is not EarlyRelease evidence.
#[test]
fn audit_votes_bind_the_round_and_early_needs_a_certificate() {
    let (vks, keys) = roster(b"audit-vote", 7);
    let chain = Chain { chain_id: 9, roster: vks };
    let mut v = Vote::sign(9, &keys[2], 2, VoteKind::Precommit, 1, 0, Some([7; 32]));
    assert!(v.verify(&chain));
    v.round = 1;
    assert!(!v.verify(&chain));
    let tag = "audit-early";
    let world = World::new(tag, 7, None, slots(1..2, &[0]));
    let mut out = run_dkg(&world.setup, world.honest_except(tag, &[]), &mut Silent, beacons(tag)).unwrap();
    let chain = Chain { chain_id: 9, roster: world.setup.roster.clone() };
    let pools: Vec<Arc<PoolPublic>> = vec![out.pool.clone()];
    let r = out.books[0].release(&world.keys[0], 0, [1; 32], [2; 32]).unwrap();
    let carrier = Block { chain_id: 9, height: 1, parent: [0; 32], outcome: 0, carried: vec![r.rel.digest()], nonce: 3 };
    let thin = Cert { height: 1, round: 0, block: carrier.hash(), votes: vec![] };
    let ev = Evidence::EarlyRelease { release: r, block: carrier, cert: thin };
    assert_eq!(ev.verify(&chain, &pools), None);
}
