// SPDX-License-Identifier: AGPL-3.0-or-later
//! Moves of a contract by the emitted program: money in, payments by either circuit, improvements by whom their derivations name, and what it refuses.
use std::path::PathBuf;

use super::super::tx_of;
use super::*;

const ME: Root = [11, 12, 13, 14];
const INST: Root = [21, 22, 23, 24];
const OWNER: Root = [1, 2, 3, 4];
const FINDER: Root = [0x8000_0000_0000_0001, 7, 0, 0xffff_ffff_ffff_fff0];
const FIRST: &str = "PanZk.ZkLean.ParetoRatchetFloor.Export.bounty_first";
const SECOND: &str = "PanZk.ZkLean.ParetoRatchetFloor.Export.bounty_second";

fn dir() -> PathBuf {
    concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts").into()
}

/// `share` times a million lamports a row, in `rows` rows.
fn pays(share: u64, rows: u64) -> CircuitDesc {
    let w = Wire::Wit(0);
    CircuitDesc { rows, gates: vec![Gate::Mul(Wire::Lit(1_000_000), Wire::Lit(share), w), Gate::Add(Wire::Inp, w, Wire::Out)] }
}

fn terms() -> Terms {
    let text = |n: &str| std::fs::read_to_string(dir().join(n)).unwrap_or_else(|e| panic!("{n}: {e} (scripts/emit-all panzk/zklean-vaultfloor)"));
    let face = RatchetInterface::new(&text("zklean_ratchet.zlface"), &text("zklean_ratchet.zlnames")).unwrap();
    Terms { owner: OWNER, first: pays(5, 4), reward: 100, number: 6, statement: Statement::of(face.env()) }
}

fn held() -> Contract {
    Contract { released: 7, principal: 60_000_000, bounty: 1_000, ..terms().fresh() }
}

fn found(thm: &str, finder: &Root) -> Finding {
    Finding::read(&dir(), thm, finder).unwrap()
}

const VK: Root = [31, 32, 33, 34];

/// The place of the leg in a transaction with `with` alone, or in some other one.
fn at(terms: &Terms, before: &Contract, action: &Move, nonce: u64, with: Option<With>) -> Place {
    match with {
        Some(w) => place(terms, before, action, VK, [ME, INST], [nonce, 44], w).unwrap().1,
        None => Place { tx: [9; 4], nonce, slot: 44, key: ME, inst: INST },
    }
}

const PAID: With = With { other: OWNER, first: false };
const FOUND: With = With { other: FINDER, first: false };

#[test]
fn a_contract_goes_from_its_first_circuit_to_the_cheapest_by_proof() {
    let terms = terms();
    let step = |c: &Contract, action: Move, nonce: u64, with: Option<With>| {
        let place = at(&terms, c, &action, nonce, with);
        let finding = matches!(action, Move::Improve { .. }).then(|| found(if c.circuit.rows == 4 { FIRST } else { SECOND }, &FINDER));
        let (after, gain, exec) = Leg { terms: &terms, before: c, action: &action, finding: finding.as_ref(), place: &place, vk: VK, with }.run().unwrap();
        println!("{}: {:?}", format!("{action:?}").chars().take(60).collect::<String>(), SemTileCounts::of(&exec));
        (after, gain)
    };
    let (c, gain) = step(&terms.fresh(), Move::Fund { principal: 60_000_000, bounty: 1_000, payment: 20_000_000 }, 0, None);
    assert_eq!((gain, c.principal, c.bounty), (60_001_000, 60_000_000, 1_000));
    let w = 20_000_000;
    let (c, gain) = step(&c, Move::Pay { lamports: w, first: false }, 1, Some(PAID));
    assert_eq!((gain, c.released, c.principal), (-(w as i64), w, 40_000_000));
    // Somebody finds the same payment in two rows, and then in one. A row costs three.
    let next = pays(10, 2);
    let (c, gain) = step(&c, Move::Improve { next: next.clone() }, 2, Some(With { first: true, ..FOUND }));
    assert_eq!((gain, c.bounty, &c.circuit), (-600, 400, &next));
    let last = pays(20, 1);
    let (c, gain) = step(&c, Move::Improve { next: last.clone() }, 3, Some(FOUND));
    assert_eq!((gain, c.bounty, &c.circuit), (-300, 100, &last));
    // The owner is paid by the circuit that a stranger put in force, and by the first one still.
    let (c, _) = step(&c, Move::Pay { lamports: w, first: false }, 4, Some(With { first: true, ..PAID }));
    let (c, _) = step(&c, Move::Pay { lamports: w, first: true }, 5, Some(PAID));
    assert_eq!((c.released, c.principal, c.bounty), (3 * w, 0, 100));
}

/// What the program says of a leg whose heap was made for it, whoever its maker is: nothing here stops at a check of the maker's.
fn taken(l: &Leg<'_>) -> bool {
    Leg::execute(l.terms.hash(), l.before.commitment(), l.heap().unwrap()).is_ok()
}

/// A derivation pays whom it names. Seen by somebody else it is worth nothing to them, and it is of one pair of circuits, in the environment that the terms name.
#[test]
fn an_improvement_pays_whom_its_derivation_names() {
    let (terms, c, next) = (terms(), held(), pays(10, 2));
    let (mine, second) = (found(FIRST, &FINDER), found(SECOND, &FINDER));
    let take = |terms: &Terms, c: &Contract, next: &CircuitDesc, finding: &Finding, other: Root| {
        let (action, with) = (Move::Improve { next: next.clone() }, Some(With { other, first: false }));
        taken(&Leg { terms, before: c, action: &action, finding: Some(finding), place: &at(terms, c, &action, 2, with), vk: VK, with })
    };
    assert!(take(&terms, &c, &next, &mine, FINDER));
    for (i, thief) in [(0, OWNER), (1, ME), (2, [FINDER[0] ^ 1, FINDER[1], FINDER[2], FINDER[3]]), (3, [FINDER[0], FINDER[1], FINDER[2], FINDER[3] ^ (1 << 63)])] {
        assert!(!take(&terms, &c, &next, &mine, thief), "taken by thief {i}");
    }
    let last = pays(20, 1);
    assert!(!take(&terms, &c, &last, &mine, FINDER), "a derivation of another successor");
    assert!(!take(&terms, &c, &next, &second, FINDER), "a derivation of another step");
    assert!(!take(&terms, &Contract { circuit: next.clone(), ..c.clone() }, &c.circuit, &mine, FINDER), "the way back");
    let mut other = terms.clone();
    other.statement.root[4] ^= 1;
    assert!(!take(&other, &c, &next, &mine, FINDER), "terms that name another environment");
    // The heap is the maker's, so change it where the improvement's own words are. The gates of the successor begin at a cell that block 13 has.
    let action = Move::Improve { next: next.clone() };
    let place = at(&terms, &c, &action, 2, Some(FOUND));
    let leg = Leg { terms: &terms, before: &c, action: &action, finding: Some(&mine), place: &place, vk: VK, with: Some(FOUND) };
    let heap = leg.heap().unwrap();
    let block = |i: usize| 4 + 4 * i;
    let gate = 2 * heap[block(13) + 1] as usize;
    for (what, i) in [
        ("the rows of the successor", block(13)),
        ("the hash of its gates", block(14)),
        ("which gate it is", gate),
        ("a wire's hash", gate + 4),
        ("what a wire is", gate + 20),
        ("the number that a wire is", gate + 21),
        ("the rows of the circuit in force", block(15)),
        ("the kernel's header", block(17)),
        ("who comes first", block(17) + 1),
        ("the other account", block(11)),
        ("the bounty", block(1) + 2),
        ("the reward", block(4)),
        ("the salt that the finder signed", block(12)),
        ("the account's key", block(18)),
    ] {
        let mut h = heap.clone();
        h[i] ^= 1;
        assert!(Leg::execute(terms.hash(), c.commitment(), h).is_err(), "taken: {what}");
    }
}

#[test]
fn a_payment_is_the_owners_and_one_that_a_circuit_accepts() {
    let (terms, w) = (terms(), 20_000_000);
    let c = Contract { circuit: pays(10, 2), ..held() };
    let by = |first: bool| Move::Pay { lamports: w, first };
    let good = at(&terms, &c, &by(false), 3, Some(PAID));
    let pay = |c: &Contract, first: bool, place: &Place, with: With| taken(&Leg { terms: &terms, before: c, action: &by(first), finding: None, place, vk: VK, with: Some(with) });
    assert!(pay(&c, false, &good, PAID) && pay(&c, true, &good, PAID));
    let stranger = With { other: FINDER, first: false };
    assert!(!pay(&c, false, &at(&terms, &c, &by(false), 3, Some(stranger)), stranger), "a stranger's transaction");
    assert!(!pay(&c, false, &Place { tx: [9; 4], ..good }, PAID), "another transaction");
    assert!(!pay(&c, false, &Place { nonce: 4, ..good }, PAID), "a count that the owner did not sign for");
    // The owner signed for one amount. Another one is taken from the contract, and whoever makes the batch would keep the rest as its fee.
    let less = at(&terms, &c, &Move::Pay { lamports: w - 1, first: false }, 3, Some(PAID));
    assert!(!pay(&c, false, &less, PAID), "more than the owner signed for");
    let (salt, _) = place(&terms, &c, &by(false), VK, [ME, INST], [3, 44], PAID).unwrap();
    let third = Place { tx: tx_of(&salt, &[], [ME, OWNER, FINDER].into_iter()), ..good };
    assert!(!pay(&c, false, &third, PAID), "a transaction with a third account");

    let action = by(true);
    let leg = Leg { terms: &terms, before: &c, action: &action, finding: None, place: &good, vk: VK, with: Some(PAID) };
    let heap = leg.heap().unwrap();
    let run = |h: Vec<u64>| Leg::execute(terms.hash(), c.commitment(), h).is_ok();
    assert!(run(heap.clone()));
    let block = |i: usize| 4 + 4 * i;
    let (gate, rows) = (2 * heap[block(13) + 1] as usize, 2 * heap[block(13) + 2] as usize);
    for (what, i, x) in [
        ("a move there is not", block(1) + 3, 2),
        ("the amount in the salt", block(12), 1),
        ("an amount", block(8) + 2, 1),
        ("by the circuit in force, with the first one's gates", block(8) + 3, 1),
        ("a row fewer", block(13), 1),
        ("a gate", gate, 1),
        ("the gates after it", gate + 1, 1),
        ("a constant of the interface", 2 * DICT + 9, 1),
        ("the count after a row", rows + 1, 1),
        ("a private wire", 2 * heap[rows] as usize, 1),
        ("the owner", block(2), 1),
    ] {
        let mut h = heap.clone();
        h[i] ^= x;
        assert!(!run(h), "taken: {what}");
    }
    assert!(Leg::execute(terms.hash(), Contract { bounty: 1_001, ..c.clone() }.commitment(), heap.clone()).is_err(), "another state");
    assert!(Leg::execute(Terms { reward: 101, ..terms.clone() }.hash(), c.commitment(), heap).is_err(), "other terms");
}

/// Nothing is paid in that could never leave: whoever writes the heap, the program takes a principal that is a whole number of payments and a bounty that the rows there are can earn, and Rust's mirror says the same.
#[test]
fn money_that_nobody_could_take_out_is_not_taken_in() {
    let (terms, w) = (terms(), 20_000_000);
    // Four rows of three constraint rows, at the terms' reward for each.
    let all = terms.reward * u64::try_from(Measure::of(&terms.first).cost).unwrap();
    assert_eq!(all, 1_200);
    let step = |c: &Contract, principal: u64, bounty: u64, payment: u64| {
        let action = Move::Fund { principal, bounty, payment };
        let place = at(&terms, c, &action, 5, None);
        let leg = Leg { terms: &terms, before: c, action: &action, finding: None, place: &place, vk: VK, with: None };
        // The heap is there for each amount that has a payment's wires, so what refuses it below is the program.
        (c.after(&terms, &action).is_ok(), leg.heap().is_ok_and(|h| Leg::execute(terms.hash(), c.commitment(), h).is_ok()))
    };
    let new = terms.fresh();
    let paid = Contract { released: w, principal: 2 * w, bounty: 700, ..new.clone() };
    let better = Contract { circuit: pays(10, 2), ..paid.clone() };
    for (what, c, (principal, bounty, payment), taken) in [
        ("three payments and a bounty for all rows", &new, (3 * w, all, w), true),
        ("a payment more, and no bounty", &paid, (w, 0, w), true),
        ("a bounty up to all rows, and no principal", &paid, (0, 500, 0), true),
        ("what the better circuit's rows still earn", &Contract { bounty: 0, ..better.clone() }, (w, 600, w), true),
        ("a lamport more than a payment", &new, (w + 1, 0, w), false),
        ("a lamport less", &new, (w - 1, 0, w), false),
        ("a lamport beside whole payments", &paid, (1, 0, w), false),
        ("payments of a size that no circuit has", &new, (w / 2, 0, w / 2), false),
        ("payments of nothing", &new, (w, 0, 0), false),
        ("a lamport of bounty beyond all rows", &new, (0, all + 1, 0), false),
        ("the same beside whole payments", &new, (w, all + 1, w), false),
        ("beyond them with what is there", &paid, (0, 501, 0), false),
        ("beyond what the better circuit's rows earn", &better, (0, 1, 0), false),
    ] {
        assert_eq!(step(c, principal, bounty, payment), (taken, taken), "{what}");
    }
    // A reward whose prizes are more than a word has room for any bounty.
    let rich = Terms { reward: u64::MAX, ..terms.clone() };
    let action = Move::Fund { principal: 0, bounty: LIMIT - 1, payment: 0 };
    let c = rich.fresh();
    let (_, _, exec) = Leg { terms: &rich, before: &c, action: &action, finding: None, place: &at(&rich, &c, &action, 0, None), vk: VK, with: None }.run().unwrap();
    assert!(SemTileCounts::of(&exec).fits(&room(PLAIN).0));

    // What the program is told of the payment and of the circuit in force, it checks.
    let action = Move::Fund { principal: w, bounty: 100, payment: w };
    let place = at(&terms, &paid, &action, 5, None);
    let heap = Leg { terms: &terms, before: &paid, action: &action, finding: None, place: &place, vk: VK, with: None }.heap().unwrap();
    let run = |h: Vec<u64>| Leg::execute(terms.hash(), paid.commitment(), h).is_ok();
    assert!(run(heap.clone()));
    let block = |i: usize| 4 + 4 * i;
    let (gate, rows, force) = (2 * heap[block(13) + 1] as usize, 2 * heap[block(13) + 2] as usize, 2 * heap[block(15) + 1] as usize);
    for (what, i, x) in [
        ("how many payments", block(13) + 3, 1),
        ("the size of a payment", block(17) + 2, 1),
        ("the rows of its circuit", block(13), 1),
        ("a gate of it", gate, 1),
        ("the count after a row", rows + 1, 1),
        ("the rows of the circuit in force", block(15), 1),
        ("a gate of that", force, 1),
        ("the hash of its gates", block(16), 1),
        ("the reward", block(4), 1),
    ] {
        let mut h = heap.clone();
        h[i] ^= x;
        assert!(!run(h), "taken: {what}");
    }
}

/// Repeated deposits and releases keep the original release count. Check the last
/// installment independently in Rust and in the emitted book, even when the first fits.
#[test]
fn funding_reserves_room_for_every_payment() {
    let terms = terms();
    let pay = |lamports| Move::Pay { lamports, first: true };
    let fund = |principal, payment| Move::Fund { principal, bounty: 0, payment };
    let step = |terms: &Terms, before: &Contract, action: Move, nonce| {
        let with = matches!(action, Move::Pay { .. }).then_some(PAID);
        let place = at(terms, before, &action, nonce, with);
        let (after, _, _) = Leg { terms, before, action: &action, finding: None, place: &place, vk: VK, with }.run().unwrap();
        after
    };

    let w = 20_000_000;
    let c = step(&terms, &terms.fresh(), fund(2 * w, w), 0);
    let c = step(&terms, &c, pay(w), 1);
    let mut c = step(&terms, &c, fund(2 * w, w), 2);
    assert_eq!((c.released, c.principal), (w, 3 * w));
    for nonce in 3..6 {
        c = step(&terms, &c, pay(w), nonce);
    }
    assert_eq!((c.released, c.principal), (4 * w, 0));

    let one = Wire::Lit(1);
    let pin = Wire::Wit(0);
    let first = CircuitDesc { rows: 1, gates: vec![Gate::Mul(one, one, pin), Gate::Add(Wire::Inp, pin, Wire::Out)] };
    let terms = Terms { first, ..terms };
    let near = Contract { released: LIMIT - 3, principal: 1, ..terms.fresh() };
    // Each new principal is a whole number of payments. The next release is always LIMIT - 2.
    for (add, fits) in [(1, true), (2, false), (3, false)] {
        let action = fund(add, 1);
        let place = at(&terms, &near, &action, 5, None);
        let leg = Leg { terms: &terms, before: &near, action: &action, finding: None, place: &place, vk: VK, with: None };
        assert_eq!(near.after(&terms, &action).is_ok(), fits, "Rust, adding {add}");
        // Build the heap without Contract::after so the VM must check this itself.
        assert_eq!(taken(&leg), fits, "book, adding {add}");
    }
    let c = step(&terms, &near, fund(1, 1), 5);
    let c = step(&terms, &c, pay(1), 6);
    let c = step(&terms, &c, pay(1), 7);
    assert_eq!((c.released, c.principal), (LIMIT - 1, 0));
    let c = step(&terms, &c, Move::Fund { principal: 0, bounty: 1, payment: 0 }, 8);
    assert_eq!((c.released, c.principal, c.bounty), (LIMIT - 1, 0, 1));
}

/// The largest treasury that a node opens is funded in the room of a payment's proof, and the proof is one.
#[test]
fn money_in_is_proved() {
    let terms = Terms { first: pays(5, 64), ..terms() };
    let c = terms.fresh();
    let action = Move::Fund { principal: 2 * 320_000_000, bounty: 1_000, payment: 320_000_000 };
    let place = at(&terms, &c, &action, 0, None);
    let leg = Leg { terms: &terms, before: &c, action: &action, finding: None, place: &place, vk: VK, with: None };
    println!("fund: {:?}", SemTileCounts::of(&leg.run().unwrap().2));
    leg.prove([1; 32]).unwrap().2.verify().unwrap();
}

#[test]
fn an_opening_is_read_back_and_nothing_else_is() {
    for action in [Move::Fund { principal: 1, bounty: 2, payment: 1 }, Move::Pay { lamports: 3, first: true }, Move::Improve { next: pays(10, 2) }] {
        let o = Opening { terms: terms(), before: held(), action };
        let b = o.to_bytes();
        assert_eq!(Opening::from_bytes(&b), Some(o));
        assert!(Opening::from_bytes(&b[..b.len() - 1]).is_none() && Opening::from_bytes(&[&b[..], &[0]].concat()).is_none());
    }
}

/// A payment's proof, at the opening of the closing's small children.
#[test]
fn a_payment_is_proved() {
    let (terms, c, w) = (terms(), held(), 20_000_000);
    let action = Move::Pay { lamports: w, first: true };
    let place = at(&terms, &c, &action, 3, Some(PAID));
    let (_, _, proof) = Leg { terms: &terms, before: &c, action: &action, finding: None, place: &place, vk: VK, with: Some(PAID) }.prove([1; 32]).unwrap();
    proof.verify().unwrap();
    println!("payment: {} bytes", proof.proof.to_bytes().len());
}

/// An improvement's, whose run has the kernel in it.
#[test]
fn an_improvement_is_proved() {
    let (terms, c, next, finding) = (terms(), held(), pays(10, 2), found(FIRST, &FINDER));
    let action = Move::Improve { next };
    let place = at(&terms, &c, &action, 2, Some(FOUND));
    let at = std::time::Instant::now();
    let (_, gain, proof) = Leg { terms: &terms, before: &c, action: &action, finding: Some(&finding), place: &place, vk: VK, with: Some(FOUND) }.prove([1; 32]).unwrap();
    println!("improvement: proved in {:.1?}, {} bytes", at.elapsed(), proof.proof.to_bytes().len());
    proof.verify().unwrap();
    assert_eq!(gain, -600);
}

/// A batch whose only claim is the contract's leg, closed with the proof that shows it: by the maker of the closing, and as the bytes that somebody sent.
fn closes(terms: &Terms, c: &Contract, action: &Move, finding: Option<&Finding>, with: With, seed: u8) {
    use super::super::closing::{ProgramCall, Shown, closing_book, room as closing_room};
    use super::super::fold::Keys;
    use super::super::{Auth, Batch, Keys as Signers, Ledger, StepLeg, Transaction, account};
    let shapes = dir().join("sem_vm/verifier");
    let of = |name| super::super::closing::descriptor(&shapes, name).unwrap_or_else(|e| panic!("{e}"));
    let shapes_ = [of(PLAIN), of(BETTER)];
    let key = terms.key([shapes_[0].digest(), shapes_[1].digest()]);
    let holder = Signers::new([1; 32]);
    let held = account(&key.bound_vk(), &c.commitment());
    let from = Ledger::genesis(vec![(ME, held), (with.other, account(&holder.vk(), &ZERO))], &[]).unwrap();
    let mut fund_batch = Batch::new(INST, &from);
    fund_batch.deposit(ME, c.principal + c.bounty).unwrap();
    let mut b = Batch::new(INST, fund_batch.ledger());
    let slot = b.ledger().slot;
    let (salt, place) = place(terms, c, action, key.bound_vk(), [ME, INST], [0, slot], with).unwrap();
    let leg = Leg { terms, before: c, action, finding, place: &place, vk: key.bound_vk(), with: Some(with) };
    let (after, gain, shown) = leg.show(&shapes_, [seed; 32]).unwrap();
    let theirs = Moves::lamports(-gain);
    let signature = holder.sign(0, &b.leg_digest(&place.tx, &with.other, &ZERO, &theirs).unwrap()).unwrap();
    let mut legs = vec![
        StepLeg { key: ME, commitment: after.commitment(), moves: Moves::lamports(gain), auth: Auth::Claimed },
        StepLeg { key: with.other, commitment: ZERO, moves: theirs, auth: Auth::Signed(signature) },
    ];
    if with.first {
        legs.reverse();
    }
    b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
    let [claim] = b.claims() else { panic!("one claim") };
    let claim = claim.clone();
    let bytes = shown.node_bytes().unwrap();
    let call = ProgramCall::from_node_bytes(&bytes).unwrap();
    println!("{}: {} bytes to the node", leg.shape(), bytes.len());
    // By its streams alone, whose place among other programs is any.
    assert!(call.node_bytes() == bytes && !call.requires_first() && bytes.len() < ProgramCall::MAX_BYTES / 4);
    let last = bytes.len() - 1;
    for (what, at) in [("the shape's place", 16 + 64 + 8), ("an absorbed word", 16 + 64 + 16 + 800), ("the last word", last)] {
        let mut other = bytes.clone();
        other[at] ^= 1;
        assert!(ProgramCall::from_node_bytes(&other).and_then(|c| c.check_node(&INST, &claim)).is_err(), "taken: {what}");
    }
    call.check_node(&INST, &claim).unwrap();
    let batch = b.prove_child("small", [9; 32]).unwrap().0;
    let keys = Keys::read(&shapes).unwrap();
    for by in [Shown::Bound(&claim, &shown), Shown::Transmitted(&claim, &call)] {
        let exec = closing_book().run(&INST, &keys, &batch, &[by]).unwrap();
        assert_eq!(exec.statement.outs[1..5], ZERO, "a claim is left");
        let counts = SemTileCounts::of(&exec);
        println!("closing: {counts:?}\n   room: {:?}", closing_room());
        assert!(counts.fits(&closing_room()), "the closing's room does not hold it");
    }
}

#[test]
fn a_closing_takes_a_payment_in() {
    closes(&terms(), &held(), &Move::Pay { lamports: 20_000_000, first: true }, None, PAID, 1);
}

#[test]
fn a_closing_takes_an_improvement_in() {
    closes(&terms(), &held(), &Move::Improve { next: pays(10, 2) }, Some(&found(FIRST, &FINDER)), With { first: true, ..FOUND }, 2);
}


/// Entry-region pinning control: running `contract_book()` from region 26 (`bitsId`) instead of
/// `entryId = 25` is refused under `StateAbi { nargs: 4, nouts: 17 }`. Furthermore, for BOTH
/// `contract` and `contract-improve` descriptors, statement word 0 (`entry_region = 25`) is fixed
/// in the emitted shape header (`machine::varies(0, n) == false`), and mutating only that word from
/// 25 to 26 in an honest proof's absorbed stream causes `verifier.sembook` to reject the proof.
#[test]
fn a_run_from_region_26_is_refused_by_both_contract_descriptors() {
    use super::super::closing::descriptor;
    let terms = terms();
    let c = held();
    let action = Move::Fund { principal: 20_000_000, bounty: 0, payment: 20_000_000 };
    let place = at(&terms, &c, &action, 0, None);
    let leg = Leg { terms: &terms, before: &c, action: &action, finding: None, place: &place, vk: VK, with: None };
    let heap = leg.heap().unwrap();
    // 1. StateAbi-checked book rejects region 26 directly.
    assert!(contract_book().execute(26, 0, 0, FUEL, ZERO, heap.clone()).is_err());
    assert!(contract_book().execute_with_args(26, 0, 0, &terms.hash(), FUEL, ZERO, heap).is_err());

    // 2. Both emitted contract descriptors pin statement word 0 (`entry_region`) to 25 and mark it non-varying.
    let vdir = dir().join("sem_vm/verifier");
    let mut entry_idx = [0usize; 2];
    for (slot, shape_name) in [PLAIN, BETTER].into_iter().enumerate() {
        let shape_txt = std::fs::read_to_string(vdir.join(shape_name).join("shape.txt")).unwrap();
        let st_at: usize = shape_txt
            .lines()
            .find_map(|l| l.strip_prefix("header statement ").and_then(|r| r.split_whitespace().next())?.parse().ok())
            .expect("shape.txt has header statement");
        let (stmt_words, nargs): (usize, usize) = shape_txt
            .lines()
            .find_map(|l| {
                let mut it = l.strip_prefix("statement_words ")?.split_whitespace();
                Some((it.next()?.parse().ok()?, it.next()?.parse().ok()?))
            })
            .expect("shape.txt has statement_words");
        assert_eq!(nargs, 4, "{shape_name} must declare 4 public argument words");
        assert!(
            !dsig_solana_wire::semvm::machine::varies(0, stmt_words),
            "{shape_name}: statement word 0 (entry_region) must be fixed by descriptor"
        );
        // Header statement layout: 1 length word + 6 book_digest words + 2 hash words, then SemVmStatement word 0 (entry_region).
        let idx = st_at + 9;
        let header_txt = std::fs::read_to_string(vdir.join(shape_name).join("header.txt")).unwrap();
        let entry_word = header_txt
            .lines()
            .filter(|l| !l.starts_with('#'))
            .find_map(|l| {
                let (i, hex) = l.split_once(" 0x")?;
                (i.parse::<usize>().ok()? == idx).then(|| u64::from_str_radix(hex, 16).unwrap())
            })
            .expect("header.txt contains entry_region word");
        assert_eq!(entry_word, 25, "{shape_name}: fixed descriptor header word {idx} must pin entry_region = 25");
        entry_idx[slot] = idx;
    }

    // 3. End-to-end check on verifier.sembook: honest entry-25 proof passes, while tampering ONLY
    // the entry_region word (25 -> 26) in the absorbed stream fails explicitly with non-Ok outcome.
    let vm = SemVmProgram::from_lean_book_bytes(&std::fs::read(vdir.join("verifier.sembook")).unwrap()).unwrap();
    let (_, _, proof25) = leg.prove([11; 32]).unwrap();
    let desc_plain = descriptor(&vdir, PLAIN).unwrap();
    let streams25 = proof25.streams().unwrap();
    assert_eq!(streams25[0][entry_idx[0]], 25, "honest absorbed header carries entry_region = 25");
    let ok25 = vm.execute(0, 0, 0, 1 << 24, ZERO, desc_plain.main_block(&streams25).unwrap()).unwrap();
    assert_eq!(ok25.statement.outcome, SemOutcome::Ok, "honest entry-25 proof must pass PLAIN descriptor");

    let mut streams26 = streams25;
    streams26[0][entry_idx[0]] = 26;
    let block26 = desc_plain.main_block(&streams26).unwrap();
    let ex26 = vm.execute(0, 0, 0, 1 << 24, ZERO, block26).unwrap();
    assert_ne!(ex26.statement.outcome, SemOutcome::Ok, "tampering entry_region 25 -> 26 must be refused by PLAIN descriptor");
}

/// Wire::Wit unary DoS control: an opening carrying `Wire::Wit(u64::MAX)` or total
/// witness index sum > 256 must be refused at decode time before `wire_hash` can run.
#[test]
fn huge_witness_index_in_opening_is_refused_before_hashing() {
    let terms = terms();
    let bad = CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Inp, Wire::Wit(u64::MAX), Wire::Out)] };
    let o = Opening { terms: terms.clone(), before: terms.fresh(), action: Move::Improve { next: bad } };
    assert!(Opening::from_bytes(&o.to_bytes()).is_none(), "Wire::Wit(u64::MAX) must be rejected at decode");
    let over = CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Wit(129), Wire::Wit(128), Wire::Out)] };
    let o2 = Opening { terms: terms.clone(), before: terms.fresh(), action: Move::Improve { next: over } };
    assert!(Opening::from_bytes(&o2.to_bytes()).is_none(), "wit index sum > 256 must be rejected at decode");
}
