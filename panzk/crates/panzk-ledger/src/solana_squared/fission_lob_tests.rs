// SPDX-License-Identifier: AGPL-3.0-or-later
//! The program of an order book's operations on what it must take and what it must not.
use super::super::fission::Rate;
use super::super::refusals::refused_by;
use super::*;
use crate::sem_vm::SemBinPcsPolicy;
use dsig_binfield::BinTarget;

const E80: BinZkProfile = BinZkProfile::Everyday80;
/// The price about which the tests quote: three lamports a unit.
const MID: u64 = 3 * SCALE;

fn key() -> LobKey {
    let terms = Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } };
    LobKey { terms, asset: 7, makers: vec![[1; 50], [2; 50], [3; 50]] }
}

fn quote(maker: u64, slot: u64, ask: bool, price: u64, qty: u64) -> LobOp {
    LobOp::Quote { maker, quote: Quote { slot, ask, price, qty } }
}

fn take(sell: bool, amount: u64, least: u64) -> LobOp {
    Ask { sell, amount, least }.into()
}

/// Four asks and four bids; slots 1 and 2 have one price, and slot 2 was posted first.
fn standing() -> Orderbook {
    let ops = [
        quote(1, 0, true, MID + 3_000, 500_000),
        quote(2, 2, true, MID + 1_000, 200_000),
        quote(1, 1, true, MID + 1_000, 300_001),
        quote(3, 3, true, MID + 7_000, 9_000_000),
        quote(1, 4, false, MID - 1_000, 400_003),
        quote(2, 5, false, MID - 2_000, 600_000),
        quote(3, 6, false, MID - 2_000, 100_000),
        quote(3, 7, false, MID - 9_000, 9_000_000),
    ];
    let (b, answers) = replay(&key(), &Orderbook::EMPTY, &ops).unwrap();
    assert!(answers.iter().all(|a| *a != Answer::Moved([0, 0])));
    b
}

fn paid(a: &Answer) -> u64 {
    let Answer::Paid(n) = a else { panic!("a taker's answer") };
    *n
}

/// `n` operations: quotes that move a little, cancellations, orders that meet one quote or several, and of 1,000 orders `probes` that ask
/// more than they are paid.
fn mixed(n: u64, probes: u64) -> Vec<LobOp> {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    (0..n)
        .map(|i| {
            x = x.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(i | 1);
            let r = |at: u32, m: u64| (x >> at) % m;
            let slot = r(8, 8);
            match r(20, 4) {
                0 => {
                    let ask = slot < 4;
                    let off = 1_000 + r(30, 8_000);
                    let qty = if r(44, 8) == 0 { 0 } else { 100_000 + r(33, 1_000_000) };
                    quote([1, 2, 1, 3, 1, 2, 3, 3][slot as usize], slot, ask, if ask { MID + off } else { MID - off }, qty)
                }
                _ => take(r(40, 2) == 1, 1_000 + r(33, 2_000_000), if r(24, 1_000) < probes { LIMIT } else { 1 }),
            }
        })
        .collect()
}

#[test]
fn the_program_takes_operations_as_the_book_does() {
    for (n, probes) in [(1, 0), (8, 0), (32, 500), (128, 900), (128, 0)] {
        let ops = mixed(n, probes);
        let (o, exec) = run(&key(), &standing(), &ops).unwrap();
        let s = &exec.statement;
        assert_eq!(s.outs[..3], [n, o.gained[0] as u64, o.gained[1] as u64]);
        assert_eq!(s.outs[3..], chain(&ops.iter().zip(&o.answers).flat_map(|(o, a)| o.blocks(a)).collect::<Vec<_>>()));
        assert!(o.after.backed() && o.after.ok());
        if n == 128 {
            assert!(o.steps > 128 && o.answers.iter().any(|a| matches!(a, Answer::Paid(n) if *n != 0)));
        }
    }
    // From nothing, with an order that finds nothing.
    let (o, _) = run(&key(), &Orderbook::EMPTY, &[take(true, 5, 0), quote(1, 0, false, MID, 1_000_000), take(true, 500_000, 1)]).unwrap();
    assert_eq!((paid(&o.answers[0]), o.answers[1]), (0, Answer::Moved([-3_000_000, 0])));
    assert_eq!(o.after.slots[0].owed, 495_000);
}

/// The best price first, and at one price the earlier quote, whatever slot it is in.
#[test]
fn price_then_time() {
    let b = standing();
    let after = |lamports: u64| replay(&key(), &b, &[take(false, lamports, 1)]).unwrap().0;
    let left = |b: &Orderbook| b.slots[..4].iter().map(|s| s.qty).collect::<Vec<_>>();
    assert_eq!(left(&b), [500_000, 300_001, 200_000, 9_000_000]);
    let some = after(300_000);
    assert_eq!((left(&some)[1], left(&some)[0]), (300_001, 500_000));
    assert!(left(&some)[2] < 200_000);
    let more = after(900_000);
    assert_eq!((left(&more)[2], left(&more)[0]), (0, 500_000));
    assert!(left(&more)[1] < 300_001);
    let all = after(2_000_000);
    assert_eq!(left(&all)[1..], [0, 0, 9_000_000]);
    assert!(left(&all)[0] < 500_000);
}

#[test]
fn an_order_is_filled_whole_or_not_at_all() {
    let b = standing();
    let one = |op: LobOp| run(&key(), &b, &[op]).unwrap().0;
    for sell in [false, true] {
        // Past two quotes and into a third.
        let ask = Ask { sell, amount: if sell { 1_050_000 } else { 2_000_000 }, least: 1 };
        let o = one(ask.into());
        let got = paid(&o.answers[0]);
        assert!(o.steps == 3 && got != 0);
        assert_eq!(one(Ask { least: got, ..ask }.into()).after, o.after);
        assert_eq!(one(Ask { least: got + 1, ..ask }.into()).after, b);
        let last = if sell { MID - 2_000 } else { MID + 3_000 };
        assert_eq!(one(LobOp::Take { ask, limit: Some(last) }).after, o.after);
        let short = if sell { last + 1 } else { last - 1 };
        assert_eq!((one(LobOp::Take { ask, limit: Some(short) }).after, one(Ask { amount: LIMIT - 1, ..ask }.into()).after), (b, b));
    }
}

/// What a maker may not do leaves the book as it was; and it can always take out what is its own.
#[test]
fn makers_and_their_slots() {
    let b = standing();
    let refused = |op: LobOp| {
        let (o, _) = run(&key(), &b, &[op]).unwrap();
        assert_eq!((o.after, &o.answers[..]), (b, &[Answer::Moved([0, 0])][..]));
    };
    refused(quote(2, 0, true, MID + 3_000, 1)); // another's slot
    refused(quote(2, 0, true, MID, 0));
    refused(quote(1, 0, true, MID - 1_000, 5)); // at the best bid
    refused(quote(1, 4, false, MID + 1_000, 5)); // at the best ask
    refused(quote(1, 0, true, 0, 5)); // no price
    refused(quote(1, 8, true, MID + 3_000, 5)); // no slot
    // A quote may take the place of the one it would cross.
    let (o, _) = run(&key(), &Orderbook::EMPTY, &[quote(1, 0, false, MID, 1_000), quote(1, 0, true, MID, 1_000)]).unwrap();
    assert_eq!(o.answers[1], Answer::Moved([3_000, -1_000]));
    // Trade, then everybody leaves with all there is but the takers' fees and what rounding left.
    let mut ops = mixed(64, 300);
    ops.extend((0..8).map(|i| quote([1, 2, 3, 0][i as usize % 4], i, false, 0, 0)));
    let after = run(&key(), &b, &ops).unwrap().0.after;
    let leave: Vec<LobOp> = after.slots.iter().zip(0..).map(|(s, i)| quote(s.maker, i, false, 0, 0)).collect();
    let (o, _) = run(&key(), &after, &leave).unwrap();
    assert_eq!(o.after.slots, Orderbook::EMPTY.slots);
    assert!(o.after.reserves.lamports < 200 && o.after.reserves.tokens < 200, "{:?}", o.after.reserves);
}

/// The outcome of the program on what `f` leaves of what honest lanes read.
fn with(at: &Orderbook, ops: &[LobOp], f: impl FnOnce(&mut Orderbook, &mut Vec<Taken>)) -> SemOutcome {
    let mut b = *at;
    let mut taken = ops.iter().map(|o| b.apply(&key().terms, o).unwrap()).collect();
    let mut start = *at;
    f(&mut start, &mut taken);
    execute(&key(), &start, ops, &taken).map_or(SemOutcome::Trap, |e| e.statement.outcome)
}

#[test]
fn wrong_advice_is_refused() {
    let b = standing();
    let ops = [take(true, 1_050_000, 1), take(false, 300_000, 1), quote(1, 4, false, MID - 1_500, 70_001), take(false, 2_000_000, 1)];
    assert_eq!(with(&b, &ops, |_, _| ()), SemOutcome::Ok);
    for i in 0..4 {
        for at in 0..2 {
            for d in [1u64, u64::MAX] {
                assert_ne!(with(&b, &ops, |_, t| t[i].steps[0][at] = t[i].steps[0][at].wrapping_add(d)), SemOutcome::Ok, "word {at} of operation {i}");
            }
        }
    }
    // That a buyer takes the whole quote, or not.
    assert_ne!(with(&b, &ops, |_, t| t[1].steps[0][2] ^= 1), SemOutcome::Ok);
    assert_ne!(with(&b, &ops, |_, t| t[3].steps[0][2] ^= 1), SemOutcome::Ok);
    assert_ne!(with(&b, &ops, |_, t| t[0].order_fee(1)), SemOutcome::Ok);
    // A maker's operation for a taker's lane, and the other way round.
    assert_ne!(with(&b, &ops, |_, t| t[0].op[0] |= 0b110), SemOutcome::Ok);
    assert_ne!(with(&b, &ops, |_, t| t[2].op[0] &= 0b011), SemOutcome::Ok);
    // Numbers over the limit in the book.
    let bad = |f: &dyn Fn(&mut Orderbook)| with(&b, &ops[1..2], |b, _| f(b));
    assert_ne!(bad(&|b| b.slots[7].owed = LIMIT), SemOutcome::Ok);
    assert_ne!(bad(&|b| b.next = LIMIT), SemOutcome::Ok);
    assert_ne!(bad(&|b| b.reserves.tokens = LIMIT), SemOutcome::Ok);
}

impl Taken {
    fn order_fee(&mut self, d: u64) {
        self.op[3] += d;
    }
}

#[test]
fn a_proof_is_of_its_statement_alone() {
    let ops = [mixed(12, 300), vec![LobOp::Take { ask: Ask { sell: true, amount: 9_000, least: 1 }, limit: Some(MID - 5_000) }]].concat();
    let (o, leg) = prove(&key(), &standing(), &ops, E80, [3; 32]).unwrap();
    let (before, after) = (standing().commitment(), o.after.commitment());
    leg.verify(&before, &after, &o.gained, E80).unwrap();
    let refused = |leg: &LobLeg, before: &Root, after: &Root, gained: &[i64; 2]| assert!(leg.verify(before, after, gained, E80).is_err());
    refused(&leg, &before, &after, &[o.gained[0] - 1, o.gained[1]]);
    refused(&leg, &before, &after, &[o.gained[0], o.gained[1] - 1]);
    let mut other = standing();
    other.slots[3].seq += 1;
    refused(&leg, &other.commitment(), &after, &o.gained);
    other = o.after;
    other.slots[7].owed += 1;
    refused(&leg, &before, &other.commitment(), &o.gained);
    refused(&LobLeg { orders: leg.orders - 1, ..leg.clone() }, &before, &after, &o.gained);
    // A maker that is said to have gained a lamport more.
    let mut answers = o.answers.clone();
    let i = answers.iter().position(|a| matches!(a, Answer::Moved(_))).unwrap();
    if let Answer::Moved(g) = &mut answers[i] {
        g[0] += 1;
    }
    let fills = chain(&ops.iter().zip(&answers).flat_map(|(o, a)| o.blocks(a)).collect::<Vec<_>>());
    refused(&LobLeg { fills, ..leg }, &before, &after, &o.gained);
}

/// A lane that is not the run's is refused by its own rows, or by the links to its neighbours where every row of it holds.
#[test]
fn lanes_that_were_changed_have_no_proof() {
    // An order past two quotes that is filled, one that is not, and a quote.
    let ops = [take(false, 2_000_000, 1), take(true, 1_050_000, LIMIT - 1), quote(2, 5, false, MID - 2_500, 5_000)];
    let (o, exec) = run(&key(), &standing(), &ops).unwrap();
    assert_eq!(o.steps, 7);
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Offchain);
    let proof = book().prove(&exec, &SemProveOptions::new(policy, [8; 32])).unwrap();
    book().verify(&exec.statement, &proof, &policy).unwrap();
    // Word `at` of lane `i` of region `k`, one more: the reserves, a slot's price, place, quantity and debt, and a slot as the order
    // would leave it. The carried words are after the two arguments.
    let n = exec.region_lane_inputs[TAKE as usize].len();
    let changed = |k: usize, i: usize, at: usize| {
        let mut e = exec.clone();
        e.region_lane_inputs[k][i][at] += 1;
        e
    };
    assert_eq!(n, 6);
    let taker = [2, 17, 18, 21, 22, 23, 24, 60, 61].map(|at| refused_by(book(), &changed(TAKE as usize, 3, at), TAKE as usize, 3));
    let maker = [3, 17, 47, 48].map(|at| refused_by(book(), &changed(MAKE as usize, 0, at), MAKE as usize, 0));
    let (call, product) = ("exec_link", "its products");
    assert_eq!(taker, ["arena_link", call, call, product, call, product, call, product, call]);
    assert_eq!(maker, [call, call, "hash_link", product]);
}
