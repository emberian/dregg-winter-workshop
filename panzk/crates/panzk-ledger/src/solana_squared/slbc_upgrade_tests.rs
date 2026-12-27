// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_solana_wire::ledger_run::Crossing;

use super::super::Delta;
use super::super::bounty::KernelPayout;
use super::super::bounty_hunter::Weights;
use super::super::step::{claims::key_of, tx_of, wide};
use super::*;

const CAP: u64 = 5_000_000;
/// Lean `SlbcUpgradeEmit.rate`: three in a thousand, of `2^64`.
const RATE: u64 = ((3u128 << 64) / 1000) as u64;
const CHARGED: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/slbc_upgrade_charged.slbc");
const FEELESS: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/slbc_upgrade_feeless.slbc");

fn offer(words: u32, gates: Vec<Gate>) -> Offer {
    Offer { given: vec![0, 1], outs: vec![2, 3, 4], words, gates }
}

/// Lean `SlbcUpgrade.charged`.
fn charged() -> Offer {
    use Gate::*;
    offer(9, vec![
        Lit { i: 5, n: CAP }, Diff { a: 1, b: 6, c: 5 }, Lit { i: 7, n: RATE }, Mul { a: 1, b: 7, lo: 8, hi: 3 }, Diff { a: 3, b: 2, c: 1 }, Diff { a: 1, b: 4, c: 0 },
    ])
}

/// Lean `SlbcUpgrade.feeless`.
fn feeless() -> Offer {
    use Gate::*;
    offer(7, vec![Lit { i: 5, n: CAP }, Diff { a: 1, b: 6, c: 5 }, Lit { i: 3, n: 0 }, Diff { a: 3, b: 2, c: 1 }, Diff { a: 1, b: 4, c: 0 }])
}

fn bytes(o: &Offer) -> (Vec<u8>, Vec<u8>) {
    let (c, order) = o.write();
    (c.encode(), order.encode(&c))
}

fn back((slbc, slrn): &(Vec<u8>, Vec<u8>)) -> Result<Offer, String> {
    read(&Circuit::decode(slbc).unwrap(), &Order::decode(slrn).unwrap(), 2)
}

/// The circuits are the ones that Lean's theorems are about, byte for byte, and each is read back.
#[test]
fn both_circuits_are_written_as_lean_writes_them() {
    for (o, lean, rows) in [(charged(), CHARGED, 9), (feeless(), FEELESS, 8)] {
        let b = bytes(&o);
        assert_eq!(b.0, lean);
        assert_eq!((back(&b), o.rows()), (Ok(o.clone()), rows));
        let (c, order) = o.write();
        assert!(run_ok(&c, &order));
    }
    let all = offer(9, vec![Gate::Add { a: 0, b: 1, s: 5 }, Gate::Tot { a: 0, b: 1, c: 6 }, Gate::Add { a: 5, b: 6, s: 7 }, Gate::Mul { a: 7, b: 5, lo: 2, hi: 3 }, Gate::Tot { a: 2, b: 3, c: 4 }, Gate::Lit { i: 8, n: !0 }]);
    assert_eq!(back(&bytes(&all)), Ok(all));
}

/// A circuit with a check left out, or with one more, is no list of gates, though its order still computes every word.
#[test]
fn a_row_less_or_more_is_not_read() {
    let (c, order) = feeless().write();
    let mut less = c.clone();
    less.rows.pop();
    assert!(run_ok(&less, &order));
    assert!(read(&less, &order, 2).is_err());
    let mut more = c.clone();
    more.rows.push(c.rows[1].clone());
    assert!(run_ok(&more, &order));
    assert!(read(&more, &order, 2).is_err());
    let mut other = c.clone();
    other.rows[2].0[2].terms.swap(0, 1);
    assert!(run_ok(&other, &order) && read(&other, &order, 2).is_err());
}

/// An identity is read back, and nothing shorter, longer or deeper than an account may have is one.
#[test]
fn an_identity_is_read_back() {
    let i = withdrawal(CAP);
    let b = i.to_bytes();
    assert_eq!(Ident::from_bytes(&b), Some(i));
    assert!((0..b.len()).all(|n| Ident::from_bytes(&b[..n]).is_none()));
    assert!(Ident::from_bytes(&[&b[..], &[0]].concat()).is_none());
    assert!(Ident::from_bytes(&[3; MOST_IDENT]).is_none());
    // A place far past every word: written in unary it would be four billion terms.
    let far = |i: u32| Ident { request: Rel::Eq(Poly::At(i), Poly::At(0)), floor: Rel::True };
    assert!(Ident::from_bytes(&far(u32::MAX).to_bytes()).is_none());
    assert!(goal(&far(u32::MAX), 9, &feeless(), &[1; 32]).unwrap_err().contains("a place past"));
    assert!(Ident::from_bytes(&far(MOST - 1).to_bytes()).is_some());
}

/// These are refused before a certificate is looked at.
#[test]
fn a_kernel_with_other_public_words_or_other_bytes_is_refused() {
    let [(slbc, slrn), (new, order)] = [charged(), feeless()].map(|o| bytes(&o));
    let kernel = KernelTerms { owner: [1; 32], sponsor: [2; 32], reward: 100, given: 2, weights: Weights::default(), max_steps: 8, max_nodes: 128, number: 0 };
    let t = FloorTerms { kernel, ident: withdrawal(CAP) };
    let was = KernelContract { slbc, slrn, principal: 0, bounty: 1 };
    let why = |slbc: &[u8], slrn: &[u8]| t.improved(&was, slbc, slrn, &[], &[1; 32]).unwrap_err();
    assert!(why(&new, &order).contains("the certificate is no proof"));
    let (fewer, o) = bytes(&Offer { outs: vec![2, 3], ..feeless() });
    assert!(why(&fewer, &o).contains("count of public words"));
    // The two halves of a product are written in an order and not read from it.
    let with_product = Offer { gates: [feeless().gates, vec![Gate::Mul { a: 0, b: 1, lo: 7, hi: 8 }]].concat(), words: 9, ..feeless() };
    let (c, mut o) = bytes(&with_product);
    let at = o.len() - 12;
    assert_eq!(o[at..at + 4], 7u32.to_le_bytes());
    o[at] = 8;
    assert!(why(&c, &o).contains("the one way there is"));
}

/// Another finder, count of rows, cap or offer is another goal, and the one without a finder is the one Lean wrote beside the root.
#[test]
fn goals_are_of_one_offer_and_one_finder() {
    let s = Statement::get().unwrap();
    let bare = term_hash(&s.goal(&withdrawal(CAP), 9, &feeless()).unwrap(), &BTreeSet::new());
    let hex: String = bare.iter().map(|b| format!("{b:02x}")).collect();
    assert!(crate::zolean_statement::GENESIS.lines().any(|l| l == format!("goal slbc_upgrade - feeless {hex}")), "{hex}");
    let g = |cap, rows, o: &Offer, f: u8| goal(&withdrawal(cap), rows, o, &[f; 32]).unwrap();
    let all: BTreeSet<_> = [g(CAP, 9, &feeless(), 1), g(CAP, 9, &feeless(), 2), g(CAP, 10, &feeless(), 1), g(CAP + 1, 9, &feeless(), 1), g(CAP, 9, &charged(), 1)].into();
    assert_eq!(all.len(), 5);
}

/// The kernel runs the steps to the goal that the receiver asks of each finder.
#[test]
fn the_kernel_takes_the_steps_for_each_finder() {
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts"));
    for finder in [[0x99; 32], [0; 32]] {
        let (wit, env) = Upgrade::Feeless.steps(dir, &finder).unwrap();
        let (run, proved) = wit.execute(&env).unwrap();
        assert_eq!(run.statement.outcome, crate::sem_vm::SemOutcome::Ok);
        assert_eq!(proved, goal(&withdrawal(CAP), 9, &feeless(), &finder).unwrap());
        println!("{} levels, {} expressions, {} facts", wit.levels.len(), wit.exprs.len(), wit.facts.len());
    }
}

/// An account whose kernel takes three in a thousand has the one without a fee in force, and its finder is paid. Nobody signs.
#[test]
#[ignore = "makes a kernel certificate: some gigabytes"]
fn a_certificate_swaps_the_kernel_of_an_account_and_pays_its_finder() {
    use std::time::Instant;
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts"));
    let (finder, thief) = ([0x99; 32], [0x98; 32]);
    let start = Instant::now();
    let (certificate, took) = Upgrade::Feeless.prove(dir, crate::zolean::kept::dir().as_deref(), &finder).unwrap();
    eprintln!("FLOOR_FACTORY proof_bytes={} prove={took:?} all={:?}", certificate.len(), start.elapsed());

    let weights = Weights { mul: 8, and: 1, shifted: 1, shout: 4 };
    let kernel = KernelTerms { owner: [1; 32], sponsor: [2; 32], reward: 100, given: 2, weights, max_steps: 8, max_nodes: 128, number: 0 };
    let t = FloorTerms { kernel, ident: withdrawal(CAP) };
    let [(slbc, slrn), (new, order)] = [charged(), feeless()].map(|o| bytes(&o));
    let was = KernelContract { slbc, slrn, principal: 1_000, bounty: 10_000 };
    // The receiver keeps its verdict on a certificate, so only the first check is one of the proof.
    let start = Instant::now();
    let (next, prize) = t.improved(&was, &new, &order, &certificate, &finder).unwrap();
    let verify = start.elapsed();
    let saved = was.weight(&kernel).unwrap() - next.weight(&kernel).unwrap();
    assert!(saved >= 8, "a product, at least");
    assert_eq!((prize as u128, next.principal, next.bounty, &next.slbc[..]), (100 * saved, 1_000, 10_000 - prize, FEELESS));

    // As a leg of the ledger.
    let (salt, key) = ([7, 8, 9, 10], key_of(&[0x55; 32]));
    let tx = |to| wide(&tx_of(&salt, &[Crossing::value(key_of(to), prize)], std::iter::once(key)));
    let st = LegStatement {
        tx: tx(&finder), key: wide(&key), nonce: 0, slot: 1, before: was.commitment(&kernel).unwrap(), after: next.commitment(&kernel).unwrap(),
        deltas: vec![Delta { asset: NATIVE, delta: -(prize as i64) }],
    };
    let improve = |finder, certificate: &[u8]| KernelMove::Improve { slbc: new.clone(), slrn: order.clone(), certificate: certificate.to_vec(), finder };
    let leg = |ident: Ident, action| FloorLeg { ident, leg: KernelLeg { terms: kernel, before: was.clone(), action, salt, payout: KernelPayout::Above, signature: None } };
    let check = |l: &FloorLeg, st: &LegStatement| l.check(&|d| *d, st, &st.digest());
    check(&leg(withdrawal(CAP), improve(finder, &certificate)), &st).unwrap();
    eprintln!("FLOOR_LEDGER rows=9,8 weight_saved={saved} prize={prize} verify={verify:?}");

    // The same bytes for another finder, another account's identity, another kernel in force, or changed.
    assert!(check(&leg(withdrawal(CAP), improve(thief, &certificate)), &st).unwrap_err().contains("by this finder"));
    assert!(check(&leg(withdrawal(CAP + 1), improve(finder, &certificate)), &st).unwrap_err().contains("by this finder"));
    assert!(check(&leg(withdrawal(CAP), improve(finder, &certificate)), &LegStatement { tx: tx(&thief), ..st.clone() }).unwrap_err().contains("credit the finder"));
    assert!(t.improved(&next, &new, &order, &certificate, &finder).unwrap_err().contains("weighs no less"));
    let mut broken = certificate.clone();
    let at = broken.len() / 2;
    broken[at] ^= 1;
    assert!(t.improved(&was, &new, &order, &broken, &finder).is_err());
    // A kernel that keeps the amount as its fee has no more rows, and this certificate is not of it.
    let mut takes = feeless();
    (takes.gates[2], takes.gates[3]) = (Gate::Lit { i: 2, n: 0 }, Gate::Diff { a: 2, b: 3, c: 1 });
    let (slbc, slrn) = bytes(&takes);
    assert!(t.improved(&was, &slbc, &slrn, &certificate, &finder).unwrap_err().contains("no proof that this kernel keeps the floor"));
    // The kernel bounty that asks for the same behaviour refuses this one: the fee is another.
    assert!(was.after(&kernel, &improve(finder, &certificate)).is_err());
}

/// Lean `SlbcRows.withheld`, which grants all but bit 63 by way of a word of its own, and `SlbcRows.whole`.
fn rights_kernels() -> [(Vec<u8>, Vec<u8>); 2] {
    let w = |i| form(0, &[(i, ShiftOp::Id)]);
    let kernel = |words, rows: Vec<Row>, defs: &[u32]| {
        let mut c = Offer { given: vec![0, 1], outs: vec![2], words, gates: vec![] }.write().0;
        c.rows = rows;
        let defs = defs.iter().zip(0..).map(|(x, row)| Def::Word { kind: Kind::Row, x: *x, row }).collect();
        (c.encode(), Order { inputs: vec![(0, 0), (1, 1)], defs }.encode(&c))
    };
    [kernel(4, vec![Row([w(0), w(1), w(3)]), Row([w(3), form(!0 >> 1, &[]), w(2)])], &[3, 2]), kernel(3, vec![Row([w(0), w(1), w(2)])], &[2])]
}

/// A circuit that is no list of gates has a goal too, the one that Lean wrote beside the root.
#[test]
fn a_goal_of_rows_is_the_one_that_lean_writes() {
    let [old, new] = rights_kernels();
    assert_eq!([&old.0[..], &new.0[..]], [include_bytes!("../../../panzk-zkvm/artifacts/slbc_rows_withheld.slbc").as_slice(), include_bytes!("../../../panzk-zkvm/artifacts/slbc_rows_whole.slbc")]);
    let decode = |k: &(Vec<u8>, Vec<u8>)| Circuit::decode(&k.0).unwrap();
    assert!(read(&decode(&new), &Order::decode(&new.1).unwrap(), 2).is_err());
    let s = Statement::rows().unwrap();
    // `shifts` has a term of every operation, so that the tables are compared as well.
    let mut shifts = decode(&new);
    shifts.rows[0].0[0] = form(0x8000_0000_0000_0005, &[(0, ShiftOp::Sll(3)), (1, ShiftOp::Srl(63)), (0, ShiftOp::Sar(2)), (1, ShiftOp::Rotr64(5)), (0, ShiftOp::Rotr32(7)), (1, ShiftOp::Sll32(4)), (0, ShiftOp::Srl32(9)), (1, ShiftOp::sll16(1))]);
    shifts.muls = vec![Mul([0, 1, 2, 0].map(|i| form(1, &[(i, ShiftOp::Sll(1))])))];
    for (label, c) in [("granted", decode(&new)), ("withheld", decode(&old)), ("shifts", shifts)] {
        let bare = term_hash(&s.row_goal(&rights(), 2, &c, 2).unwrap(), &BTreeSet::new());
        let hex: String = bare.iter().map(|b| format!("{b:02x}")).collect();
        assert!(crate::zolean_statement::GENESIS.lines().any(|l| l == format!("goal slbc_rows - {label} {hex}")), "{label} {hex}");
    }
    assert!(goal(&rights(), 2, &feeless(), &[1; 32]).is_err());
    assert_eq!(Ident::from_bytes(&rights().to_bytes()), Some(rights()));
}

/// The kernel that grants a right more takes the place of the one that withholds it, which no list of passes could show, since the two do not do the same.
#[test]
#[ignore = "makes a kernel certificate: some gigabytes"]
fn a_certificate_of_rows_swaps_a_kernel_that_does_something_else() {
    use std::time::Instant;
    let dir = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts"));
    let finder = [0x99; 32];
    let (certificate, took) = Upgrade::Granted.prove(dir, crate::zolean::kept::dir().as_deref(), &finder).unwrap();
    let [(slbc, slrn), (new, order)] = rights_kernels();
    let kernel = KernelTerms { owner: [1; 32], sponsor: [2; 32], reward: 100, given: 2, weights: Weights::default(), max_steps: 8, max_nodes: 64, number: 0 };
    let t = FloorTerms { kernel, ident: rights() };
    let was = KernelContract { slbc, slrn, principal: 0, bounty: 1_000 };
    let start = Instant::now();
    let (next, prize) = t.improved(&was, &new, &order, &certificate, &finder).unwrap();
    eprintln!("ROWS_LEDGER proof_bytes={} prove={took:?} verify={:?} prize={prize}", certificate.len(), start.elapsed());
    assert_eq!((next.slbc, next.bounty), (new.clone(), 1_000 - prize));
    let mut c = Circuit::decode(&new).unwrap();
    let o = Order::decode(&order).unwrap();
    // One that grants what is asked for and not held, and one that takes the grant from outside.
    c.rows[0].0[0] = c.rows[0].0[1].clone();
    assert!(t.improved(&was, &c.encode(), &o.encode(&c), &certificate, &finder).unwrap_err().contains("no proof that this kernel keeps the floor"));
    let given = Order { inputs: vec![(0, 0), (1, 1), (2, 2)], defs: vec![] };
    assert!(t.improved(&was, &new, &given.encode(&Circuit::decode(&new).unwrap()), &certificate, &finder).unwrap_err().contains("not given"));
    assert!(t.improved(&was, &new, &order, &certificate, &[0x98; 32]).is_err());
}
