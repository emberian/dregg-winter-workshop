// SPDX-License-Identifier: AGPL-3.0-or-later
//! The vectors of Lean's machine (`panzk/lean/AgileKatEmit.lean`), kernel terms, overflow, and a step under the ledger's own reading.

use super::*;
use ed25519_dalek::{Signer as _, SigningKey};

const KAT: &str = include_str!("../../../panzk-zkvm/artifacts/agile_kat.txt");

/* ------------------------------------------ the vectors' text ------------------------------------------ */

#[derive(Debug)]
enum S<'a> {
    Atom(&'a str),
    List(Vec<S<'a>>),
}

fn parse(line: &str) -> S<'_> {
    let mut open = vec![Vec::new()];
    let mut rest = line;
    while let Some(c) = rest.chars().next() {
        match c {
            '(' => open.push(Vec::new()),
            ')' => {
                let l = open.pop().expect("an open list");
                open.last_mut().expect("a list around it").push(S::List(l));
            }
            ' ' => {}
            _ => {
                let end = rest.find([' ', '(', ')']).unwrap_or(rest.len());
                open.last_mut().expect("a list around it").push(S::Atom(&rest[..end]));
                rest = &rest[end..];
                continue;
            }
        }
        rest = &rest[1..];
    }
    let [mut top] = <[Vec<S>; 1]>::try_from(open).expect("every list is closed");
    assert_eq!(top.len(), 1, "{line}");
    top.remove(0)
}

impl<'a> S<'a> {
    fn atom(&self) -> &'a str {
        let S::Atom(a) = self else { panic!("an atom, not {self:?}") };
        a
    }

    fn list(&self) -> &[S<'a>] {
        let S::List(l) = self else { panic!("a list, not {self:?}") };
        l
    }

    fn number(&self) -> Num {
        let digits = self.atom().strip_prefix("0x").expect("hexadecimal");
        let mut c = Num::ZERO;
        for (i, d) in digits.bytes().rev().enumerate() {
            c.0[i / 16] |= ((d as char).to_digit(16).expect("a digit") as u64) << (4 * (i % 16));
        }
        c
    }

    fn cell(&self) -> Cell {
        self.number().cell().expect("a cell")
    }

    fn cells(&self) -> Vec<Cell> {
        self.list().iter().map(S::cell).collect()
    }

    fn tapes(&self) -> Vec<Vec<Cell>> {
        self.list().iter().map(S::cells).collect()
    }

    fn nat(&self) -> u64 {
        self.atom().parse().expect("a number")
    }

    fn truth(&self) -> bool {
        match self.atom() {
            "t" => true,
            "f" => false,
            a => panic!("t or f, not {a}"),
        }
    }

    fn bits(&self) -> Bits {
        Bits(self.atom().strip_prefix('b').expect("a bit string").bytes().map(|b| b == b'1').collect())
    }

    /// The constructor and its arguments.
    fn node(&self) -> (&'a str, &[S<'a>]) {
        let (head, args) = self.list().split_first().expect("a constructor");
        (head.atom(), args)
    }

    fn tm(&self) -> Tm {
        let of = |t: &S| Box::new(t.tm());
        match self.node() {
            ("lit", [b]) => Tm::Lit(b.bits()),
            ("reg", [r]) => Tm::Reg(r.nat()),
            ("rd", [t, i]) => Tm::Rd(of(t), of(i)),
            ("hash", [a, b]) => Tm::Hash(of(a), of(b)),
            ("add", [a, b]) => Tm::Add(of(a), of(b)),
            ("mul", [a, b]) => Tm::Mul(of(a), of(b)),
            ("op", [o, a, b]) => Tm::Op(o.bits(), of(a), of(b)),
            ("sig", [k, m, r, s]) => Tm::Sig(of(k), of(m), of(r), of(s)),
            ("ext", [k]) => Tm::Ext(k.nat()),
            _ => panic!("a term, not {self:?}"),
        }
    }

    fn fm(&self) -> Fm {
        match self.node() {
            ("tt", []) => Fm::Tt,
            ("eq", [a, b]) => Fm::Eq(a.tm(), b.tm()),
            ("and", [f, g]) => Fm::And(Box::new(f.fm()), Box::new(g.fm())),
            ("or", [f, g]) => Fm::Or(Box::new(f.fm()), Box::new(g.fm())),
            _ => panic!("a formula, not {self:?}"),
        }
    }

    fn code(&self) -> Code {
        match self.node() {
            ("set", [e]) => Code::Set(e.tm()),
            ("assert", [f]) => Code::Assert(f.fm()),
            ("seq", [c, d]) => Code::Seq(Box::new(c.code()), Box::new(d.code())),
            ("loop", [n, c]) => Code::Loop(n.bits(), Box::new(c.code())),
            _ => panic!("a program, not {self:?}"),
        }
    }

    fn tms(&self) -> Tms {
        self.list().iter().map(S::tm).collect()
    }

    fn ports(&self) -> Ports {
        self.list().iter().map(|p| (p.list()[0].nat(), p.list()[1].bits())).collect()
    }

    fn labels(&self) -> Lbls {
        self.list().iter().map(|l| (l.list()[0].nat(), l.list()[1].code())).collect()
    }

    fn identity(&self) -> Identity {
        let [ports, exit, permitted] = self.list() else { panic!("an identity") };
        Identity { ports: ports.ports(), exit: exit.nat(), permitted: permitted.labels() }
    }

    fn implementation(&self) -> Impl {
        let [code, vk, rounds, bound, com, view, inv, labels] = self.list() else { panic!("an implementation") };
        Impl {
            code: code.code(),
            vk: vk.tms(),
            rounds: rounds.nat(),
            bound: bound.bits(),
            com: com.tm(),
            view: view.tms(),
            inv: inv.fm(),
            labels: labels.labels(),
        }
    }

    fn mig(&self) -> Mig {
        let [code, vk, rounds, bound] = self.list() else { panic!("a migration") };
        Mig { code: code.code(), vk: vk.tms(), rounds: rounds.nat(), bound: bound.bits() }
    }
}

/// The vectors of a kind, each with its line.
fn vectors(kind: &str) -> Vec<(&'static str, Vec<S<'static>>)> {
    let l: Vec<_> = KAT
        .lines()
        .filter_map(|line| {
            let S::List(mut l) = parse(line) else { panic!("{line}") };
            (l.remove(0).atom() == kind).then_some((line, l))
        })
        .collect();
    assert!(!l.is_empty(), "no vector of the kind {kind}");
    l
}

/// Lean `AgileKat.toy`.
struct Toy;

impl Interp for Toy {
    fn h(&self, a: &Num, b: &Num) -> Cell {
        const A: [u64; 4] = [0x2545f4914f6cdd1d, 0x27bb2ee687b0b0fd, 0x14057b7ef767814f, 0x5851f42d4c957f2d];
        const B: [u64; 4] = [0xd6e8feb86659fd93, 0x9e3779b97f4a7c15, 0xda942042e4dd58b5, 0x369dea0f31a53f85];
        // Sums and products of the low 256 bits.
        let add = |x: [u64; 4], y: [u64; 4]| {
            let mut carry = 0;
            std::array::from_fn(|i| {
                let t = x[i] as u128 + y[i] as u128 + carry;
                carry = t >> 64;
                t as u64
            })
        };
        let mul = |x: [u64; 4], y: [u64; 4]| {
            (0..16).filter(|k| k / 4 + k % 4 < 4).fold([0; 4], |sum, k| {
                let (t, at) = (x[k / 4] as u128 * y[k % 4] as u128, k / 4 + k % 4);
                add(sum, std::array::from_fn(|i| if i == at { t as u64 } else if i == at + 1 { (t >> 64) as u64 } else { 0 }))
            })
        };
        let t = add(add(mul(a.low().0, A), mul(b.low().0, B)), [0x3c6ef372fe94f82b, 0, 0, 0]);
        let mut h = add(t, [t[2], t[3], 0, 0]);
        h[3] &= u64::MAX >> 1;
        Cell(h)
    }

    fn sig(&self, k: &Num, m: &Num, r: &Num, s: &Num) -> Cell {
        let [k, m, r, s] = [k, m, r, s].map(|c| c.0[0]);
        Cell::from((k.wrapping_add(m.wrapping_mul(3)).wrapping_add(r.wrapping_mul(5)) == s) as u64)
    }

    fn ext(&self, k: u64, tapes: &Tapes) -> Cell {
        Cell::from((tapes.word(&Num::from(5), &Num::ZERO) == Cell::from(42 + k)) as u64)
    }
}

/// A machine whose registers are `regs`, the most recent first.
fn machine<'a>(tapes: &'a Tapes, regs: &[Cell]) -> Machine<'a, Toy> {
    let mut m = Machine::new(&Toy, tapes);
    m.regs.extend(regs.iter().rev().map(|c| Num::from(*c)));
    m
}

/* ------------------------------------------ the machine is Lean's ------------------------------------------ */

#[test]
fn the_unit_is_lean_s() {
    for (line, v) in vectors("alu") {
        let [o, a, b, r] = &v[..] else { panic!("{line}") };
        assert_eq!(alu64(o.nat(), &a.cell(), &b.cell()), r.cell(), "{line}");
    }
}

#[test]
fn terms_formulas_and_programs_are_lean_s() {
    for (line, v) in vectors("eval") {
        let [_, tapes, regs, t, r] = &v[..] else { panic!("{line}") };
        assert_eq!(machine(&Tapes::Each(tapes.tapes()), &regs.cells()).eval(&t.tm()), Ok(r.number()), "{line}");
    }
    for (line, v) in vectors("check") {
        let [_, tapes, regs, f, r] = &v[..] else { panic!("{line}") };
        assert_eq!(machine(&Tapes::Each(tapes.tapes()), &regs.cells()).check(&f.fm()), Ok(r.truth()), "{line}");
    }
    for (line, v) in vectors("go") {
        let [_, tapes, regs, c, r, after] = &v[..] else { panic!("{line}") };
        let tapes = Tapes::Each(tapes.tapes());
        let mut m = machine(&tapes, &regs.cells());
        assert_eq!(m.go(&c.code()), Ok(r.truth()), "{line}");
        let after = after.cells();
        assert_eq!((0..after.len() as u64).map(|r| m.reg(r).unwrap().cell().unwrap()).collect::<Vec<_>>(), after, "{line}");
    }
    for (line, v) in vectors("root") {
        let [_, t, state, r] = &v[..] else { panic!("{line}") };
        assert_eq!(root(&Toy, &t.tm(), &state.cells()), r.number().cell(), "{line}");
    }
}

#[test]
fn challenges_are_lean_s() {
    for (line, v) in vectors("chal") {
        let [_, seed, proof, whole, r] = &v[..] else { panic!("{line}") };
        assert_eq!(transcripts(&Toy, &seed.cell(), &proof.tapes(), 5), whole.cells(), "{line}");
        assert_eq!(fs_challenges(&Toy, &seed.cell(), &proof.tapes(), 5), r.cells(), "{line}");
    }
}

#[test]
fn proofs_are_taken_and_refused_as_in_lean() {
    let mut seen = [0; 2];
    for (line, v) in vectors("accepts") {
        let [_, code, vk, rounds, head, inn, out, seed, proof, r] = &v[..] else { panic!("{line}") };
        let (head, inn, out) = (head.cells(), inn.cells(), out.cells());
        let ctx = head.get(2).copied().unwrap_or_default();
        let st = Statement { roots: [head[0], head[1]], ctx, inn: &inn, out: &out, seed: seed.cell() };
        let want = if r.truth() { Verdict::Accept } else { Verdict::Reject };
        assert_eq!(accepts(&Toy, &code.code(), &vk.cells(), rounds.nat(), &st, &proof.tapes()), want, "{line}");
        seen[r.truth() as usize] += 1;
    }
    assert!(seen.iter().all(|n| *n > 20), "{seen:?}");
}

/* ------------------------------------------ the wallet's verifiers ------------------------------------------ */

fn n(k: u64) -> Tm {
    Tm::Lit(Bits::of(&Cell::from(k)))
}

/// Word `i` of tape `t`.
fn at(t: u64, i: u64) -> Tm {
    Tm::Rd(Box::new(n(t)), Box::new(n(i)))
}

fn hash(a: Tm, b: Tm) -> Tm {
    Tm::Hash(Box::new(a), Box::new(b))
}

fn plus(a: Tm, b: Tm) -> Tm {
    Tm::Add(Box::new(a), Box::new(b))
}

fn times(a: Tm, b: Tm) -> Tm {
    Tm::Mul(Box::new(a), Box::new(b))
}

fn all(l: impl IntoIterator<Item = Fm, IntoIter: DoubleEndedIterator>) -> Fm {
    l.into_iter().rev().reduce(|r, f| Fm::And(Box::new(f), Box::new(r))).expect("a formula")
}

fn seq(l: impl IntoIterator<Item = Code, IntoIter: DoubleEndedIterator>) -> Code {
    l.into_iter().rev().reduce(|r, c| Code::Seq(Box::new(c), Box::new(r))).expect("a program")
}

/// The chain of the words, closed by a zero.
fn chain(l: impl IntoIterator<Item = Tm, IntoIter: DoubleEndedIterator>) -> Tm {
    l.into_iter().rev().fold(n(0), |r, t| hash(t, r))
}

fn tree(a: Tm, b: Tm, c: Tm) -> Tm {
    hash(hash(a, b), c)
}

fn step_digest() -> Tm {
    chain([at(1, 2), at(1, 0), at(1, 1), at(2, 0), at(3, 0), at(2, 1), at(3, 1), at(2, 2), at(3, 2)])
}

fn assets(m: u64) -> Fm {
    all([0, 1].map(|j| Fm::Eq(plus(at(m, j), at(2, j)), plus(at(m, j + 3), at(3, j)))))
}

fn guard(m: u64) -> Fm {
    let stays = all([Fm::Eq(at(3, 0), n(0)), Fm::Eq(at(3, 1), n(0)), Fm::Eq(at(m, 5), at(m, 2))]);
    let signed = Tm::Sig(Box::new(at(m, 2)), Box::new(step_digest()), Box::new(at(m, 6)), Box::new(at(m, 7)));
    Fm::Or(Box::new(stays), Box::new(Fm::Eq(signed, n(1))))
}

fn opens_tree(m: u64) -> Fm {
    all([0, 1].map(|r| Fm::Eq(tree(at(m, 3 * r), at(m, 3 * r + 1), at(m, 3 * r + 2)), at(1, r))))
}

fn direct_code() -> Code {
    let opens = |r: u64| Fm::Eq(chain([0, 1, 2].map(|i| at(5, 3 * r + i))), at(1, r));
    Code::Assert(all([opens(0), opens(1), assets(5), guard(5)]))
}

fn tree_code() -> Code {
    Code::Assert(all([opens_tree(5), assets(5), guard(5)]))
}

fn fold_body() -> Code {
    let reg = Tm::Reg;
    let word = |t: u64, i: Tm| Tm::Rd(Box::new(n(t)), Box::new(i));
    seq([
        Code::Set(plus(reg(2), times(plus(word(7, reg(0)), word(2, reg(0))), word(4, reg(0))))),
        Code::Set(plus(reg(2), times(plus(word(7, plus(reg(1), n(3))), word(3, reg(1))), word(4, reg(1))))),
        Code::Set(plus(reg(2), n(1))),
    ])
}

fn fold_code() -> Code {
    seq([
        Code::Assert(all([opens_tree(7), guard(7)])),
        Code::Set(n(0)),
        Code::Set(n(0)),
        Code::Set(n(0)),
        Code::Loop(Bits::of(&Cell::from(2)), Box::new(fold_body())),
        Code::Assert(Fm::Eq(Tm::Reg(2), Tm::Reg(1))),
    ])
}

fn chain_com() -> Tm {
    chain([0, 1, 2].map(|i| at(0, i)))
}

fn tree_com() -> Tm {
    tree(at(0, 1), at(0, 2), at(0, 0))
}

fn implementation(code: Code, rounds: u64, bound: u64, com: Tm, view: [u64; 3]) -> Impl {
    let bound = Bits::of(&Cell::from(bound));
    Impl { code, vk: vec![], rounds, bound, com, view: view.map(|i| at(0, i)).to_vec(), inv: Fm::Tt, labels: vec![] }
}

fn direct() -> Impl {
    implementation(direct_code(), 0, 0, chain_com(), [0, 1, 2])
}

fn fold() -> Impl {
    implementation(fold_code(), 2, 1, tree_com(), [1, 2, 0])
}

fn mig(f: Fm) -> Mig {
    Mig { code: Code::Assert(f), vk: vec![], rounds: 0, bound: Bits::default() }
}

#[test]
fn the_named_verifiers_are_lean_s() {
    let ports: Ports = [1, 1, 3].map(|k| (k, Bits::default())).to_vec();
    let (chained, treed) = (chain([0, 1, 2].map(|i| at(5, i))), tree(at(5, 0), at(5, 1), at(5, 2)));
    let moves = |a: &Tm, b: &Tm| mig(all([Fm::Eq(a.clone(), at(1, 0)), Fm::Eq(b.clone(), at(1, 1))]));
    let attested_code = Code::Assert(Fm::Eq(Tm::Ext(7), n(1)));
    let attested = Impl { vk: vec![Tm::Lit(Bits(vec![false]))], labels: vec![(7, direct_code())], ..implementation(attested_code, 0, 0, chain_com(), [0, 1, 2]) };
    for (line, v) in vectors("value") {
        let [name, class, x] = &v[..] else { panic!("{line}") };
        let same = match (class.atom(), name.atom()) {
            ("ports", "walletPorts") => x.ports() == ports,
            ("identity", "wallet") => x.identity() == Identity { ports: ports.clone(), exit: 0, permitted: vec![] },
            ("identity", "attestedIdentity") => x.identity() == Identity { ports: ports.clone(), exit: 1, permitted: vec![(7, direct_code()), (0, fold_code())] },
            ("tm", "chainCom") => x.tm() == chain_com(),
            ("tm", "treeCom") => x.tm() == tree_com(),
            ("tm", "stepDigest") => x.tm() == step_digest(),
            ("tms", "chainView") => x.tms() == direct().view,
            ("tms", "treeView") => x.tms() == fold().view,
            ("code", "directCode") => x.code() == direct_code(),
            ("code", "treeCode") => x.code() == tree_code(),
            ("code", "foldBody") => x.code() == fold_body(),
            ("code", "foldCode") => x.code() == fold_code(),
            ("impl", "directImpl") => x.implementation() == direct(),
            ("impl", "treeImpl") => x.implementation() == implementation(tree_code(), 0, 0, tree_com(), [1, 2, 0]),
            ("impl", "foldImpl") => x.implementation() == fold(),
            ("impl", "attested") => x.implementation() == attested,
            ("mig", "toTree") => x.mig() == moves(&chained, &treed),
            ("mig", "toChain") => x.mig() == moves(&treed, &chained),
            ("mig", "stay") => x.mig() == mig(Fm::Eq(at(1, 0), at(1, 1))),
            _ => panic!("no transcription of {line}"),
        };
        assert!(same, "{line}");
    }
}

/* ------------------------------------------ overflow ------------------------------------------ */

const HIGH: Cell = Cell([0, 0, 0, 1 << 63]);

fn run(code: &Code) -> Verdict {
    accepts(&Toy, code, &[], 0, &Statement { roots: [HIGH; 2], ctx: Cell::ZERO, inn: &[], out: &[], seed: Cell::ZERO }, &[])
}

/// `2^k`.
fn power(k: usize) -> Tm {
    Tm::Lit(Bits([vec![false; k], vec![true]].concat()))
}

#[test]
fn what_does_not_fit_is_neither_taken_nor_refused() {
    let high = || at(1, 0);
    let top = || power(1023);
    // Past a word there is room: these are true of the numbers, and the last false of them and true of their low 256 bits.
    for f in [Fm::Eq(times(high(), high()), power(510)), Fm::Eq(plus(high(), high()), power(256)), Fm::Eq(power(1023), top())] {
        assert_eq!(run(&Code::Assert(f)), Verdict::Accept);
    }
    assert_eq!(run(&Code::Assert(Fm::Eq(plus(high(), high()), n(0)))), Verdict::Reject);
    // Past the machine each is true of the numbers, and never taken.
    for f in [
        Fm::Eq(times(top(), top()), times(top(), top())),
        Fm::Eq(plus(top(), top()), plus(top(), top())),
        Fm::Eq(power(1024), power(1024)),
        Fm::And(Box::new(Fm::Tt), Box::new(Fm::Eq(times(top(), n(2)), times(n(2), top())))),
        Fm::Eq(plus(top(), top()), n(0)),
        Fm::Eq(Tm::Reg(MAX_NUMERAL + 1), n(0)),
    ] {
        assert!(!has_room(&Code::Assert(f.clone())));
        assert_eq!(run(&Code::Assert(f)), Verdict::Overflow);
    }
    // The number of an operation is not cut to a word: 2^64 has no meaning, and is not the sum.
    let op = Bits::of(&Cell([0, 1, 0, 0]));
    assert_eq!(run(&Code::Assert(Fm::Eq(Tm::Op(op, Box::new(n(1)), Box::new(n(2))), n(3)))), Verdict::Overflow);
    // An overflow that is only written into a register, and one after a failed assertion.
    let lost = Code::Set(times(top(), top()));
    assert_eq!(run(&lost), Verdict::Overflow);
    assert_eq!(run(&seq([Code::Assert(Fm::Eq(n(0), n(1))), lost])), Verdict::Overflow);
    // What the numbers never needed is not computed: Lean says true and false of these.
    let over = || Box::new(Fm::Eq(times(top(), top()), n(0)));
    assert_eq!(run(&Code::Assert(Fm::Or(Box::new(Fm::Tt), over()))), Verdict::Accept);
    assert_eq!(run(&Code::Assert(Fm::And(Box::new(Fm::Eq(n(0), n(1))), over()))), Verdict::Reject);
}

/// A program that overflows on some tapes and not on these is told apart from one that never does.
#[test]
fn room_is_for_every_tape() {
    // The balance, four times by itself: 1,280 bits of a large one, and 1 of the zero that is there.
    let word = || at(5, 0);
    let fifth = Code::Assert(Fm::Eq(times(times(times(times(word(), word()), word()), word()), word()), n(0)));
    assert_eq!(run(&fifth), Verdict::Accept);
    assert!(!has_room(&fifth));
    // A register that a loop squares, seven turns of it and nine.
    let squares = |turns: u64| seq([Code::Set(n(4)), Code::Loop(Bits::of(&Cell::from(turns)), Box::new(Code::Set(times(Tm::Reg(0), Tm::Reg(0)))))]);
    for turns in 0..12 {
        assert_eq!(has_room(&squares(turns)), turns <= 8, "{turns}");
        // The number is 2^(2^(turns + 1)), of one bit more.
        assert_eq!(run(&squares(turns)), if turns <= 8 { Verdict::Accept } else { Verdict::Overflow }, "{turns}");
    }
    for im in [direct(), implementation(tree_code(), 0, 0, tree_com(), [1, 2, 0]), fold()] {
        assert!(im.has_room());
        assert!(!Impl { com: plus(at(0, 0), at(0, 1)), ..im.clone() }.has_room(), "a root is a word");
        assert!(!Impl { inv: Fm::Eq(power(1024), power(1024)), ..im }.has_room());
    }
}

/// Registers past those that a statement can name are forgotten, and no other.
#[test]
fn a_long_run_keeps_the_registers_it_can_name() {
    let tapes = Tapes::Each(vec![]);
    let mut m = Machine::new(&Toy, &tapes);
    let count = Code::Loop(Bits::of(&Cell::from(5_000)), Box::new(Code::Set(plus(Tm::Reg(0), n(1)))));
    assert_eq!(m.go(&count), Ok(true));
    assert!((0..=MAX_NUMERAL).all(|r| m.reg(r) == Ok(Num::from(5_000 - r))));
    assert!(m.reg(MAX_NUMERAL + 1).is_err() && m.regs.len() <= 2 * KEPT);
}

#[test]
fn a_run_ends() {
    let forever = |k: usize| Code::Loop(Bits([vec![false; k], vec![true]].concat()), Box::new(Code::Assert(Fm::Tt)));
    assert_eq!(run(&forever(10)), Verdict::Accept);
    for k in [30, 63, 64, 255, 300] {
        assert_eq!(run(&forever(k)), Verdict::Overflow, "2^{k} turns");
        assert!(!has_room(&forever(k)));
    }
}

/* ------------------------------------------ kernel terms ------------------------------------------ */

/// An interface with every constructor, whose ids are in no order, and two names more.
fn names_text() -> String {
    let id = |i: usize| (i * 7 + 3) % 32 + 100;
    let names = CTORS.iter().map(|(_, n, _)| if n.starts_with("Nat.") { n.to_string() } else { format!("PanZk.ZkLean.{n}") });
    let names: Vec<_> = names.chain(["Nat".into(), "PanZk.ZkLean.AgileVerifier.Tm".into()]).collect();
    let lines = names.iter().enumerate().map(|(i, n)| format!("{n} {}\n", id(i)));
    format!("ZLNAMES 1\n{}\n{}", names.len(), lines.collect::<String>())
}

fn names() -> AgileNames {
    AgileNames::parse(&names_text()).expect("the names")
}

/// `x` is read back from its term, and its term is written back from `x`.
fn there_and_back<T: PartialEq + std::fmt::Debug>(x: T, encode: impl Fn(&T) -> CodeTerm, decode: impl Fn(&CodeTerm) -> Read<T>) {
    let t = encode(&x);
    let back = decode(&t);
    assert_eq!(back.as_ref(), Ok(&x));
    assert_eq!(encode(&back.expect("it is read")), t);
}

#[test]
fn a_term_is_read_as_what_it_was_written_from() {
    let k = names();
    let tm = |t: Tm| there_and_back(t, |t| k.encode_tm(t), |t| k.decode_tm(t));
    let code = |c: Code| there_and_back(c, |c| k.encode_code(c), |t| k.decode_code(t));
    let implementation = |i: Impl| {
        code(i.code);
        tm(i.com);
        there_and_back(i.bound, |b| k.encode_bits(b), |t| k.decode_bits(t));
        there_and_back(i.rounds, |n| k.encode_nat(*n), |t| k.decode_nat(t));
        there_and_back(i.inv, |f| k.encode_fm(f), |t| k.decode_fm(t));
        there_and_back(i.labels, |l| k.encode_lbls(l), |t| k.decode_lbls(t));
        for l in [i.vk, i.view] {
            there_and_back(l, |l| k.encode_tms(l), |t| k.decode_tms(t));
        }
    };
    for (_, v) in vectors("value") {
        match v[1].atom() {
            "ports" => there_and_back(v[2].ports(), |p| k.encode_ports(p), |t| k.decode_ports(t)),
            "identity" => {
                let i = v[2].identity();
                there_and_back(i.ports, |p| k.encode_ports(p), |t| k.decode_ports(t));
                there_and_back(i.permitted, |l| k.encode_lbls(l), |t| k.decode_lbls(t));
            }
            "tm" => tm(v[2].tm()),
            "tms" => there_and_back(v[2].tms(), |l| k.encode_tms(l), |t| k.decode_tms(t)),
            "code" => code(v[2].code()),
            "impl" => implementation(v[2].implementation()),
            "mig" => code(v[2].mig().code),
            c => panic!("{c}"),
        }
    }
    vectors("eval").iter().for_each(|(_, v)| tm(v[3].tm()));
    vectors("go").iter().for_each(|(_, v)| code(v[3].code()));
    vectors("check").iter().for_each(|(_, v)| there_and_back(v[3].fm(), |f| k.encode_fm(f), |t| k.decode_fm(t)));
    there_and_back(vec![(4, Bits(vec![true, false, true, false])), (0, Bits::default())], |p| k.encode_ports(p), |t| k.decode_ports(t));
    there_and_back(MAX_NUMERAL, |n| k.encode_nat(*n), |t| k.decode_nat(t));
    there_and_back(Bits(vec![false; 1000]), |b| k.encode_bits(b), |t| k.decode_bits(t));
    // One value, two strings, two terms.
    assert_ne!(k.encode_bits(&Bits(vec![true])), k.encode_bits(&Bits(vec![true, false])));
}

#[test]
fn a_term_that_is_not_a_verifier_s_is_named() {
    let k = names();
    let c = |c: Ctor| CodeTerm::Const(k.ids[c as usize], vec![]);
    let app = |f: CodeTerm, l: Vec<CodeTerm>| l.into_iter().fold(f, |f, a| CodeTerm::App(Box::new(f), Box::new(a)));
    let zero = || k.encode_tm(&n(0));
    let found = |t: &CodeTerm| match k.decode_tm(t) {
        Err(AgileError::Term { found, .. }) => found,
        r => panic!("{r:?}"),
    };
    let stranger = CodeTerm::Const(100_000, vec![]);
    assert_eq!(found(&stranger), "constant 100000, which is no constructor of a verifier");
    assert_eq!(found(&app(c(Ctor::Add), vec![zero(), stranger])), "constant 100000, which is no constructor of a verifier");
    assert_eq!(found(&app(c(Ctor::Add), vec![zero()])), "AgileVerifier.Tm.add applied to 1 of 2 arguments");
    assert_eq!(found(&app(c(Ctor::Add), vec![zero(), zero(), zero()])), "AgileVerifier.Tm.add applied to 3 of 2 arguments");
    assert_eq!(found(&app(c(Ctor::Sig), vec![zero(), zero(), zero(), zero(), zero()])), "an application to more than four arguments");
    assert_eq!(found(&app(CodeTerm::Const(k.ids[Ctor::Add as usize], vec![0]), vec![zero(), zero()])), "AgileVerifier.Tm.add at 1 universe levels");
    assert_eq!(found(&c(Ctor::Tt)), "AgileVerifier.Fm.tt");
    assert_eq!(found(&app(c(Ctor::Reg), vec![c(Ctor::BitsNil)])), "VaultFloor.Bits.nil");
    assert_eq!(found(&app(c(Ctor::Lit), vec![c(Ctor::Zero)])), "Nat.zero");
    assert_eq!(found(&app(c(Ctor::Reg), vec![app(c(Ctor::Succ), vec![k.encode_nat(MAX_NUMERAL)])])), "one above 1023");
    let deep = |d: usize| (1..d).fold(zero(), |t, _| app(c(Ctor::Add), vec![t, zero()]));
    assert!(k.decode_tm(&deep(MAX_DEPTH)).is_ok());
    assert_eq!(found(&deep(MAX_DEPTH + 1)), "a nesting deeper than 1024");
    // A list is closed by its own `nil`.
    let open = app(c(Ctor::TmsCons), vec![zero(), c(Ctor::LblsNil)]);
    assert_eq!(k.decode_tms(&open), wrong("a list of terms", "AgileVerifier.Lbls.nil"));
    assert!(k.decode_ports(&c(Ctor::LblsNil)).is_err() && k.decode_lbls(&c(Ctor::PortsNil)).is_err());
    assert!(k.decode_fm(&zero()).is_err() && k.decode_code(&c(Ctor::Tt)).is_err());
}

#[test]
fn an_interface_without_a_constructor_is_refused() {
    let text = names_text();
    let without = text.replace("AgileVerifier.Code.loop ", "AgileVerifier.Code.lop ");
    assert_eq!(AgileNames::parse(&without), Err(AgileError::Missing("AgileVerifier.Code.loop")));
    assert!(matches!(AgileNames::parse(&text.replace("ZLNAMES 1", "ZLNAMES 2")), Err(AgileError::Names(_))));
}

/* ------------------------------------------ the ledger's reading ------------------------------------------ */

/// The context the holder signs a step in.
const CONTEXT: Cell = Cell([41, 0, 0, 0]);

/// The roots of a step of the wallet and its first message. The holder signs the digest of the step in which `inn` comes in and `said`
/// goes out.
fn step(im: &Impl, state: impl Fn([Cell; 3]) -> Vec<Cell>, old: [Cell; 2], new: [Cell; 2], inn: &[Cell], said: &[Cell]) -> ([Cell; 2], Vec<Cell>) {
    let key = SigningKey::from_bytes(&[7; 32]);
    let k = Cell::from_be_bytes(key.verifying_key().as_bytes());
    let words = |[a, b]: [Cell; 2]| [a, b, k];
    let roots = [old, new].map(|b| root(&Production, &im.com, &state(words(b))).expect("a root"));
    let tapes = Tapes::Each(vec![vec![], roots.into_iter().chain([CONTEXT]).collect(), inn.to_vec(), said.to_vec()]);
    let digest = Machine::new(&Production, &tapes).eval(&step_digest()).expect("a digest");
    let sig = key.sign(&digest.low().to_be_bytes()).to_bytes();
    let half = |i: usize| Cell::from_be_bytes(sig[32 * i..32 * (i + 1)].try_into().expect("half a signature"));
    (roots, [words(old), words(new)].concat().into_iter().chain([half(0), half(1)]).collect())
}

#[test]
fn a_signed_step_is_taken_and_its_signature_is_of_that_step() {
    let im = direct();
    let taken = |new: [u64; 2], out: [u64; 2], said: [u64; 2], ctx: u64| {
        let (out, said) = (out.map(Cell::from), said.map(Cell::from));
        let (roots, message) = step(&im, |s| s.to_vec(), [100, 200].map(Cell::from), new.map(Cell::from), &[], &said);
        im.accepts(&Production, &Statement { roots, ctx: ctx.into(), inn: &[], out: &out, seed: Cell::ZERO }, &[message])
    };
    assert_eq!(taken([60, 200], [40, 0], [40, 0], 41), Verdict::Accept);
    // Everything else holds of these: the roots open and the assets add up.
    assert_eq!(taken([59, 200], [41, 0], [40, 0], 41), Verdict::Reject);
    assert_eq!(taken([60, 200], [40, 0], [0, 40], 41), Verdict::Reject);
    // The same step, with the same signature, one event later or earlier.
    assert_eq!(taken([60, 200], [40, 0], [40, 0], 42), Verdict::Reject);
    assert_eq!(taken([60, 200], [40, 0], [40, 0], 40), Verdict::Reject);
    // The holder's signature, with one half changed.
    let out = [40, 0].map(Cell::from);
    let (roots, mut message) = step(&im, |s| s.to_vec(), [100, 200].map(Cell::from), [60, 200].map(Cell::from), &[], &out);
    message[7].0[0] ^= 1;
    assert_eq!(im.accepts(&Production, &Statement { roots, ctx: CONTEXT, inn: &[], out: &out, seed: Cell::ZERO }, &[message]), Verdict::Reject);
}

#[test]
fn an_honest_proof_of_fold_is_taken_whatever_its_balances_are() {
    let im = fold();
    let verdict = |old: Cell, new: Cell, inn: Cell, out: Cell| {
        let (inn, out) = ([inn], [out]);
        let (roots, message) = step(&im, |[a, b, k]| vec![k, a, b], [old, old], [new, old], &inn, &out);
        im.accepts(&Production, &Statement { roots, ctx: CONTEXT, inn: &inn, out: &out, seed: Cell::ONE }, &[message, vec![], vec![]])
    };
    let most = Cell::from(u64::MAX);
    assert_eq!(verdict(most, most, most, most), Verdict::Accept);
    assert_eq!(verdict(most, Cell::from(u64::MAX - 40), Cell::ZERO, Cell::from(40)), Verdict::Accept);
    assert_eq!(verdict(most, Cell::from(u64::MAX - 39), Cell::ZERO, Cell::from(40)), Verdict::Reject);
    let vast = Cell([0, 0, 0, 1 << 8]);
    assert_eq!(verdict(vast, vast, Cell::ZERO, Cell::ZERO), Verdict::Accept);
    assert_eq!(verdict(vast, vast, Cell::ONE, Cell::ZERO), Verdict::Reject);
}
