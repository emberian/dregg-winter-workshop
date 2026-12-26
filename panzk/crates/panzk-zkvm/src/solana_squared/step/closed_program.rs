// SPDX-License-Identifier: AGPL-3.0-or-later
//! A key that is a program (Lean `SolanaSquaredBook/ClosedProgramSpec`, `ClosedProgram`).
//!
//! An account's key may be a program of the verifier machine ([`crate::agile_verifier`]: a bounded program over words that reads its key, a statement and a
//! message, hashes, computes and asserts). The closed step book has a lane for each of its [`programs`], compiled from the program, and that lane takes a leg
//! of such an account when the program accepts it: on the commitment before, the commitment after and the leg's digest; on what comes in and goes out at two
//! ports, lamports and one asset; and on a message that whoever makes the leg has. The message, and every signature it asks for, stay with the maker of the
//! batch: the proof names none of them.
//!
//! The lane reads the machine's symbols as the step book has them. A word is four words of 64 bits, the hash is the book's ([`super::super::h`]), a signature is a
//! one-time signature under a tree of one-time keys ([`super::super::Keys`]) by the key whose number is the low word of its third operand, and no external verifier
//! answers. [`Lane::of`] runs a program so, and keeps what the lane is told beside the tapes: which side of each `or` holds, and where each signature is.
//!
//! A lane does less than the machine: a product, a shift by a word, a carry-less product, a number of more than 256 bits and a sum that leaves them stop it.
//! So [`Lane::of`] is `None` for a leg whose program would have to do one of those, as it is for a leg the program refuses.

use std::sync::OnceLock;

use super::super::{KEY_DEPTH, Moves, Root, Signature, ZERO, chain_from, h, sig_ok};
use crate::agile_verifier::{Bits, Code, Fm, Tm};

/// A program that keys may be, and how many words the tape of such a key has (Lean `Prog`).
#[derive(Clone, Debug)]
pub struct Program {
    pub code: Code,
    pub key_words: usize,
}

fn n(x: u64) -> Tm {
    Tm::Lit(Bits((0..64 - x.leading_zeros()).map(|i| x >> i & 1 == 1).collect()))
}

fn at(t: u64, i: u64) -> Tm {
    Tm::Rd(Box::new(n(t)), Box::new(n(i)))
}

fn hash(a: Tm, b: Tm) -> Tm {
    Tm::Hash(Box::new(a), Box::new(b))
}

fn all(l: impl IntoIterator<Item = Fm, IntoIter: DoubleEndedIterator>) -> Fm {
    l.into_iter().rev().reduce(|r, f| Fm::And(Box::new(f), Box::new(r))).expect("a formula")
}

/// The chain of the words, closed by a zero.
fn closed(l: impl IntoIterator<Item = Tm, IntoIter: DoubleEndedIterator>) -> Tm {
    l.into_iter().rev().fold(n(0), |r, t| hash(t, r))
}

/// Lean `assetsAt 5`: each asset's equation, between the old balances of the message and the new.
fn assets() -> Fm {
    let plus = |a, b| Tm::Add(Box::new(a), Box::new(b));
    all([0, 1].map(|j| Fm::Eq(plus(at(5, j), at(2, j)), plus(at(5, j + 3), at(3, j)))))
}

/// Lean `guardAt 5`: no asset leaves and the key stays, or the holder of the old key signed the step's digest.
fn guard() -> Fm {
    let stays = all([Fm::Eq(at(3, 0), n(0)), Fm::Eq(at(3, 1), n(0)), Fm::Eq(at(5, 5), at(5, 2))]);
    let digest = closed([at(1, 2), at(1, 0), at(1, 1), at(2, 0), at(3, 0), at(2, 1), at(3, 1), at(2, 2), at(3, 2)]);
    let signed = Tm::Sig(Box::new(at(5, 2)), Box::new(digest), Box::new(at(5, 6)), Box::new(at(5, 7)));
    Fm::Or(Box::new(stays), Box::new(Fm::Eq(signed, n(1))))
}

/// The place in [`programs`] of an account that a panel of arbiters lets go.
pub const PANEL: usize = 2;
/// Places of a panel (Lean `CrossRoot.seats`).
pub const PANEL_SEATS: usize = 8;

/// Lean `CrossRoot.panelCode`: such an account pays once, on the seals of as many arbiters as its panel asks, of one outcome in one view ([`crate::solana_squared::atomic::panel`]).
fn panel() -> Code {
    let b = |t: Tm| Box::new(t);
    let (and, or) = (|f: Fm, g: Fm| Fm::And(Box::new(f), Box::new(g)), |f: Fm, g: Fm| Fm::Or(Box::new(f), Box::new(g)));
    let seq = |l: Vec<Code>| l.into_iter().rev().reduce(|r, c| Code::Seq(Box::new(c), Box::new(r))).expect("a program");
    let plus = |x, y| Tm::Add(b(x), b(y));
    let bits = |x| match n(x) {
        Tm::Lit(x) => x,
        _ => unreachable!("a number"),
    };
    let below = |x, y| Tm::Op(bits(4), b(x), b(y));
    let short = |r| Fm::Eq(Tm::Op(bits(0), b(Tm::Reg(r)), b(n(0))), Tm::Reg(r));
    let nth = |k, r| Tm::Rd(b(n(5)), b(plus(Tm::Reg(r), n(k))));
    let is = |r, x| Fm::Eq(Tm::Reg(r), n(x));
    let read = |l: &[(u64, u64)]| l.iter().map(|(t, i)| Code::Set(at(*t, *i))).collect::<Vec<_>>();
    let start = [read(&[(5, 3), (5, 1), (5, 0), (5, 2)]), vec![
        Code::Set(hash(at(0, 1), hash(Tm::Reg(0), hash(Tm::Reg(3), n(21))))),
        Code::Set(n(0)),
        Code::Set(hash(Tm::Reg(3), Tm::Reg(4))),
        Code::Set(n(0)),
    ]].concat();
    let seal = Tm::Sig(b(Tm::Reg(1)), b(Tm::Reg(0)), b(Tm::Reg(7)), b(n(0)));
    let sealed = all([is(2, 1), Fm::Eq(below(Tm::Reg(3), Tm::Reg(8)), n(1)), Fm::Eq(hash(Tm::Reg(6), Tm::Reg(3)), Tm::Reg(0)), Fm::Eq(seal, n(1))]);
    let seat = [
        vec![Code::Set(nth(13, 0)), Code::Set(nth(5, 1)), Code::Set(nth(21, 2)), Code::Assert(or(is(2, 0), sealed))],
        vec![Code::Set(Tm::Reg(10)); 5],
        vec![Code::Set(plus(Tm::Reg(10), Tm::Reg(7))), Code::Set(hash(Tm::Reg(10), Tm::Reg(7))), Code::Set(plus(Tm::Reg(10), n(1)))],
    ].concat();
    // From here on: the number of the one-time key, what goes out at the second port and the first, what comes in at them, the leg's digest, the state after and before; then the loop's.
    let statement = read(&[(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0), (3, 1), (5, 4)]);
    let signed = |k| Fm::Eq(Tm::Sig(b(at(0, k)), b(Tm::Reg(5)), b(Tm::Reg(0)), b(n(0))), n(1));
    let none_in = || and(is(4, 0), is(3, 0));
    let fund = all([Fm::Eq(Tm::Reg(7), Tm::Reg(6)), is(2, 0), is(1, 0)]);
    let rest = all([is(7, 2), is(6, 2), none_in(), signed(3)]);
    let quorum = all([
        short(13),
        short(14),
        short(12),
        Fm::Eq(Tm::Reg(9), at(0, 0)),
        Fm::Eq(below(Tm::Reg(13), n(PANEL_SEATS as u64 + 1)), n(1)),
        Fm::Eq(below(Tm::Reg(13), Tm::Reg(14)), n(0)),
        Fm::Eq(below(Tm::Reg(13), plus(Tm::Reg(14), Tm::Reg(14))), n(1)),
        Fm::Eq(below(Tm::Reg(10), Tm::Reg(14)), n(0)),
    ]);
    let commits = all([is(15, 1), Fm::Eq(Tm::Reg(2), at(0, 4)), Fm::Eq(Tm::Reg(1), at(0, 5)), signed(2)]);
    let pays = or(commits, and(is(15, 2), signed(3)));
    let take = all([is(7, 1), is(6, 2), none_in(), quorum, pays]);
    seq(vec![seq(start), Code::Loop(bits(PANEL_SEATS as u64), Box::new(seq(seat))), seq(statement), Code::Assert(or(fund, or(rest, take)))])
}

/// **The programs of the closed step book** (Lean `programs`), in the order of their lanes: the two verifiers of one message of the wallet with two assets and a
/// guard key (Lean `directCode`, `treeCode`), whose states are a chain and a tree of two balances and the key; and [`PANEL`].
pub fn programs() -> &'static [Program] {
    static PROGRAMS: OnceLock<Vec<Program>> = OnceLock::new();
    PROGRAMS.get_or_init(|| {
        let opens = |r: u64| Fm::Eq(closed([0, 1, 2].map(|i| at(5, 3 * r + i))), at(1, r));
        let tree = |r: u64| Fm::Eq(hash(hash(at(5, 3 * r), at(5, 3 * r + 1)), at(5, 3 * r + 2)), at(1, r));
        vec![
            Program { code: Code::Assert(all([opens(0), opens(1), assets(), guard()])), key_words: 0 },
            Program { code: Code::Assert(all([tree(0), tree(1), assets(), guard()])), key_words: 0 },
            Program { code: panel(), key_words: 6 },
        ]
    })
}

/// A key that is a program: which of [`programs`], the asset of its second port, and the words of its tape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramKey {
    pub program: usize,
    pub asset: u64,
    pub tape: Vec<Root>,
}

impl ProgramKey {
    /// The account's verifier key (Lean `programKey`): `None` for a tape that is not the program's. As a key of several does, the digest starts at a block of its
    /// own and ends in as many blocks of another as a tree of one-time keys has levels, so nobody signs for it with a one-time key.
    pub fn vk(&self) -> Option<Root> {
        let p = programs().get(self.program)?;
        (p.key_words == self.tape.len()).then(|| chain_from(chain_from([16, self.asset, self.program as u64, 0], &self.tape), &[[17, 0, 0, 0]; KEY_DEPTH]))
    }
}

/// What a hint cell of a lane has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hint {
    Words(u64, u64),
    /// Where signature `.0` is: its values, and the siblings of its one-time key.
    Signature(usize),
}

/// What a program's lane reads of one leg: the six tapes, and the hints.
#[derive(Clone, Debug)]
pub struct Lane {
    pub tapes: [Vec<Root>; 6],
    pub hints: Vec<Hint>,
    /// The signatures the hints point to.
    pub signatures: Vec<Signature>,
}

fn word(x: u64) -> Root {
    [x, 0, 0, 0]
}

/// The hints a term, a formula and a program take (Lean `tmHints`, `fmHints`, `codeHints`).
fn tm_hints(t: &Tm) -> usize {
    match t {
        Tm::Lit(_) | Tm::Reg(_) | Tm::Ext(_) => 0,
        Tm::Rd(a, b) | Tm::Hash(a, b) | Tm::Add(a, b) | Tm::Mul(a, b) | Tm::Op(_, a, b) => tm_hints(a) + tm_hints(b),
        Tm::Sig(k, m, r, s) => tm_hints(k) + tm_hints(m) + tm_hints(r) + tm_hints(s) + 2,
    }
}

fn fm_hints(f: &Fm) -> usize {
    match f {
        Fm::Tt => 0,
        Fm::Eq(a, b) => tm_hints(a) + tm_hints(b),
        Fm::And(f, g) => fm_hints(f) + fm_hints(g),
        Fm::Or(f, g) => fm_hints(f) + fm_hints(g) + 1,
    }
}

fn code_hints(c: &Code) -> Option<usize> {
    Some(match c {
        Code::Set(t) => tm_hints(t),
        Code::Assert(f) => fm_hints(f),
        Code::Seq(c, d) => code_hints(c)?.checked_add(code_hints(d)?)?,
        Code::Loop(n, c) => turns(n)?.checked_mul(code_hints(c)?)?,
    })
}

/// How many times a loop goes: no more than a lane has room for.
fn turns(n: &Bits) -> Option<usize> {
    let [n, 0, 0, 0] = n.value().ok()?.0 else { return None };
    (n < 1 << 16).then_some(n as usize)
}

/// A run of a program as its lane makes it. `None` is a lane that stops.
struct Run<'a> {
    tapes: &'a [Vec<Root>; 6],
    offered: &'a [Signature],
    hints: Vec<Hint>,
    signatures: Vec<Signature>,
    /// Go on past an assertion that does not hold, as no lane does.
    past: bool,
}

impl Run<'_> {
    fn tm(&mut self, regs: &[Root], t: &Tm, k: usize) -> Option<Root> {
        Some(match t {
            Tm::Lit(b) => b.value().ok()?.0,
            Tm::Reg(r) => usize::try_from(*r).ok().and_then(|r| regs.get(r)).copied().unwrap_or(ZERO),
            Tm::Rd(a, b) => {
                let (t, i) = (self.tm(regs, a, k)?, self.tm(regs, b, k + tm_hints(a))?);
                let ([t, 0, 0, 0], [i, 0, 0, 0]) = (t, i) else { return Some(ZERO) };
                usize::try_from(t).ok().and_then(|t| self.tapes.get(t)).zip(usize::try_from(i).ok()).and_then(|(t, i)| t.get(i)).copied().unwrap_or(ZERO)
            }
            Tm::Hash(a, b) => h(self.tm(regs, a, k)?, self.tm(regs, b, k + tm_hints(a))?),
            Tm::Add(a, b) => {
                let (x, y) = (self.tm(regs, a, k)?, self.tm(regs, b, k + tm_hints(a))?);
                let mut carry = false;
                let sum = std::array::from_fn(|i| {
                    let (s, c) = x[i].overflowing_add(y[i]);
                    let (t, d) = s.overflowing_add(carry as u64);
                    carry = c || d;
                    t
                });
                (!carry).then_some(sum)?
            }
            Tm::Mul(..) => return None,
            Tm::Op(o, a, b) => {
                let (x, y) = (self.tm(regs, a, k)?[0], self.tm(regs, b, k + tm_hints(a))?[0]);
                // An operation that is no word is none of the unit's.
                word(match o.value().map_or([13, 0, 0, 0], |c| c.0) {
                    [0, 0, 0, 0] => x.wrapping_add(y),
                    [1, 0, 0, 0] => x.wrapping_sub(y),
                    [4, 0, 0, 0] => (x < y) as u64,
                    [5, 0, 0, 0] => x ^ y,
                    [6, 0, 0, 0] => x & y,
                    [7, 0, 0, 0] => x | y,
                    [0..=12, 0, 0, 0] => return None,
                    _ => 0,
                })
            }
            Tm::Sig(key, m, r, s) => {
                let at = [tm_hints(key), tm_hints(m), tm_hints(r), tm_hints(s)];
                let (key, m) = (self.tm(regs, key, k)?, self.tm(regs, m, k + at[0])?);
                let number = self.tm(regs, r, k + at[0] + at[1])?[0];
                self.tm(regs, s, k + at[0] + at[1] + at[2])?;
                // A lane that is told of what its program refuses is told a signature that is none.
                let s = self.offered.iter().find(|s| sig_ok(&key, number, &m, s)).or_else(|| self.offered.first().filter(|_| self.past))?;
                let own = k + at.iter().sum::<usize>();
                (self.hints[own], self.hints[own + 1]) = (Hint::Signature(self.signatures.len()), Hint::Words(s.salt, 0));
                self.signatures.push(s.clone());
                word(1)
            }
            Tm::Ext(_) => ZERO,
        })
    }

    /// Whether the lane's mask of the formula is set.
    fn fm(&mut self, regs: &[Root], f: &Fm, k: usize) -> Option<bool> {
        Some(match f {
            Fm::Tt => true,
            Fm::Eq(a, b) => self.tm(regs, a, k)? == self.tm(regs, b, k + tm_hints(a))?,
            Fm::And(f, g) => {
                let (x, y) = (self.fm(regs, f, k)?, self.fm(regs, g, k + fm_hints(f))?);
                x && y
            }
            Fm::Or(f, g) => {
                // The lane runs one side: the first if it holds, and else the second, unless only the first runs at all.
                let own = k + fm_hints(f) + fm_hints(g);
                let first = self.fm(regs, f, k);
                let (side, holds) = match first {
                    Some(true) => (1, true),
                    _ => match (self.fm(regs, g, k + fm_hints(f)), first) {
                        (Some(x), _) => (0, x),
                        (None, Some(x)) => (1, x),
                        (None, None) => return None,
                    },
                };
                self.hints[own] = Hint::Words(side, 0);
                holds
            }
        })
    }

    fn code(&mut self, regs: &mut Vec<Root>, c: &Code, k: usize) -> Option<()> {
        match c {
            Code::Set(t) => {
                let v = self.tm(regs, t, k)?;
                regs.insert(0, v);
            }
            Code::Assert(f) => (self.fm(regs, f, k)? || self.past).then_some(())?,
            Code::Seq(c, d) => {
                self.code(regs, c, k)?;
                self.code(regs, d, k + code_hints(c)?)?;
            }
            Code::Loop(n, c) => {
                let each = code_hints(c)?;
                (0..turns(n)?).try_for_each(|i| self.code(regs, c, k + i * each))?;
            }
        }
        Some(())
    }
}

impl Lane {
    /// What the lane of `key` reads of a leg with the digest `leg`, from the commitment `before` to `after`, that moves `moves`, on the message `message`;
    /// `signatures` has those that the program asks for. `None` when the lane does not take the leg: another asset than the key's, or a run that stops.
    pub fn of(key: &ProgramKey, before: &Root, after: &Root, leg: &Root, moves: &Moves, message: &[Root], signatures: &[Signature]) -> Option<Lane> {
        Self::told(key, before, after, leg, moves, message, signatures, false)
    }

    /// The same; with `past`, of a leg whose program has an assertion that does not hold too: what a lane would be told of it, and does not take.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn told(key: &ProgramKey, before: &Root, after: &Root, leg: &Root, moves: &Moves, message: &[Root], signatures: &[Signature], past: bool) -> Option<Lane> {
        let program = programs().get(key.program)?;
        let [lamports, asset, amount, _] = moves.words();
        if key.tape.len() != program.key_words || (amount != 0 && asset != key.asset) {
            return None;
        }
        let comes = |d: u64| word(if d >> 63 == 1 { 0 } else { d });
        let goes = |d: u64| word(if d >> 63 == 1 { d.wrapping_neg() } else { 0 });
        let tapes = [
            key.tape.clone(),
            vec![*before, *after, *leg],
            vec![comes(lamports), comes(amount)],
            vec![goes(lamports), goes(amount)],
            vec![],
            message.to_vec(),
        ];
        let mut run = Run { tapes: &tapes, offered: signatures, hints: vec![Hint::Words(0, 0); code_hints(&program.code)?], signatures: Vec::new(), past };
        run.code(&mut Vec::new(), &program.code, 0)?;
        let Run { hints, signatures, .. } = run;
        Some(Lane { tapes, hints, signatures })
    }
}

/// The state of the wallet with two assets and a guard key as [`programs`]`[0]` commits to it: a chain of the two balances and the key.
pub fn wallet_chain(balances: [u64; 2], guard: &Root) -> Root {
    h(word(balances[0]), h(word(balances[1]), h(*guard, ZERO)))
}

/// And as [`programs`]`[1]` does: a tree.
pub fn wallet_tree(balances: [u64; 2], guard: &Root) -> Root {
    h(h(word(balances[0]), word(balances[1])), *guard)
}

/// What the holder of the wallet's guard key signs of a leg (Lean `stepDigest`): the leg's digest, the two commitments, and what comes in and goes out at each
/// port.
pub fn wallet_step(before: &Root, after: &Root, leg: &Root, moves: &Moves) -> Root {
    let [lamports, _, amount, _] = moves.words();
    let comes = |d: u64| word(if d >> 63 == 1 { 0 } else { d });
    let goes = |d: u64| word(if d >> 63 == 1 { d.wrapping_neg() } else { 0 });
    [*leg, *before, *after, comes(lamports), goes(lamports), comes(amount), goes(amount), ZERO, ZERO].iter().rev().fold(ZERO, |r, x| h(*x, r))
}

/// The message of a leg of the wallet: the balances and the key before, those after, and the number of the one-time key that signs, if one does.
pub fn wallet_message(old: ([u64; 2], Root), new: ([u64; 2], Root), number: u64) -> Vec<Root> {
    vec![word(old.0[0]), word(old.0[1]), old.1, word(new.0[0]), word(new.0[1]), new.1, word(number), ZERO]
}
