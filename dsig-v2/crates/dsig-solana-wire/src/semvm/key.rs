// SPDX-License-Identifier: AGPL-3.0-or-later
//! The key of a form of proof: the words [`super::machine`] runs by.
//!
//! [`make`] reads the verifier Lean emits for the form (`PanZk.Zkvm.SolanaSquared.L1.emit`: the programs of
//! `TransparentRun.VOp` whose soundness is proved there), adds the arithmetic of the opening, makes the whole smaller
//! ([`super::graph::shrink`]) and writes it down, each check as early as the transcript has the words it reads. It then runs both
//! programs, Lean's and the key's, on random words. Every value the two check is a polynomial in those words of a degree far below
//! `2^40`, so if one differs, the two values are equal at a random point with a probability below `2^-150` in the field of three
//! words and `2^-280` in that of five: a key that passes checks what Lean's program checks.

use alloc::{collections::BTreeMap, format, string::{String, ToString}, vec, vec::Vec};

use super::graph::{E, Graph, Id, Node, ONE, ZERO, add, gf64_inv, gf64_mul, mul, shrink};
use super::machine::{self, CONST, KEY_MAGIC, MAX_STAGES, NONE, STATEMENT_WORDS, STEP_WORDS, c, from_tower, k, op, state_words, to_tower, varies};
use crate::field::{GF2_64, PreMulGf64};
use crate::keccak::{HostKeccak256, Keccak256Oracle};

/// What a verifier does to its transcript, a word at a time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Absorb,
    Draw,
    Align,
}

/// The opening's parameters and the tables of its field.
#[derive(Clone, Debug)]
pub struct Opening {
    pub word_vars: usize,
    pub log_inv_rate: usize,
    pub folds: Vec<usize>,
    pub final_vars: usize,
    pub queries: usize,
    pub grinding: u32,
    /// By step `0..=word_vars`: the coordinate's offset, then its basis (`dsig_binfield::pcs::Subspaces`).
    pub steps: Vec<Vec<u64>>,
}

/// A form of proof.
pub struct Form<'a> {
    /// Words of a value of the challenge field: 3 (`GF(2^192)`) or 5 (`GF(2^320)`).
    pub limbs: usize,
    /// Lean's programs, for that field.
    pub programs: &'a [u8],
    /// The transcript of a proof of the form, and the words of its header.
    pub events: &'a [Event],
    pub header: &'a [u64],
    /// Where the header has the statement and the root.
    pub statement: usize,
    pub root: usize,
    pub opening: Opening,
}

type Made<T> = Result<T, String>;

// --- Lean's programs ---

#[derive(Clone, Debug)]
enum Op {
    Input(u8, u32),
    Const(E),
    Lin(E, Vec<(u32, E)>),
    Mul(u32, u32),
    Zero(u32),
    Word(u32, u64),
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Made<[u8; N]> {
        let (a, b) = self.0.split_first_chunk().ok_or("the programs end early")?;
        self.0 = b;
        Ok(*a)
    }
    fn u8(&mut self) -> Made<u8> {
        Ok(self.take::<1>()?[0])
    }
    fn u32(&mut self) -> Made<u32> {
        Ok(u32::from_le_bytes(self.take()?))
    }
    fn u64(&mut self) -> Made<u64> {
        Ok(u64::from_le_bytes(self.take()?))
    }
    fn ext(&mut self, limbs: usize) -> Made<E> {
        if self.u8()? == 1 {
            return Ok(ONE);
        }
        let mut e = ZERO;
        for w in &mut e[..limbs] {
            *w = self.u64()?;
        }
        Ok(e)
    }
}

/// Lean's programs, and of each word of the statement that varies: its places in the header and in the wiring run, and the exports
/// word its bits start at.
struct Programs {
    /// Each its last absorbed word's successor and its operations.
    steps: Vec<(u32, Vec<Op>)>,
    statement: Vec<[u32; 3]>,
    /// Words of the exports stream a value takes (Lean `exportWords`): its limbs and one more.
    export: u32,
}

/// The programs, for transcripts whose header is of `header` words with the statement at `statement`: Lean wrote them for another
/// opening, whose header is of the words before the first run.
fn read(b: &[u8], limbs: usize, header: usize, statement: usize) -> Made<Programs> {
    let mut r = Reader(b);
    let mut steps = Vec::new();
    let mut start = None;
    for _ in 0..r.u32()? {
        let (first, last, n) = (r.u32()?, r.u32()?, r.u32()?);
        let start = *start.get_or_insert(first);
        let moved = |at: u32| at.checked_sub(start).map(|at| at + header as u32).ok_or("a program reads the header");
        let mut ops = Vec::with_capacity(n as usize);
        for _ in 0..n {
            ops.push(match r.u8()? {
                0 => match (r.u8()?, r.u32()?) {
                    (0, at) => Op::Input(0, moved(at)?),
                    (s, at) => Op::Input(s, at),
                },
                1 => Op::Const(r.ext(limbs)?),
                2 => {
                    let (c, n) = (r.ext(limbs)?, r.u32()?);
                    Op::Lin(c, (0..n).map(|_| Ok((r.u32()?, r.ext(limbs)?))).collect::<Made<_>>()?)
                }
                3 => Op::Mul(r.u32()?, r.u32()?),
                4 => Op::Zero(r.u32()?),
                5 => {
                    if r.u8()? != 0 {
                        return Err("a program pins a word that is not absorbed".into());
                    }
                    Op::Word(moved(r.u32()?)?, r.u64()?)
                }
                t => return Err(format!("operation {t}")),
            });
        }
        steps.push((moved(last)?, ops));
    }
    let start = start.ok_or("no programs")?;
    let mut words: Vec<[u32; 3]> = Vec::new();
    for _ in 0..r.u32()? {
        let (at, wiring, bits) = (r.u32()?, r.u32()?, r.u32()?);
        words.push([at, wiring.checked_sub(start).ok_or("the wiring is in the header")? + header as u32, bits]);
    }
    // The words come in order; the first of the statement that varies is its fourth.
    let first = words.first().ok_or("no statement")?[0];
    // All of a statement vary but five.
    let len = words.len() + 5;
    let which: Vec<usize> = (0..len).filter(|i| varies(*i, len)).collect();
    if words.iter().map(|w| (w[0] - first + 4) as usize).ne(which) {
        return Err("a statement of other words".into());
    }
    if len > STATEMENT_WORDS {
        return Err("a statement longer than a check keeps".into());
    }
    words.iter_mut().for_each(|w| w[0] = w[0] - first + 4 + statement as u32);
    let statement = words;
    if r.0.is_empty() { Ok(Programs { steps, statement, export: limbs as u32 + 1 }) } else { Err("words after the programs".into()) }
}

impl Programs {
    /// The statement's bit at the exports word `at`: its absorbed word and place.
    fn bit(&self, at: u32) -> Option<(u32, u8)> {
        self.statement.iter().find(|s| (s[2]..s[2] + 64 * self.export).contains(&at)).map(|s| (s[1], ((at - s[2]) / self.export) as u8))
    }
}

/// What the key's program checks, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Check {
    /// A value in the tower basis, the words past the field's zero.
    Zero(E),
    Word(usize, u64),
    Same(usize, usize),
    Grind(usize, u32),
    /// Not a check: what an operation of its own left.
    Made(E),
}

/// A program as a graph, and what it checks.
struct Checks {
    g: Graph,
    zero: Vec<Id>,
    words: Vec<(u32, u64)>,
}

/// The programs as one graph. A value a run exports to the claim batch is that value, and a bit of the statement is that bit, so the
/// checks that say so are none.
fn assemble(p: &Programs, limbs: usize, drawn: &BTreeMap<u32, u32>) -> Made<(Checks, BTreeMap<u32, Id>)> {
    let mut out = Checks { g: Graph::new(limbs), zero: Vec::new(), words: Vec::new() };
    let mut exports: BTreeMap<u32, Id> = BTreeMap::new();
    for (_, ops) in &p.steps {
        let mut v: Vec<Id> = Vec::new();
        for o in ops {
            let g = &mut out.g;
            let x = match o {
                Op::Input(0, at) => g.put(Node::Absorbed(*at)),
                Op::Input(1, at) => g.put(Node::Drawn(*drawn.get(at).ok_or("a program reads a word nobody draws")?)),
                Op::Input(2, at) => match p.bit(*at) {
                    Some((w, b)) => g.put(Node::Bit(w, b)),
                    None => match exports.get(at) {
                        Some(x) => *x,
                        None => g.put(Node::Given(*at)),
                    },
                },
                Op::Input(..) => return Err("a program reads a fourth stream".into()),
                Op::Const(c) => g.constant(*c),
                Op::Lin(c, t) => g.sum(*c, t.iter().map(|(i, k)| (v[*i as usize], *k)).collect::<Vec<_>>()),
                Op::Mul(a, b) => g.mul(v[*a as usize], v[*b as usize]),
                Op::Zero(a) => {
                    out.zero(v[*a as usize], &mut exports)?;
                    continue;
                }
                Op::Word(at, w) => {
                    out.words.push((*at, *w));
                    continue;
                }
            };
            v.push(x);
        }
    }
    let used = out.g.order(&out.zero);
    if used.iter().any(|x| matches!(out.g.get(*x), Node::Given(_))) {
        return Err("a program reads a value nothing exports".into());
    }
    Ok((out, exports))
}

impl Checks {
    fn zero(&mut self, x: Id, exports: &mut BTreeMap<u32, Id>) -> Made<()> {
        let (c, t) = match self.g.get(x) {
            Node::Const(ZERO) => return Ok(()),
            Node::Sum(c, t) => (*c, t.clone()),
            Node::Given(_) => (ZERO, vec![(x, ONE)]),
            _ => {
                self.zero.push(x);
                return Ok(());
            }
        };
        // The first check of an exported value says what it is.
        let given = t.iter().find_map(|(y, k)| match self.g.get(*y) {
            Node::Given(at) if *k == ONE && !exports.contains_key(at) => Some((*y, *at)),
            _ => None,
        });
        if let Some((y, at)) = given {
            let v = self.g.sum(c, t.into_iter().filter(|t| t.0 != y).collect::<Vec<_>>());
            exports.insert(at, v);
            return Ok(());
        }
        // The absorbed words of a value are what bits and constants say (`TransparentWiring.freeBits`): each word either has all its
        // own bits there, or none, and then it is a constant.
        if t.iter().any(|(y, _)| matches!(self.g.get(*y), Node::Bit(..))) || matches!(t[..], [(y, ONE)] if matches!(self.g.get(y), Node::Absorbed(_))) {
            let words = t.iter().filter_map(|(y, k)| if let (Node::Absorbed(at), ONE) = (self.g.get(*y), *k) { Some(*at) } else { None }).collect::<Vec<_>>();
            let [at] = words[..] else { return Err("a check of bits against no words".into()) };
            let mut seen = [0u64; 5];
            for (y, k) in &t {
                let Node::Bit(w, b) = self.g.get(*y) else { continue };
                let l = w.checked_sub(at).filter(|l| (*l as usize) < self.g.limbs).ok_or("a bit of another word")? as usize;
                let mut unit = ZERO;
                unit[l] = 1 << b;
                if *k != unit {
                    return Err("a bit in another place".into());
                }
                seen[l] |= 1 << b;
            }
            if t.len() != 1 + seen.iter().map(|s| s.count_ones() as usize).sum::<usize>() {
                return Err("a check of bits with something else in it".into());
            }
            for l in 0..self.g.limbs {
                match seen[l] {
                    u64::MAX if c[l] == 0 => {}
                    0 if self.words.contains(&(at + l as u32, c[l])) => {}
                    0 => self.words.push((at + l as u32, c[l])),
                    _ => return Err("a word with some of its bits".into()),
                }
            }
            return Ok(());
        }
        self.zero.push(x);
        Ok(())
    }
}

// --- The opening ---

const RING: u32 = 0;
const FROB: u32 = 1;

/// Where the opening has what the machine looks for.
struct Places {
    folds: Vec<u64>,
    roots: Vec<u64>,
    final_at: usize,
    query_draws: usize,
    grind: usize,
    lanes: u32,
    alpha: Id,
    z: Vec<Id>,
    r: Vec<Id>,
}

/// `dsig_binfield::pcs::verify_inner` up to the queries, of one claim `(point, value)`, absorbing from word `at` and drawing from
/// word `draw`.
fn opening(o: &Opening, ch: &mut Checks, point: &[Id], value: Id, root: usize, mut at: u32, mut draw: u32) -> Made<(Places, u32, u32)> {
    let mut checks = Vec::new();
    let g = &mut ch.g;
    let d = g.limbs as u32;
    let take = |g: &mut Graph, at: &mut u32| {
        *at += d;
        g.put(Node::Absorbed(*at - d))
    };
    let draws = |g: &mut Graph, draw: &mut u32| {
        *draw += d;
        g.put(Node::Drawn(*draw - d))
    };
    // The lanes: their value at the point's first six coordinates is the claim's.
    let lanes = at;
    let mut s: Vec<Id> = (0..64).map(|_| take(g, &mut at)).collect();
    for z in &point[..6] {
        s = s.chunks_exact(2).map(|p| line(g, p[0], p[1], *z)).collect();
    }
    checks.push(g.add(s[0], value));
    draw += d; // eta, for more claims than one
    let alpha = draws(g, &mut draw);
    let mut claim = g.put(Node::Given(u32::MAX - RING));
    let (mut r, mut folds, mut roots) = (Vec::new(), Vec::new(), vec![root as u64]);
    let quad = |g: &mut Graph, claim: Id, c0: Id, c2: Id, r: Id, more: Option<Id>| {
        // c0 + r (claim + c2 + r c2 + more)
        let a = g.mul(r, c2);
        let inner = g.sum(ZERO, [(claim, ONE), (c2, ONE), (a, ONE)].into_iter().chain(more.map(|m| (m, ONE))));
        let b = g.mul(r, inner);
        g.add(c0, b)
    };
    for (i, folds_here) in o.folds.iter().enumerate() {
        for _ in 0..*folds_here {
            let m: Vec<Id> = (0..4).map(|_| take(g, &mut at)).collect();
            folds.push(draw as u64);
            let (a, b) = (draws(g, &mut draw), draws(g, &mut draw));
            let ab = g.mul(b, m[3]);
            let q = quad(g, claim, m[0], m[1], a, Some(ab));
            let be = g.mul(b, m[2]);
            claim = g.add(q, be);
            r.push(a);
        }
        if i + 1 < o.folds.len() {
            roots.push(at as u64);
            at += 4;
        }
    }
    let final_at = at as usize;
    let mut low: Vec<Id> = (0..1 << o.final_vars).map(|_| take(g, &mut at)).collect();
    at += d; // the high coefficient, which the queries check
    for _ in 0..o.final_vars {
        let (c0, c2) = (take(g, &mut at), take(g, &mut at));
        let a = draws(g, &mut draw);
        claim = quad(g, claim, c0, c2, a, None);
        r.push(a);
        // Monomial coefficients: the variable multiplies the odd ones.
        low = low
            .chunks_exact(2)
            .map(|p| {
                let h = g.mul(a, p[1]);
                g.add(p[0], h)
            })
            .collect();
    }
    let w = g.put(Node::Given(u32::MAX - FROB));
    let end = g.mul(low[0], w);
    checks.push(g.add(claim, end));
    at += 1; // the nonce
    let grind = draw as usize;
    let query_draws = grind + 1;
    ch.zero.extend(checks);
    Ok((Places { folds, roots, final_at, query_draws, grind, lanes, alpha, z: point[6..].to_vec(), r }, at, draw + 1 + o.queries as u32))
}

fn line(g: &mut Graph, lo: Id, hi: Id, r: Id) -> Id {
    let d = g.add(lo, hi);
    let p = g.mul(r, d);
    g.add(lo, p)
}

// --- Writing it down ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operand {
    Reg(u32),
    Const(u16),
}

#[derive(Clone, Debug)]
enum Ins {
    Absorbed(u32, u32),
    Drawn(u32, u32),
    Sum { dst: Option<u32>, terms: Vec<Operand>, products: Vec<(Vec<Operand>, Vec<Operand>)>, scaled: Vec<(u16, Operand)> },
    Select(u32, u32, Vec<(u8, Operand)>),
    Word(u32, u64),
    Same(u32, u32),
    Ring(u32, Operand, u32),
    Frob(u32, Operand, Vec<Operand>, Vec<Operand>),
    Grind(u32, u32),
}

struct Writer<'a> {
    g: &'a Graph,
    uses: Vec<u32>,
    at: BTreeMap<Id, u32>,
    regs: u32,
    code: Vec<Ins>,
    consts: BTreeMap<E, u16>,
    scalars: BTreeMap<u64, u16>,
    alpha: Id,
    lanes: u32,
    z: Vec<Id>,
    r: Vec<Id>,
}

/// Terms and products an operation has at most, so that it fits a transaction many times over.
const TERMS: usize = 200;
const PRODUCTS: usize = 60;

impl Writer<'_> {
    fn reg(&mut self) -> u32 {
        self.regs += 1;
        self.regs - 1
    }

    fn constant(&mut self, c: E) -> Operand {
        let n = self.consts.len() as u16;
        Operand::Const(*self.consts.entry(c).or_insert(n))
    }

    /// A sum short enough to add up where it is needed.
    fn short(&self, x: Id) -> Option<(E, Vec<Id>)> {
        match self.g.get(x) {
            Node::Sum(c, t) if t.iter().all(|(y, k)| *k == ONE && !matches!(self.g.get(*y), Node::Prod(_) | Node::Bit(..)) && !self.within(*y)) && t.len() <= 3 => Some((*c, t.iter().map(|t| t.0).collect())),
            _ => None,
        }
    }

    /// Whether a value is only ever added up in place; a sum of such sums is not.
    fn within(&self, x: Id) -> bool {
        matches!(self.g.get(x), Node::Sum(_, t) if t.len() <= 3)
    }

    fn operands(&mut self, x: Id) -> Made<Vec<Operand>> {
        match self.short(x) {
            Some((c, t)) => {
                let mut out = t.into_iter().map(|y| self.value(y)).collect::<Made<Vec<_>>>()?;
                if c != ZERO {
                    out.push(self.constant(c));
                }
                Ok(out)
            }
            None => Ok(vec![self.value(x)?]),
        }
    }

    /// The value in a register or among the constants.
    fn value(&mut self, x: Id) -> Made<Operand> {
        if let Node::Const(c) = self.g.get(x) {
            return Ok(self.constant(*c));
        }
        if let Some(r) = self.at.get(&x) {
            return Ok(Operand::Reg(*r));
        }
        let dst = match self.g.get(x).clone() {
            Node::Const(_) => unreachable!("above"),
            Node::Absorbed(at) => {
                let r = self.reg();
                self.code.push(Ins::Absorbed(r, at));
                r
            }
            Node::Drawn(at) => {
                let r = self.reg();
                self.code.push(Ins::Drawn(r, at));
                r
            }
            Node::Given(i) if i == u32::MAX - RING => {
                let a = self.value(self.alpha)?;
                let r = self.reg();
                self.code.push(Ins::Ring(r, a, self.lanes));
                r
            }
            Node::Given(i) if i == u32::MAX - FROB => {
                let a = self.value(self.alpha)?;
                let (z, r) = (self.z.clone(), self.r.clone());
                let z = z.into_iter().map(|x| self.value(x)).collect::<Made<Vec<_>>>()?;
                let r = r.into_iter().map(|x| self.value(x)).collect::<Made<Vec<_>>>()?;
                let dst = self.reg();
                self.code.push(Ins::Frob(dst, a, z, r));
                dst
            }
            Node::Given(_) => return Err("a value nothing makes".into()),
            Node::Bit(..) => return Err("a bit as a value".into()),
            Node::Sum(..) | Node::Prod(_) => {
                let r = self.reg();
                self.sum(x, Some(r))?;
                r
            }
        };
        self.at.insert(x, dst);
        Ok(Operand::Reg(dst))
    }

    /// Leave `x`, a sum or a product, in `dst`, or check that it is zero.
    fn sum(&mut self, x: Id, dst: Option<u32>) -> Made<()> {
        let (c, t) = match self.g.get(x).clone() {
            Node::Sum(c, t) => (c, t),
            _ => (ZERO, vec![(x, ONE)]),
        };
        let (mut terms, mut products, mut scaled) = (Vec::new(), Vec::new(), Vec::new());
        let mut bits: BTreeMap<u32, Vec<(u8, Operand)>> = BTreeMap::new();
        if c != ZERO {
            terms.push(self.constant(c));
        }
        for (y, k) in t {
            let node = self.g.get(y).clone();
            if let Node::Bit(w, b) = node {
                let v = self.constant(k);
                bits.entry(w).or_default().push((b, v));
                continue;
            }
            if let Node::Prod(f) = &node {
                let (b, f): (Vec<Id>, Vec<Id>) = f.iter().partition(|x| matches!(self.g.get(**x), Node::Bit(..)));
                match (&b[..], &f[..]) {
                    ([], &[p, q]) if k == ONE && (y == x || self.uses[y as usize] == 1 && !self.at.contains_key(&y)) => {
                        let left = self.operands(p)?;
                        let right = if p == q { Vec::new() } else { self.operands(q)? };
                        products.push((left, right));
                        continue;
                    }
                    ([], _) => {}
                    ([b], &[f]) if k == ONE => {
                        let Node::Bit(w, b) = *self.g.get(*b) else { unreachable!("a bit") };
                        let v = self.value(f)?;
                        bits.entry(w).or_default().push((b, v));
                        continue;
                    }
                    _ => return Err("a product of bits".into()),
                }
            }
            if k == ONE {
                match self.short(y) {
                    Some(_) => terms.extend(self.operands(y)?),
                    None => terms.push(self.value(y)?),
                }
            } else if k[1..] == [0; 4] {
                let v = self.value(y)?;
                let n = self.scalars.len() as u16;
                scaled.push((*self.scalars.entry(k[0]).or_insert(n), v));
            } else {
                let (l, r) = (self.operands(y)?, self.constant(k));
                products.push((l, vec![r]));
            }
        }
        for (w, list) in bits {
            for list in list.chunks(TERMS) {
                let r = self.reg();
                self.code.push(Ins::Select(r, w, list.to_vec()));
                terms.push(Operand::Reg(r));
            }
        }
        while terms.len() > TERMS || products.len() + scaled.len() > PRODUCTS {
            let r = self.reg();
            let n = terms.len().min(TERMS);
            let some: Vec<_> = terms.drain(..n).collect();
            let n = products.len().min(PRODUCTS);
            let p: Vec<_> = products.drain(..n).collect();
            let n = scaled.len().min(PRODUCTS - p.len());
            let s: Vec<_> = scaled.drain(..n).collect();
            self.code.push(Ins::Sum { dst: Some(r), terms: some, products: p, scaled: s });
            terms.push(Operand::Reg(r));
        }
        self.code.push(Ins::Sum { dst, terms, products, scaled });
        Ok(())
    }
}

impl Ins {
    fn reads(&self) -> Vec<Operand> {
        match self {
            Ins::Sum { terms, products, scaled, .. } => {
                terms.iter().chain(products.iter().flat_map(|(a, b)| a.iter().chain(b))).chain(scaled.iter().map(|s| &s.1)).copied().collect()
            }
            Ins::Select(_, _, l) => l.iter().map(|x| x.1).collect(),
            Ins::Ring(_, a, _) => vec![*a],
            Ins::Frob(_, a, z, r) => [&[*a][..], z, r].concat(),
            _ => Vec::new(),
        }
    }

    fn dst(&self) -> Option<u32> {
        match self {
            Ins::Absorbed(d, _) | Ins::Drawn(d, _) | Ins::Select(d, ..) | Ins::Ring(d, ..) | Ins::Frob(d, ..) => Some(*d),
            Ins::Sum { dst, .. } => *dst,
            _ => None,
        }
    }
}

/// The units of the program, and how many registers it takes: each is free again once nothing reads it.
fn encode(code: &[Ins]) -> Made<(Vec<u16>, usize)> {
    let mut last: BTreeMap<u32, usize> = BTreeMap::new();
    for (i, x) in code.iter().enumerate() {
        x.reads().into_iter().for_each(|r| {
            if let Operand::Reg(r) = r {
                last.insert(r, i);
            }
        });
    }
    let mut free: Vec<u16> = Vec::new();
    let (mut names, mut n): (BTreeMap<u32, u16>, u16) = (BTreeMap::new(), 0);
    let mut out = Vec::new();
    let short = |x: u32| u16::try_from(x).map_err(|_| "a place past 65535".to_string());
    for (i, x) in code.iter().enumerate() {
        let read = |names: &BTreeMap<u32, u16>, r: &Operand| match r {
            Operand::Reg(r) => names[r],
            Operand::Const(c) => CONST + c,
        };
        let reads: Vec<u16> = x.reads().iter().map(|r| read(&names, r)).collect();
        // An operation reads everything before it writes, but for the one that takes many calls.
        let ends: Vec<u32> = x.reads().into_iter().filter_map(|r| if let Operand::Reg(r) = r { (last[&r] == i).then_some(r) } else { None }).collect();
        let give = |names: &mut BTreeMap<u32, u16>, free: &mut Vec<u16>| ends.iter().for_each(|r| free.extend(names.remove(r)));
        if !matches!(x, Ins::Frob(..)) {
            give(&mut names, &mut free);
        }
        let dst = match x.dst() {
            None => NONE,
            Some(d) => {
                let r = free.pop().unwrap_or_else(|| {
                    n += 1;
                    n - 1
                });
                if last.contains_key(&d) {
                    names.insert(d, r);
                } else {
                    free.push(r);
                }
                r
            }
        };
        give(&mut names, &mut free);
        if n >= NONE {
            return Err("too many registers".into());
        }
        let mut reads = reads.into_iter();
        let mut next = |out: &mut Vec<u16>, n: usize| out.extend(reads.by_ref().take(n));
        match x {
            Ins::Absorbed(_, at) => out.extend([op::ABSORBED as u16, dst, short(*at)?]),
            Ins::Drawn(_, at) => out.extend([op::DRAWN as u16, dst, short(*at)?]),
            Ins::Sum { terms, products, scaled, .. } if scaled.is_empty() && matches!((&terms[..], &products[..]), ([_, _], []) | ([] | [_], [_])) && products.iter().all(|(a, b)| (a.len(), b.len()) == (1, 1)) => {
                let o = [op::MUL, op::MUL_ADD, op::ADD][terms.len()];
                out.extend([o as u16, dst]);
                next(&mut out, terms.len() + 2 * products.len());
            }
            Ins::Sum { terms, products, scaled, .. } => {
                out.extend([op::SUM as u16 | (terms.len() as u16) << 8, products.len() as u16 | (scaled.len() as u16) << 8, dst]);
                next(&mut out, terms.len());
                for (a, b) in products {
                    out.push(a.len() as u16 | (b.len() as u16) << 8);
                    next(&mut out, a.len() + b.len());
                }
                for (k, _) in scaled {
                    out.push(*k);
                    next(&mut out, 1);
                }
            }
            Ins::Select(_, at, l) => {
                out.extend([op::SELECT as u16 | (l.len() as u16) << 8, dst, short(*at)?]);
                for (b, _) in l {
                    out.push(*b as u16);
                    next(&mut out, 1);
                }
            }
            Ins::Word(at, w) => out.extend([op::WORD as u16, short(*at)?].into_iter().chain((0..4).map(|i| (w >> (16 * i)) as u16))),
            Ins::Same(a, b) => out.extend([op::SAME as u16, short(*a)?, short(*b)?]),
            Ins::Ring(_, _, at) => {
                out.extend([op::RING as u16, dst]);
                next(&mut out, 1);
                out.push(short(*at)?);
            }
            Ins::Frob(_, _, z, r) => {
                out.extend([op::FROB as u16 | (z.len() as u16) << 8, dst]);
                next(&mut out, 1 + z.len() + r.len());
            }
            Ins::Grind(at, bits) => out.extend([op::GRIND as u16, short(*at)?, *bits as u16]),
        }
    }
    out.push(op::END as u16);
    Ok((out, n as usize))
}

/// The transcript as turns of words absorbed and then drawn, and which drawn word each of the duplex's drawn-stream offsets is
/// (`TransparentVm.Cursor`), for Lean's programs.
fn turns(events: &[Event]) -> (Vec<u64>, BTreeMap<u32, u32>) {
    let (mut turns, mut map): (Vec<[u64; 2]>, _) = (Vec::new(), BTreeMap::new());
    let (mut blocks, mut place, mut drawn) = (0, None, 0);
    let (mut pending, mut open) = (0, false);
    for e in events {
        match e {
            Event::Absorb => {
                pending += 1;
                (place, open) = (None, false);
            }
            Event::Draw => {
                if !open {
                    turns.push([core::mem::take(&mut pending), 0]);
                    open = true;
                }
                turns.last_mut().expect("a turn")[1] += 1;
                let p = match place {
                    None | Some(17) => {
                        blocks += 1;
                        0
                    }
                    Some(p) => p,
                };
                map.insert(17 * (blocks - 1) + p, drawn);
                place = Some(p + 1);
                drawn += 1;
            }
            Event::Align => {
                if open || pending != 0 {
                    turns.push([core::mem::take(&mut pending), 0]);
                }
                (place, open) = (None, false);
            }
        }
    }
    (turns.concat(), map)
}

fn tower(x: &E) -> E {
    x.map(to_tower)
}

/// `dual_Y(v)^(2^b)` by `b` then `v`, as masks over `1, Y, ..`: `dual_Y` the trace-dual of that basis of `F_2[Y]/(f)`, the subfield of
/// the field of `d` words that its constants over `F_2` make (`dsig_binfield::pcs::RingFrobCoeffs`).
pub(super) fn dual_y(d: usize) -> Vec<u64> {
    let of = |m: u32| -> E { core::array::from_fn(|i| (m >> i & 1) as u64) };
    let mask = |x: &E| (0..d).fold(0u64, |m, i| m | x[i] << i);
    let trace = |x: E| {
        let (mut acc, mut cur) = (ZERO, x);
        for _ in 0..d {
            acc = add(&acc, &cur);
            cur = mul(d, &cur, &cur);
        }
        acc == ONE
    };
    let dual = (0..d).map(|v| (0..1u32 << d).find(|m| (0..d).all(|u| trace(mul(d, &of(1 << u), &of(*m))) == (u == v))).expect("a dual basis"));
    let mut row: Vec<E> = dual.map(of).collect();
    let mut out = Vec::new();
    for _ in 0..d {
        out.extend(row.iter().map(mask));
        row = row.iter().map(|x| mul(d, x, x)).collect();
    }
    out
}

/// The conjugates `X^(2^a)` of the base field's generator, then `1 / m'(X^(2^a))`: `m = X^64 + X^4 + X^3 + X + 1`, so
/// `m' = X^2 + 1`. In the tower basis.
pub(super) fn conjugates() -> Vec<u64> {
    let (mut x, mut conj, mut inv) = (2u64, Vec::new(), Vec::new());
    for _ in 0..64 {
        conj.push(to_tower(x));
        inv.push(to_tower(gf64_inv(gf64_mul(x, x) ^ 1)));
        x = gf64_mul(x, x);
    }
    assert_eq!(x, 2, "the generator's 64th conjugate is itself");
    [conj, inv].concat()
}

/// The five words of a key's constant of the base field: `x`, in the proof's basis, as the machine multiplies by it.
pub fn scalar(x: u64) -> [u64; 5] {
    let l = PreMulGf64::new(GF2_64(to_tower(x))).logs;
    core::array::from_fn(|j| l[2 * j] as u64 | l.get(2 * j + 1).map_or(0, |h| (*h as u64) << 32))
}

/// The tables of the ring switch, which are the same in every key of a field: `(FROB_X, FROB_Y)`.
pub fn ring_tables(limbs: usize) -> (Vec<u64>, Vec<u64>) {
    (conjugates(), dual_y(limbs))
}

/// What the program does at its top, in the order it is written.
#[derive(Clone, Copy)]
enum Item {
    Word(u32, u64),
    Same(u32, u32),
    Grind(u32, u32),
    /// The check that the `i`-th of the values checked is zero.
    Zero(usize),
}

/// The key of a form.
pub fn make(form: &Form<'_>) -> Made<Vec<u64>> {
    let (o, d) = (&form.opening, form.limbs);
    if !matches!(d, 3 | 5) {
        return Err("a field of neither three words nor five".into());
    }
    let programs = read(form.programs, d, form.header.len(), form.statement)?;
    let (turns, drawn) = turns(form.events);
    let absorbed = form.events.iter().filter(|e| **e == Event::Absorb).count();
    let draws = form.events.iter().filter(|e| **e == Event::Draw).count();
    // The drawn words the opening starts at: past the align before it.
    let start = form.events.iter().position(|e| *e == Event::Align).ok_or("the opening does not start aligned")?;
    let before = |k: Event| form.events[..start].iter().filter(|e| **e == k).count() as u32;
    let (mut checks, exports) = assemble(&programs, d, &drawn)?;
    if programs.steps.iter().map(|s| s.0).max() != Some(before(Event::Absorb)) {
        return Err("the programs end before the opening".into());
    }
    // The claim batch exports its claim last: the point, then the value.
    let vars = o.word_vars + 6;
    let end = programs.statement.iter().map(|s| s[2]).min().ok_or("no statement")?;
    let claim = (0..=vars as u32).map(|i| exports.get(&(end - programs.export * (vars as u32 + 1 - i))).copied().ok_or("no claim".to_string())).collect::<Made<Vec<_>>>()?;
    let lean = checks.zero.len();
    let (places, at, draw) = opening(o, &mut checks, &claim[..vars], claim[vars], form.root, before(Event::Absorb), before(Event::Draw))?;
    if (at as usize, draw as usize) != (absorbed, draws) {
        return Err(format!("the opening absorbs up to {at} of {absorbed} and draws up to {draw} of {draws}"));
    }
    let (raw, zeros) = (Graph { nodes: checks.g.nodes.clone(), ..Graph::new(d) }, checks.zero.clone());
    // Smaller, the values the two operations of their own read among the roots.
    let roots: Vec<Id> = checks.zero.iter().copied().chain([places.alpha]).chain(places.z.iter().copied()).chain(places.r.iter().copied()).collect();
    let (g, roots) = shrink(core::mem::replace(&mut checks.g, Graph::new(d)), roots);
    let (zero, rest) = roots.split_at(checks.zero.len());
    let n = places.z.len();
    let mut w = Writer {
        uses: g.uses(&roots),
        g: &g,
        at: BTreeMap::new(),
        regs: 0,
        code: Vec::new(),
        consts: BTreeMap::new(),
        scalars: BTreeMap::new(),
        alpha: rest[0],
        lanes: places.lanes,
        z: rest[1..1 + n].to_vec(),
        r: rest[1 + n..].to_vec(),
    };

    // Each check where the transcript first has every word it reads: after the turn that takes or draws the last of them. A check
    // is written in that order, so the program runs beside the transcript, and the transcript beside the words as they are written.
    let ends: Vec<(u32, u32)> = turns
        .chunks_exact(2)
        .scan((0, 0), |s, t| {
            *s = (s.0 + t[0] as u32, s.1 + t[1] as u32);
            Some(*s)
        })
        .collect();
    let turn = |(taken, drawn): (u32, u32)| ends.iter().position(|e| e.0 >= taken && e.1 >= drawn).unwrap_or(ends.len());
    let later = |a: (u32, u32), b: (u32, u32)| (a.0.max(b.0), a.1.max(b.1));
    let mut reads = vec![(0u32, 0u32); g.nodes.len()];
    let d32 = d as u32;
    // The values the opening's own operations read come first; then theirs are known.
    for pass in [rest, zero] {
        for x in g.order(pass) {
            let of = |ids: &[Id]| ids.iter().fold((0, 0), |m, y| later(m, reads[*y as usize]));
            let last = match g.get(x) {
                Node::Const(_) => (0, 0),
                Node::Absorbed(at) => (at + d32, 0),
                Node::Drawn(at) => (0, at + d32),
                Node::Bit(at, _) => (at + 1, 0),
                Node::Given(i) if *i == u32::MAX - RING => later((places.lanes + 64 * d32, 0), reads[w.alpha as usize]),
                Node::Given(i) if *i == u32::MAX - FROB => later(reads[w.alpha as usize], later(of(&w.z), of(&w.r))),
                Node::Given(_) => (0, 0),
                Node::Sum(_, t) => t.iter().fold((0, 0), |m, y| later(m, reads[y.0 as usize])),
                Node::Prod(f) => of(f),
            };
            reads[x as usize] = last;
        }
    }
    let same: Vec<_> = programs.statement.iter().map(|s| (s[0], s[1])).collect();
    let mut items: Vec<(usize, Item)> = Vec::new();
    items.extend(checks.words.iter().map(|(at, x)| (turn((at + 1, 0)), Item::Word(*at, *x))));
    items.extend(same.iter().map(|(a, b)| (turn(((*a).max(*b) + 1, 0)), Item::Same(*a, *b))));
    items.push((turn((0, places.grind as u32 + 1)), Item::Grind(places.grind as u32, o.grinding)));
    items.extend(zero.iter().enumerate().map(|(i, z)| (turn(reads[*z as usize]), Item::Zero(i))));
    items.sort_by_key(|i| i.0);
    for (_, item) in &items {
        match *item {
            Item::Word(at, x) => w.code.push(Ins::Word(at, x)),
            Item::Same(a, b) => w.code.push(Ins::Same(a, b)),
            Item::Grind(at, bits) => w.code.push(Ins::Grind(at, bits)),
            Item::Zero(i) => {
                let z = zero[i];
                match g.get(z) {
                    Node::Const(ZERO) => return Err("a check that is none".into()),
                    Node::Sum(..) | Node::Prod(_) if !w.at.contains_key(&z) => w.sum(z, None)?,
                    _ => {
                        let v = w.value(z)?;
                        w.code.push(Ins::Sum { dst: None, terms: vec![v], products: Vec::new(), scaled: Vec::new() });
                    }
                }
            }
        }
    }
    let (code, regs) = encode(&w.code)?;
    if w.consts.len() >= (u16::MAX - CONST) as usize {
        return Err("too many constants".into());
    }

    // The words.
    let mut key = vec![0u64; k::LEN];
    key[k::MAGIC] = KEY_MAGIC;
    key[k::LIMBS] = d as u64;
    key[k::ABSORBED] = absorbed as u64;
    key[k::HEADER] = form.header.len() as u64;
    key[k::STATEMENT] = form.statement as u64;
    let len = programs.statement.len() + 5;
    key[k::STATEMENT_LEN] = len as u64;
    key[k::ROOT] = form.root as u64;
    key[k::REGS] = regs as u64;
    key[k::DRAWS] = draws as u64;
    key[k::DOMAIN] = (o.word_vars + o.log_inv_rate) as u64;
    key[k::STAGES] = o.folds.len() as u64;
    key[k::QUERIES] = o.queries as u64;
    key[k::FINAL_VARS] = o.final_vars as u64;
    key[k::QUERY_DRAWS] = places.query_draws as u64;
    key[k::FINAL_AT] = places.final_at as u64;
    if o.folds.len() > MAX_STAGES || o.folds[0] > 5 || o.folds[1..].iter().any(|f| *f > 4) || o.final_vars > 6 || o.steps.len() != o.word_vars + 1 || o.queries > machine::MAX_QUERIES {
        return Err("an opening the machine does not check".into());
    }
    o.folds.iter().enumerate().for_each(|(i, f)| key[k::STAGE_VARS + i] = *f as u64);
    places.roots.iter().enumerate().for_each(|(i, r)| key[k::STAGE_ROOTS + i] = *r);
    let table = |key: &mut Vec<u64>, at: usize, words: Vec<u64>| {
        key[at] = key.len() as u64;
        key.extend(words);
    };
    // The statement's words that vary, and the root, are the proof's.
    let header = form.header.iter().enumerate().map(|(i, x)| {
        let free = i.checked_sub(form.statement).is_some_and(|i| varies(i, len)) || (form.root..form.root + 4).contains(&i);
        if free { 0 } else { *x }
    });
    table(&mut key, k::HEADER_AT, header.collect());
    key[k::TURNS + 1] = turns.len() as u64 / 2;
    table(&mut key, k::TURNS, turns);
    let mut consts = vec![ZERO; w.consts.len()];
    w.consts.iter().for_each(|(e, i)| consts[*i as usize] = tower(e));
    key[k::CONSTS + 1] = consts.len() as u64;
    table(&mut key, k::CONSTS, consts.iter().flat_map(|c| c[..d].to_vec()).collect());
    let mut scalars = vec![[0; 5]; w.scalars.len()];
    w.scalars.iter().for_each(|(x, i)| scalars[*i as usize] = scalar(*x));
    key[k::SCALARS + 1] = scalars.len() as u64;
    table(&mut key, k::SCALARS, scalars.concat());
    key[k::OPS + 1] = code.len() as u64;
    table(&mut key, k::OPS, code.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect());
    table(&mut key, k::FROB_X, conjugates());
    table(&mut key, k::FROB_Y, dual_y(d));
    let steps = o.steps.iter().flat_map(|s| (0..STEP_WORDS).map(|i| s.get(i).map_or(0, |x| to_tower(*x))));
    table(&mut key, k::STEPS, steps.collect());
    table(&mut key, k::FOLDS, places.folds.clone());

    let words: Vec<Check> = items
        .iter()
        .filter_map(|(_, i)| match *i {
            Item::Word(at, x) => Some(Check::Word(at as usize, x)),
            Item::Same(a, b) => Some(Check::Same(a as usize, b as usize)),
            Item::Grind(at, bits) => Some(Check::Grind(at as usize, bits)),
            Item::Zero(_) => None,
        })
        .collect();
    let order: Vec<usize> = items.iter().filter_map(|(_, i)| if let Item::Zero(i) = i { Some(*i) } else { None }).collect();
    compare(&key, &programs, &drawn, (&raw, &zeros), lean, &words, &order)?;
    Ok(key)
}

/// Whether each word of `x` that is not zero is what a check of a whole word finds.
fn whole(x: &E, words: &[Check], absorbed: &[u64]) -> bool {
    x.iter().all(|l| *l == 0 || words.iter().any(|c| matches!(c, Check::Word(at, w) if absorbed[*at] ^ w == *l)))
}

/// Run the key's program and Lean's on random words, and the graph `raw` of both Lean's and the opening's checks, and compare what
/// they check. The key's program checks the words `words` in that order, and its `i`-th value is the `order[i]`-th of the graph's.
fn compare(key: &[u64], p: &Programs, drawn: &BTreeMap<u32, u32>, raw: (&Graph, &[Id]), lean: usize, words: &[Check], order: &[usize]) -> Made<()> {
    let d = raw.0.limbs;
    let mut rng = dsig_field::rng::XofRng::from_seed(HostKeccak256.keccak256(machine::bytes(key)));
    for _ in 0..2 {
        let n = state_words(key).ok_or("no key")?;
        let (absorbed, draws) = (key[k::ABSORBED] as usize, key[k::DRAWS] as usize);
        let mut check = vec![0u64; n + absorbed];
        check[c::MAGIC] = machine::CHECK_MAGIC;
        check[c::PHASE] = machine::PROGRAM;
        check[c::PROOF] = absorbed as u64;
        let (state, proof) = check.split_at_mut(n);
        state[c::LEN..c::LEN + draws].iter_mut().chain(proof).for_each(|w| *w = rng.next_u64());
        let given = |w: &[u64], at: usize| -> E { core::array::from_fn(|i| if i < d { w[at + i] } else { 0 }) };
        let absorb = |at: u32| given(&check, n + at as usize);
        let draw = |at: u32| given(&check, c::LEN + at as usize);
        // Lean's program. An exported value is what the run that exports it says; a bit is the word's.
        let mut want = Vec::new();
        let mut exports: BTreeMap<u32, E> = BTreeMap::new();
        for (_, ops) in &p.steps {
            let mut v: Vec<E> = Vec::new();
            // Which value of a sum is an exported one not said yet.
            let mut open: BTreeMap<u32, u32> = BTreeMap::new();
            let mut left: BTreeMap<u32, (E, u32)> = BTreeMap::new();
            for op in ops {
                let i = v.len() as u32;
                match op {
                    Op::Input(0, at) => v.push(absorb(*at)),
                    Op::Input(1, at) => v.push(draw(drawn[at])),
                    Op::Input(_, at) => v.push(match (p.bit(*at), exports.get(at)) {
                        (Some((w, b)), _) => [absorb(w)[0] >> b & 1, 0, 0, 0, 0],
                        (None, Some(x)) => *x,
                        (None, None) => {
                            open.insert(i, *at);
                            ZERO
                        }
                    }),
                    Op::Const(c) => v.push(*c),
                    Op::Lin(c, t) => {
                        let x = t.iter().fold(*c, |s, (j, k)| add(&s, &if *k == ONE { v[*j as usize] } else { mul(d, &v[*j as usize], k) }));
                        if let Some(at) = t.iter().find_map(|(j, k)| open.get(j).filter(|_| *k == ONE)) {
                            left.insert(i, (x, *at));
                        }
                        v.push(x);
                    }
                    Op::Mul(a, b) => v.push(mul(d, &v[*a as usize], &v[*b as usize])),
                    Op::Zero(a) => {
                        if let Some((x, at)) = left.get(a).filter(|l| !exports.contains_key(&l.1)) {
                            exports.insert(*at, *x);
                        } else {
                            want.push(v[*a as usize]);
                        }
                    }
                    Op::Word(..) => {}
                }
            }
        }
        let absorbed: Vec<u64> = check[n..].to_vec();
        let drawn_words: Vec<u64> = check[c::LEN..c::LEN + draws].to_vec();
        let got = machine::checks(&HostKeccak256, key, &mut check).map_err(|e| format!("the key's program: {e:?}"))?;
        let of = |f: fn(&Check) -> Option<E>| got.iter().filter_map(f).collect::<Vec<_>>();
        let made = of(|c| if let Check::Made(x) = c { Some(*x) } else { None });
        let said = of(|c| if let Check::Zero(x) = c { Some(*x) } else { None });
        let read: Vec<&Check> = got.iter().filter(|c| !matches!(c, Check::Zero(_) | Check::Made(_))).collect();
        if read.len() != words.len() || read.iter().zip(words).any(|(a, b)| *a != b) || said.len() != raw.1.len() || said.len() != order.len() || made.len() != 2 {
            return Err("the key checks other words, or more or fewer values".into());
        }
        // The values in the graph's order.
        let mut zeros = vec![ZERO; said.len()];
        order.iter().zip(&said).for_each(|(i, x)| zeros[*i] = *x);
        // Checks that hold whatever the words are say nothing, on either side; the key makes those of whole words as such.
        let kept: Vec<E> = want.iter().filter(|x| **x != ZERO && !whole(x, words, &absorbed)).map(tower).collect();
        if kept.iter().ne(zeros[..lean].iter().filter(|x| **x != ZERO)) {
            return Err("the key's checks are not Lean's".into());
        }
        // The two the opening's operations leave are what they are; the rest is the graph's.
        let mut v = vec![ZERO; raw.0.nodes.len()];
        for (i, x) in raw.0.nodes.iter().enumerate() {
            v[i] = match x {
                Node::Const(c) => *c,
                Node::Absorbed(at) => given(&absorbed, *at as usize),
                Node::Drawn(at) => given(&drawn_words, *at as usize),
                Node::Bit(w, b) => [absorbed[*w as usize] >> b & 1, 0, 0, 0, 0],
                Node::Given(g) if *g == u32::MAX - RING => made[0].map(from_tower),
                Node::Given(g) if *g == u32::MAX - FROB => made[1].map(from_tower),
                Node::Given(_) => ZERO,
                Node::Sum(c, t) => t.iter().fold(*c, |s, (y, k)| add(&s, &if *k == ONE { v[*y as usize] } else { mul(d, &v[*y as usize], k) })),
                Node::Prod(f) => f.iter().fold(ONE, |p, y| mul(d, &p, &v[*y as usize])),
            };
        }
        if raw.1.iter().zip(&zeros).any(|(x, z)| tower(&v[*x as usize]) != *z) {
            return Err("the opening's checks are not the key's".into());
        }
    }
    Ok(())
}

/// What a key's program is made of: operations, the values it reads, products of two values, squares, products by a value of the
/// base field, and the two operations of the ring switch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Profile {
    pub operations: usize,
    pub read: usize,
    pub products: usize,
    pub squares: usize,
    pub scaled: usize,
    pub sums: usize,
    pub selected: usize,
    pub registers: usize,
    pub constants: usize,
}

/// The profile of the key `key`.
pub fn profile(key: &[u64]) -> Made<Profile> {
    let n = key[k::OPS + 1] as usize;
    let unit = |i: usize| (key[key[k::OPS] as usize + i / 4] >> (16 * (i % 4))) as u16;
    let mut p = Profile { registers: key[k::REGS] as usize, constants: key[k::CONSTS + 1] as usize, ..Profile::default() };
    let mut pc = 0;
    while pc < n {
        let (o, m) = (unit(pc) as u8, (unit(pc) >> 8) as usize);
        p.operations += 1;
        pc += match o {
            op::END => break,
            op::ABSORBED | op::DRAWN => {
                p.read += 1;
                3
            }
            op::MUL | op::MUL_ADD => {
                p.products += 1;
                if o == op::MUL { 4 } else { 5 }
            }
            op::ADD => {
                p.sums += 1;
                4
            }
            op::SUM => {
                let (products, scaled) = ((unit(pc + 1) & 0xff) as usize, (unit(pc + 1) >> 8) as usize);
                let mut at = pc + 3 + m;
                for _ in 0..products {
                    let (l, r) = ((unit(at) & 0xff) as usize, (unit(at) >> 8) as usize);
                    if r == 0 { p.squares += 1 } else { p.products += 1 }
                    at += 1 + l + r;
                }
                p.scaled += scaled;
                p.sums += 1;
                at + 2 * scaled - pc
            }
            op::SELECT => {
                p.selected += m;
                3 + 2 * m
            }
            op::WORD => 6,
            op::SAME | op::GRIND => 3,
            op::RING => 4,
            op::FROB => 3 + 2 * m,
            o => return Err(format!("operation {o}")),
        };
    }
    Ok(p)
}
