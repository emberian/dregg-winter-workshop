// SPDX-License-Identifier: AGPL-3.0-or-later
//! The key of a form of proof: the words [`super::machine`] runs by.
//!
//! [`make`] reads the verifier Lean emits for the form (`PanZk.Zkvm.SolanaSquared.L1.emit`: the programs of
//! `TransparentRun.VOp` whose soundness is proved there), adds the arithmetic of the opening, makes the whole smaller
//! ([`super::graph::shrink`]) and writes it down, each check as early as the transcript has the words it reads. It then runs both
//! programs, Lean's and the key's, on random words. Every value the two check is a polynomial in those words of a degree far below
//! `2^40`, so if one differs, the two values are equal at a random point with a probability below `2^-150` in the field of three
//! words and `2^-280` in that of five: a key that passes checks what Lean's program checks.
//!
//! Some steps of Lean's program are together one structured operation (`TransparentVm.Mark`): the key has it as one instruction,
//! which the machine runs as a loop. The rows of the circuits such a loop runs over are in a [`book`] of their own, which the keys of
//! all rooms of one program name by its digest. The comparison is with the steps, so a mark is a hint and nothing is trusted to it.

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec, vec::Vec};

use super::graph::{E, Graph, Id, Kind, Loop, Node, ONE, ZERO, add, gf64_inv, gf64_mul, mul, shrink};
use super::machine::{self, BOOK_MAGIC, CONST, KEY_MAGIC, MAX_STAGES, NONE, STATEMENT_WORDS, c, from_tower, k, op, state_words, to_tower, varies};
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
    /// The circuits' rows ([`book`]).
    pub book: &'a [u64],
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

/// A structured operation of a run: its steps `first..last`, its parameters, and the values it reads and leaves.
#[derive(Clone, Debug)]
struct Span {
    kind: u8,
    first: usize,
    last: usize,
    params: Vec<u64>,
    args: Vec<u32>,
    outs: Vec<u32>,
}

/// The kinds, as Lean numbers them (`TransparentVm.Kind`).
mod kind {
    pub const TABLE: u8 = 0;
    pub const ROUNDS: u8 = 1;
    pub const QUADS: u8 = 2;
    pub const PLACES: u8 = 3;
    pub const CONSTANTS: u8 = 4;
    pub const ROWS: u8 = 5;
}

/// A run: its first absorbed word, one past its last, its operations, and those that are structured, none inside another, in order.
struct Step {
    first: u32,
    last: u32,
    ops: Vec<Op>,
    spans: Vec<Span>,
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
    steps: Vec<Step>,
    statement: Vec<[u32; 3]>,
    /// Words of the exports stream a value takes (Lean `exportWords`): its limbs and one more.
    export: u32,
}

/// The runs of `r`, their words counted from the transcript's first.
fn steps(r: &mut Reader<'_>, limbs: usize) -> Made<Vec<Step>> {
    let mut steps = Vec::new();
    for _ in 0..r.u32()? {
        let (first, last, n) = (r.u32()?, r.u32()?, r.u32()?);
        let mut ops = Vec::with_capacity(n as usize);
        for _ in 0..n {
            ops.push(match r.u8()? {
                0 => Op::Input(r.u8()?, r.u32()?),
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
                    Op::Word(r.u32()?, r.u64()?)
                }
                t => return Err(format!("operation {t}")),
            });
        }
        let mut spans = Vec::new();
        for _ in 0..r.u32()? {
            let (kind, first, last) = (r.u8()?, r.u32()? as usize, r.u32()? as usize);
            let params = (0..r.u32()?).map(|_| r.u64()).collect::<Made<_>>()?;
            let mut list = || (0..r.u32()?).map(|_| r.u32()).collect::<Made<Vec<_>>>();
            let (args, outs) = (list()?, list()?);
            if first < last && last <= ops.len() {
                spans.push(Span { kind, first, last, params, args, outs });
            }
        }
        steps.push(Step { first, last, ops, spans });
    }
    Ok(steps)
}

/// The programs, for transcripts whose header is of `header` words with the statement at `statement`: Lean wrote them for another
/// opening, whose header is of the words before the first run.
fn read(b: &[u8], limbs: usize, header: usize, statement: usize) -> Made<Programs> {
    let mut r = Reader(b);
    let mut steps = steps(&mut r, limbs)?;
    let start = steps.first().map(|s| s.first);
    if let Some(start) = start {
        let moved = |at: &mut u32| {
            *at = at.checked_sub(start).ok_or("a program reads the header")? + header as u32;
            Ok::<(), String>(())
        };
        for s in &mut steps {
            moved(&mut s.last)?;
            for o in &mut s.ops {
                if let Op::Input(0, at) | Op::Word(at, _) = o {
                    moved(at)?;
                }
            }
        }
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
///
/// With the entries of a book, the structured operations are [`Loop`]s; without, everything is the steps it is made of.
fn assemble(p: &Programs, limbs: usize, drawn: &BTreeMap<u32, u32>, book: Option<&[&[u16]]>) -> Made<(Checks, BTreeMap<u32, Id>)> {
    let mut out = Checks { g: Graph::new(limbs), zero: Vec::new(), words: Vec::new() };
    let mut exports: BTreeMap<u32, Id> = BTreeMap::new();
    for Step { ops, spans, .. } in &p.steps {
        let mut v: Vec<Id> = Vec::new();
        let mut spans = spans.iter().filter(|_| book.is_some()).peekable();
        let mut past = 0;
        for (i, o) in ops.iter().enumerate() {
            if i < past {
                continue;
            }
            let g = &mut out.g;
            if let (Some(span), Some(book)) = (spans.next_if(|s| s.first == i), book) {
                if let Some(l) = structured(g, span, ops, &v, drawn, book)? {
                    let made = ops[span.first..span.last].iter().filter(|o| !matches!(o, Op::Zero(_) | Op::Word(..))).count();
                    let before = v.len();
                    // A value inside that nothing outside is told of is none.
                    v.resize(before + made, Id::MAX);
                    for (j, x) in span.outs.iter().enumerate().filter(|x| *x.1 as usize >= before) {
                        v[*x as usize] = g.put(Node::Out(l, j as u32));
                    }
                    past = span.last;
                    continue;
                }
            }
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

/// The entries of a region's rows in a book: its constants, each with its places; and its terms, by word and then by shift.
fn entry(span: &Span) -> Made<Option<Vec<u16>>> {
    let unit = |x: u64| u16::try_from(x).map_err(|_| "rows past what a book holds".to_string());
    let mut at = span.params.iter().copied();
    let mut next = || at.next().ok_or("rows that end early".to_string());
    let mut out = Vec::new();
    match span.kind {
        kind::CONSTANTS => {
            next()?;
            for _ in 0..next()? {
                let c = next()?;
                out.extend((0..4).map(|i| (c >> (16 * i)) as u16));
                let n = next()?;
                out.push(unit(n)?);
                for _ in 0..n {
                    out.push(unit(next()?)?);
                }
            }
        }
        kind::ROWS => {
            (next()?, next()?);
            for _ in 0..next()? {
                let word = unit(next()?)?;
                let (mut n, mut total, mut shifts) = (0u16, 0u16, Vec::new());
                for _ in 0..next()? {
                    let shift = u8::try_from(next()?).map_err(|_| "more shifts than a book numbers")? as u16;
                    let places = (0..next()?).map(|_| unit(next()?)).collect::<Made<Vec<_>>>()?;
                    for places in places.chunks(255) {
                        shifts.push(shift | (places.len() as u16) << 8);
                        shifts.extend(places);
                        (n, total) = (n + 1, total + places.len() as u16);
                    }
                }
                out.extend([word, n, total]);
                out.extend(shifts);
            }
        }
        _ => return Ok(None),
    }
    Ok((!out.is_empty()).then_some(out))
}

/// The rows of the circuits that `programs`, Lean's for proofs over fields of `limbs` words, run over: a word of kind, how many
/// entries, where each starts and the last ends, in units, and their units, four a word. A room's circuits are among those of the
/// room that has every kind of item, so one book serves the rooms of a program.
pub fn book(limbs: usize, programs: &[u8]) -> Made<Vec<u64>> {
    let mut entries: Vec<Vec<u16>> = Vec::new();
    for span in steps(&mut Reader(programs), limbs)?.iter().flat_map(|s| &s.spans) {
        if let Some(e) = entry(span)?.filter(|e| !entries.contains(e)) {
            entries.push(e);
        }
    }
    let mut out = vec![BOOK_MAGIC, entries.len() as u64, 0];
    entries.iter().for_each(|e| out.push(out[out.len() - 1] + e.len() as u64));
    out.extend(entries.concat().chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)));
    Ok(out)
}

/// The entries of a book.
fn entries(book: &[u64]) -> Made<Vec<&[u16]>> {
    let n = *book.get(1).filter(|_| book[0] == BOOK_MAGIC).ok_or("no book")? as usize;
    let at = book.get(2..3 + n).ok_or("a book that ends early")?;
    let units = machine::units(&book[3 + n..], at[n] as usize);
    Ok(at.windows(2).map(|w| &units[w[0] as usize..w[1] as usize]).collect())
}

/// The structured operation of `span`, a value of the graph, if the machine runs its kind.
fn structured(g: &mut Graph, span: &Span, ops: &[Op], v: &[Id], drawn: &BTreeMap<u32, u32>, book: &[&[u16]]) -> Made<Option<Id>> {
    let mut args: Vec<Id> = span.args.iter().map(|x| v[*x as usize]).collect();
    let first = |s: u8| ops[span.first..span.last].iter().find_map(|o| if let Op::Input(t, at) = o { (*t == s).then_some(*at) } else { None });
    let mut at = (0, 0);
    let param = |i: usize| span.params.get(i).map(|x| *x as u32).ok_or("a structured operation without its parameters".to_string());
    let kind = match span.kind {
        kind::TABLE if (2..=12).contains(&args.len()) => Kind::Table,
        kind::ROUNDS | kind::QUADS => {
            at = (first(0).ok_or("rounds without messages")?, *first(1).and_then(|d| drawn.get(&d)).ok_or("rounds without challenges")?);
            if span.kind == kind::QUADS { Kind::Quads { vars: param(0)? } } else { Kind::Rounds { degree: param(0)?, vars: param(1)? } }
        }
        kind::PLACES => Kind::Places,
        kind::CONSTANTS | kind::ROWS => {
            let Some(e) = entry(span)? else { return Ok(None) };
            let entry = book.iter().position(|b| *b == e).ok_or("rows that are not in the book")? as u16;
            // The places are the values of one operation, the first side's among them.
            let places = param(0)?;
            let Some(Node::Out(l, _)) = args.get(places as usize / 3).map(|x| g.get(*x).clone()) else { return Err("places nothing made".into()) };
            for (i, x) in args[..places as usize].iter_mut().enumerate() {
                *x = g.put(Node::Out(l, i as u32));
            }
            if span.kind == kind::ROWS {
                // No value for a word past the last that a row reads.
                let (all, mut words, mut i) = (param(1)?, 0, 0);
                while i < e.len() {
                    words = words.max(e[i] as u32 + 1);
                    i += 3 + e[i + 1] as usize + e[i + 2] as usize;
                }
                args.drain((places + words) as usize..(places + all) as usize);
                Kind::Rows { entry, places, words }
            } else {
                Kind::Constants { entry, places }
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(g.put(Node::Loop(Box::new(Loop { kind, args, at })))))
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
    /// So many values from a word on, into as many registers.
    Absorbed(u32, u32, u32),
    Drawn(u32, u32, u32),
    Sum { dst: Option<u32>, terms: Vec<Operand>, products: Vec<(Vec<Operand>, Vec<Operand>)>, scaled: Vec<(u16, Operand)> },
    Select(u32, u32, Vec<(u8, Operand)>),
    Word(u32, u64),
    Same(u32, u32),
    Ring(u32, Operand, u32),
    Frob(u32, Operand, Vec<Operand>, Vec<Operand>),
    Grind(u32, u32),
    /// Operation, its small number, the first of the registers it leaves and how many, and its other units.
    Loop(u8, u32, u32, u32, Vec<Unit>),
}

#[derive(Clone, Copy, Debug)]
enum Unit {
    Is(u32),
    At(Operand),
    /// The first of so many registers in a row.
    Block(u32, u32),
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
    /// The registers of each structured operation, and how many of its values are used.
    loops: BTreeMap<Id, u32>,
    used: BTreeMap<Id, u32>,
    /// The first register of the block each is in.
    blocks: Vec<u32>,
    /// The values of the transcript the program reads by themselves, absorbed and drawn, each with the turn it is there after.
    words: [BTreeMap<u32, usize>; 2],
    /// Where the constants of each degree's rounds are among those of the base field.
    newton: BTreeMap<u32, u32>,
    /// How many those are.
    tables: u16,
}

/// Terms and products an operation has at most, so that it fits a transaction many times over.
const TERMS: usize = 200;
const PRODUCTS: usize = 60;

impl Writer<'_> {
    fn reg(&mut self) -> u32 {
        self.block(1)
    }

    /// Registers in a row.
    fn block(&mut self, n: u32) -> u32 {
        let first = self.regs;
        self.regs += n;
        self.blocks.extend((0..n).map(|_| first));
        first
    }

    /// The values `list` in registers in a row.
    fn row(&mut self, list: &[Id]) -> Made<Unit> {
        let at = list.iter().map(|x| self.value(*x)).collect::<Made<Vec<_>>>()?;
        let n = at.len() as u32;
        if let Some(Operand::Reg(first)) = at.first() {
            if at.iter().enumerate().all(|(i, x)| matches!(x, Operand::Reg(r) if *r == first + i as u32 && self.blocks[*r as usize] == self.blocks[*first as usize])) {
                return Ok(Unit::Block(*first, n));
            }
        }
        let dst = self.block(n);
        self.code.push(Ins::Loop(op::COPY, 0, dst, n, [Unit::Is(n)].into_iter().chain(at.into_iter().map(Unit::At)).collect()));
        Ok(Unit::Block(dst, n))
    }

    /// The registers of the structured operation `x`.
    fn run(&mut self, x: Id) -> Made<u32> {
        if let Some(r) = self.loops.get(&x) {
            return Ok(*r);
        }
        let Node::Loop(l) = self.g.get(x).clone() else { return Err("a value of nothing".into()) };
        let (at, used) = ([Unit::Is(l.at.0), Unit::Is(l.at.1)], self.used[&x]);
        let n = l.args.len() as u32;
        let (o, small, len, units) = match l.kind {
            Kind::Table => (op::TABLE, n, used, vec![Unit::Is(used), self.row(&l.args)?]),
            Kind::Rounds { degree, vars } => (op::ROUNDS, degree, vars + 1, [&[Unit::Is(vars), Unit::At(self.value(l.args[0])?)][..], &at, &[Unit::Is(self.newton[&degree])]].concat()),
            Kind::Quads { vars } => (op::QUADS, 0, vars + 1, [&[Unit::Is(vars), Unit::At(self.value(l.args[0])?)][..], &at].concat()),
            Kind::Places => {
                let sides = [Unit::At(self.value(l.args[0])?), Unit::At(self.value(l.args[1])?)];
                (op::PLACES, 0, 3 * (n - 2), [&[Unit::Is(n - 2), self.row(&l.args[2..])?][..], &sides].concat())
            }
            Kind::Constants { entry, places } => {
                let (p, b) = l.args.split_at(places as usize);
                (op::CONSTANTS, 0, 1, vec![Unit::Is(entry as u32), self.row(p)?, self.row(b)?])
            }
            Kind::Rows { entry, places, words } => {
                let (p, w) = l.args.split_at(places as usize);
                let (w, f) = w.split_at(words as usize);
                (op::ROWS, 0, 1, vec![Unit::Is(entry as u32), self.row(p)?, self.row(w)?, self.row(f)?])
            }
        };
        let dst = self.block(len);
        self.code.push(Ins::Loop(o, small, dst, len, units));
        self.loops.insert(x, dst);
        Ok(dst)
    }

    /// Read the value at word `at` of a stream, and those after it that the program reads too and the same turn brings.
    fn read(&mut self, stream: usize, at: u32) -> u32 {
        let d = self.g.limbs as u32;
        let turn = self.words[stream][&at];
        let there = |i: &u32| self.words[stream].get(&(at + d * i)) == Some(&turn);
        let node = |i: u32| if stream == 0 { Node::Absorbed(at + d * i) } else { Node::Drawn(at + d * i) };
        let ids: Vec<Id> = (0..200).take_while(there).map(|i| self.g.ids[&node(i)]).take_while(|x| !self.at.contains_key(x)).collect();
        let n = ids.len() as u32;
        let dst = self.block(n);
        self.code.push(if stream == 0 { Ins::Absorbed(dst, at, n) } else { Ins::Drawn(dst, at, n) });
        ids.into_iter().enumerate().for_each(|(i, x)| {
            self.at.insert(x, dst + i as u32);
        });
        dst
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
            Node::Absorbed(at) => self.read(0, at),
            Node::Drawn(at) => self.read(1, at),
            Node::Out(l, i) => self.run(l)? + i,
            Node::Loop(_) => return Err("an operation as a value".into()),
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
                scaled.push((self.tables + *self.scalars.entry(k[0]).or_insert(n), v));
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
            Ins::Loop(.., u) => u
                .iter()
                .flat_map(|u| match *u {
                    Unit::Is(_) => Vec::new(),
                    Unit::At(x) => vec![x],
                    Unit::Block(r, n) => (r..r + n).map(Operand::Reg).collect(),
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    /// The registers it writes: the first, and how many.
    fn dst(&self) -> Option<(u32, u32)> {
        match self {
            Ins::Absorbed(d, _, n) | Ins::Drawn(d, _, n) | Ins::Loop(_, _, d, n, _) => Some((*d, *n)),
            Ins::Select(d, ..) | Ins::Ring(d, ..) | Ins::Frob(d, ..) => Some((*d, 1)),
            Ins::Sum { dst, .. } => dst.map(|d| (d, 1)),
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
    let mut free: BTreeSet<u16> = BTreeSet::new();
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
        let give = |names: &mut BTreeMap<u32, u16>, free: &mut BTreeSet<u16>| ends.iter().for_each(|r| free.extend(names.remove(r)));
        // The units of a structured operation, by the names before it.
        let units: Vec<u16> = match x {
            Ins::Loop(.., u) => u
                .iter()
                .map(|u| match u {
                    Unit::Is(x) => short(*x),
                    Unit::At(x) => Ok(read(&names, x)),
                    Unit::Block(r, _) => Ok(names[r]),
                })
                .collect::<Made<_>>()?,
            _ => Vec::new(),
        };
        if !matches!(x, Ins::Frob(..) | Ins::Loop(..)) {
            give(&mut names, &mut free);
        }
        let mut unread = Vec::new();
        let dst = match x.dst() {
            None => NONE,
            Some((d, len)) => {
                // The first registers in a row that are free, or new ones.
                let mut run: Option<(u16, u32)> = None;
                for r in &free {
                    run = Some(match run {
                        Some((f, k)) if f as u32 + k == *r as u32 => (f, k + 1),
                        _ => (*r, 1),
                    });
                    if run.is_some_and(|r| r.1 == len) {
                        break;
                    }
                }
                let at = match run {
                    Some((f, k)) if k == len || f as u32 + k == n as u32 => f,
                    _ => n,
                };
                if at as u32 + len >= NONE as u32 {
                    return Err("too many registers".into());
                }
                n = n.max(at + len as u16);
                for i in 0..len {
                    let r = at + i as u16;
                    free.remove(&r);
                    if last.contains_key(&(d + i)) {
                        names.insert(d + i, r);
                    } else {
                        unread.push(r);
                    }
                }
                at
            }
        };
        give(&mut names, &mut free);
        free.extend(unread);
        let mut reads = reads.into_iter();
        let mut next = |out: &mut Vec<u16>, n: usize| out.extend(reads.by_ref().take(n));
        match x {
            Ins::Absorbed(_, at, n) => out.extend([op::ABSORBED as u16 | (*n as u16) << 8, dst, short(*at)?]),
            Ins::Drawn(_, at, n) => out.extend([op::DRAWN as u16 | (*n as u16) << 8, dst, short(*at)?]),
            Ins::Loop(o, small, ..) => {
                out.extend([*o as u16 | (*small as u16) << 8, dst]);
                out.extend(units);
            }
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
fn turns(events: &[Event]) -> (Vec<[u64; 2]>, BTreeMap<u32, u32>) {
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
    (turns, map)
}

/// The turns as the key has them: the words absorbed, the words drawn, and how many turns in a row are so.
pub fn packed(turns: &[[u64; 2]]) -> Vec<u64> {
    turns.chunk_by(|a, b| a == b).map(|t| t[0][0] | t[0][1] << 16 | (t.len() as u64) << 32).collect()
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

/// A key's constant of the base field: `x`, in the proof's basis, as the machine multiplies by it.
pub fn scalar(x: u64) -> u64 {
    to_tower(x)
}

/// The tables of the ring switch, which are the same in every key of a field: `(FROB_X, FROB_Y)`.
pub fn ring_tables(limbs: usize) -> (Vec<u64>, Vec<u64>) {
    (conjugates(), dual_y(limbs))
}

/// The digest a sealed account of the words `w` has: of the four bytes that say what it is, then the words.
pub fn digest(w: &[u64]) -> [u64; 4] {
    let d = HostKeccak256.keccak256_slices(&[&[0xFF; 4], machine::bytes(w)]);
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// Newton's divided differences at the nodes `0, 1, .., d` of the base field, for a round of degree `d` whose messages are the values at
/// `0, 2, .., d`: by `j` from 2 on, then by `i` from 1 to `j`, what the value at `i` less that at 0 counts in the `j`-th.
fn differences(d: u32) -> Vec<u64> {
    (2..=d as u64).flat_map(|j| (1..=j).map(move |i| gf64_inv((0..=j).filter(|k| *k != i).fold(1, |p, k| gf64_mul(p, i ^ k))))).collect()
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
    let entries = entries(form.book)?;
    let (mut checks, exports) = assemble(&programs, d, &drawn, Some(&entries))?;
    if programs.steps.iter().map(|s| s.last).max() != Some(before(Event::Absorb)) {
        return Err("the programs end before the opening".into());
    }
    // The claim batch exports its claim last: the point, then the value.
    let vars = o.word_vars + 6;
    let end = programs.statement.iter().map(|s| s[2]).min().ok_or("no statement")?;
    let claim = |exports: &BTreeMap<u32, Id>| (0..=vars as u32).map(|i| exports.get(&(end - programs.export * (vars as u32 + 1 - i))).copied().ok_or("no claim".to_string())).collect::<Made<Vec<_>>>();
    let opened = |checks: &mut Checks, claim: Vec<Id>| opening(o, checks, &claim[..vars], claim[vars], form.root, before(Event::Absorb), before(Event::Draw));
    // The same of the steps alone, to compare with.
    let (mut raw, plain) = assemble(&programs, d, &drawn, None)?;
    let lean = raw.zero.len();
    opened(&mut raw, claim(&plain)?)?;
    let (places, at, draw) = opened(&mut checks, claim(&exports)?)?;
    if (at as usize, draw as usize) != (absorbed, draws) {
        return Err(format!("the opening absorbs up to {at} of {absorbed} and draws up to {draw} of {draws}"));
    }
    // Smaller, the values the two operations of their own read among the roots.
    let roots: Vec<Id> = checks.zero.iter().copied().chain([places.alpha]).chain(places.z.iter().copied()).chain(places.r.iter().copied()).collect();
    let (g, roots) = shrink(core::mem::replace(&mut checks.g, Graph::new(d)), roots);
    let (zero, rest) = roots.split_at(checks.zero.len());
    let n = places.z.len();
    let order = g.order(&roots);
    let (mut used, mut newton, mut tables) = (BTreeMap::new(), BTreeMap::new(), Vec::new());
    for x in &order {
        match g.get(*x) {
            Node::Loop(_) => {
                used.entry(*x).or_insert(1);
            }
            Node::Out(l, i) => {
                let n = used.entry(*l).or_insert(1);
                *n = (i + 1).max(*n);
            }
            _ => {}
        }
        if let Node::Loop(l) = g.get(*x) {
            if let Kind::Rounds { degree, .. } = l.kind {
                newton.entry(degree).or_insert_with(|| {
                    tables.extend(differences(degree));
                    (tables.len() - differences(degree).len()) as u32
                });
            }
        }
    }
    // Each check where the transcript first has every word it reads: after the turn that takes or draws the last of them. A check
    // is written in that order, so the program runs beside the transcript, and the transcript beside the words as they are written.
    let ends: Vec<(u32, u32)> = turns
        .iter()
        .scan((0, 0), |s, t| {
            *s = (s.0 + t[0] as u32, s.1 + t[1] as u32);
            Some(*s)
        })
        .collect();
    let turn = |(taken, drawn): (u32, u32)| ends.iter().position(|e| e.0 >= taken && e.1 >= drawn).unwrap_or(ends.len());
    let d32 = d as u32;
    let mut words = [BTreeMap::new(), BTreeMap::new()];
    for x in &order {
        match g.get(*x) {
            Node::Absorbed(at) => words[0].insert(*at, turn((at + d32, 0))),
            Node::Drawn(at) => words[1].insert(*at, turn((0, at + d32))),
            _ => None,
        };
    }
    let mut w = Writer {
        loops: BTreeMap::new(),
        used,
        blocks: Vec::new(),
        words,
        newton,
        tables: tables.len() as u16,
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

    let later = |a: (u32, u32), b: (u32, u32)| (a.0.max(b.0), a.1.max(b.1));
    let mut reads = vec![(0u32, 0u32); g.nodes.len()];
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
                Node::Out(l, _) => reads[*l as usize],
                Node::Loop(l) => {
                    let (messages, vars) = match l.kind {
                        Kind::Rounds { degree, vars } => (degree, vars),
                        Kind::Quads { vars } => (2, vars),
                        _ => (0, 0),
                    };
                    later(of(&l.args), (l.at.0 + d32 * messages * vars, l.at.1 + d32 * vars))
                }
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
    key[k::BOOK..k::BOOK + 4].copy_from_slice(&digest(form.book));
    if o.steps.iter().enumerate().any(|(t, s)| s.len() != machine::step_len(key[k::DOMAIN] as usize, t)) {
        return Err("steps of other lengths".into());
    }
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
    let turns = packed(&turns);
    key[k::TURNS + 1] = turns.len() as u64;
    table(&mut key, k::TURNS, turns);
    let mut consts = vec![ZERO; w.consts.len()];
    w.consts.iter().for_each(|(e, i)| consts[*i as usize] = tower(e));
    key[k::CONSTS + 1] = consts.len() as u64;
    table(&mut key, k::CONSTS, consts.iter().flat_map(|c| c[..d].to_vec()).collect());
    let mut scalars = vec![0; w.scalars.len()];
    w.scalars.iter().for_each(|(x, i)| scalars[*i as usize] = scalar(*x));
    let scalars: Vec<u64> = tables.iter().map(|x| scalar(*x)).chain(scalars).collect();
    key[k::SCALARS + 1] = scalars.len() as u64;
    table(&mut key, k::SCALARS, scalars);
    key[k::OPS + 1] = code.len() as u64;
    table(&mut key, k::OPS, code.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect());
    table(&mut key, k::FROB_X, conjugates());
    table(&mut key, k::FROB_Y, dual_y(d));
    table(&mut key, k::STEPS, o.steps.concat().into_iter().map(to_tower).collect());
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
    compare(&key, form.book, &programs, &drawn, (&raw.g, &raw.zero), lean, &words, &order)?;
    Ok(key)
}

/// Whether each word of `x` that is not zero is what a check of a whole word finds.
fn whole(x: &E, words: &[Check], absorbed: &[u64]) -> bool {
    x.iter().all(|l| *l == 0 || words.iter().any(|c| matches!(c, Check::Word(at, w) if absorbed[*at] ^ w == *l)))
}

/// Run the key's program and Lean's on random words, and the graph `raw` of both Lean's and the opening's checks, and compare what
/// they check. The key's program checks the words `words` in that order, and its `i`-th value is the `order[i]`-th of the graph's.
#[allow(clippy::too_many_arguments)]
fn compare(key: &[u64], book: &[u64], p: &Programs, drawn: &BTreeMap<u32, u32>, raw: (&Graph, &[Id]), lean: usize, words: &[Check], order: &[usize]) -> Made<()> {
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
        for Step { ops, .. } in &p.steps {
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
        let got = machine::checks(&HostKeccak256, key, book, &mut check).map_err(|e| format!("the key's program: {e:?}"))?;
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
                Node::Given(_) | Node::Loop(_) | Node::Out(..) => ZERO,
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
    /// Structured operations, whose own work is not in the counts above.
    pub loops: usize,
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
                p.read += m;
                3
            }
            op::TABLE | op::PLACES | op::ROUNDS | op::QUADS | op::CONSTANTS | op::ROWS | op::COPY => {
                p.loops += 1;
                match o {
                    op::TABLE => 4,
                    op::CONSTANTS => 5,
                    op::PLACES | op::ROWS | op::QUADS => 6,
                    op::ROUNDS => 7,
                    _ => 3 + unit(pc + 2) as usize,
                }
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
