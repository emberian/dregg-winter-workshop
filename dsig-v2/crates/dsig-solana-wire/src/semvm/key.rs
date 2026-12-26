// SPDX-License-Identifier: AGPL-3.0-or-later
//! The key of a form of proof: the words [`super::machine`] runs by.
//!
//! [`make`] reads the verifier Lean emits for the form (`PanZk.Zkvm.SolanaSquared.L1.emit`: the programs of
//! `TransparentRun.VOp` whose soundness is proved there), adds the arithmetic of the opening, makes the whole smaller
//! ([`super::graph::shrink`]) and writes it down, each check as early as the transcript has the words it reads. It then runs both
//! programs, Lean's and the key's, on random words. Every value the two check is a polynomial in those words of a degree far below
//! `2^40`, so if one differs, the two values are equal at a random point with a probability below `2^-150`: a key that passes checks
//! what Lean's program checks.
//!
//! Some steps of Lean's program are together one structured operation (`TransparentVm.Mark`): the key has it as one instruction,
//! which the machine runs as a loop. The rows of the circuits such a loop runs over are in a [`book`] of their own, which the keys of
//! all rooms of one program name by its digest. The comparison is with the steps, so a mark is a hint and nothing is trusted to it.
//!
//! Lean names the absorbed words that a check lays instead of reading them from a proof: the claim batch's count and the values of its
//! claims, each of which a run before it exported (`PanZk.Zkvm.TransparentClosingLaid`: on what the programs accept, to lay them
//! changes no word). A proof has none of those words. [`read`] gives the programs as they read a proof without them: a read of a laid
//! value is a read of the exported one (`Laid.extAt_over`), the check of the count is none (`Laid.over_first`), and every word after
//! them is as many places earlier. The key lays them where the transcript absorbs them ([`machine::op::LAID`]), and the comparison
//! is also of what it lays with what the runs export.

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec, vec::Vec};

use super::graph::{E, Graph, Id, Kind, Loop, Node, ONE, ZERO, add, gf64_inv, gf64_mul, mul, shrink};
use super::machine::{self, BOOK_MAGIC, CONST, KEY_MAGIC, LAID_TURN, LIMBS, MAX_STAGES, NONE, STATEMENT_WORDS, c, from_tower, k, op, state_words, to_tower, varies};
use core::cell::RefCell;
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
    /// Lean's programs.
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

#[path = "streams.rs"]
mod streams;
pub use streams::streams;

// --- Lean's programs ---

#[derive(Clone, Debug, PartialEq, Eq)]
enum Op {
    Input(u8, u32),
    Const(E),
    Lin(E, Vec<(u32, E)>),
    Mul(u32, u32),
    Zero(u32),
    Word(u32, u64),
    /// No check: where Lean's program checks a word that the check lays.
    None,
}

/// A computation that occurs more than once, apart from where: its operations read the transcript from its own first words on, in the
/// order the words are drawn, and name first the values it is given, then its own. What it leaves, and its structured operations.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Body {
    args: usize,
    ops: Vec<Op>,
    outs: Vec<u32>,
    spans: Vec<Span>,
}

/// A structured operation of a run: its steps `first..last`, its parameters, and the values it reads and leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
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
    pub const CONSTANTS: u8 = 3;
    pub const ROWS: u8 = 4;
    pub const INDEX: u8 = 5;
    pub const BODY: u8 = 6;
    pub const SELECTORS: u8 = 7;
    pub const TILING: u8 = 8;
    pub const HORNER: u8 = 9;
    pub const DOT: u8 = 10;
    pub const COLUMNS: u8 = 11;
    pub const SCALE: u8 = 12;
    pub const HALVE: u8 = 13;
    pub const RUNS: u8 = 14;
}

/// A run: its first absorbed word, one past its last, its operations, and those that are structured, an outer one before those inside.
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
    fn ext(&mut self) -> Made<E> {
        if self.u8()? == 1 {
            return Ok(ONE);
        }
        let mut e = ZERO;
        for w in &mut e {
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
    laid: Laid,
}

/// The absorbed words a check lays (Lean `TransparentClosingLaid.Laid`): where the first would be, the word that it is, and of each
/// value after it the exports word it starts at.
struct Laid {
    first: u32,
    word: u64,
    values: Vec<u32>,
}

impl Laid {
    /// How many words they are.
    fn len(&self) -> u32 {
        1 + D * self.values.len() as u32
    }
}

/// The laid words of `r`, as Lean numbers the absorbed words.
fn laid(r: &mut Reader<'_>) -> Made<Laid> {
    let (first, word) = (r.u32()?, r.u64()?);
    Ok(Laid { first, word, values: (0..r.u32()?).map(|_| r.u32()).collect::<Made<_>>()? })
}

/// Words of a field value.
const D: u32 = LIMBS as u32;

/// Words of the exports stream a value takes (Lean `exportWords`): its own and one more.
const EXPORT: u32 = D + 1;

/// The runs of `r`, their words counted from the transcript's first.
fn steps(r: &mut Reader<'_>) -> Made<Vec<Step>> {
    let mut steps = Vec::new();
    for _ in 0..r.u32()? {
        let (first, last, n) = (r.u32()?, r.u32()?, r.u32()?);
        let mut ops = Vec::with_capacity(n as usize);
        for _ in 0..n {
            ops.push(match r.u8()? {
                0 => Op::Input(r.u8()?, r.u32()?),
                1 => Op::Const(r.ext()?),
                2 => {
                    let (c, n) = (r.ext()?, r.u32()?);
                    Op::Lin(c, (0..n).map(|_| Ok((r.u32()?, r.ext()?))).collect::<Made<_>>()?)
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
        spans.sort_by_key(|s: &Span| (s.first, core::cmp::Reverse(s.last)));
        steps.push(Step { first, last, ops, spans });
    }
    Ok(steps)
}

/// The programs, for transcripts whose header is of `header` words with the statement at `statement`: Lean wrote them for another
/// opening, whose header is of the words before the first run.
fn read(b: &[u8], header: usize, statement: usize) -> Made<Programs> {
    let mut r = Reader(b);
    let mut steps = steps(&mut r)?;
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
    // The programs as they read a proof that has not the laid words.
    let mut laid = laid(&mut r)?;
    laid.first = laid.first.checked_sub(start).ok_or("laid words in the header")? + header as u32;
    let (from, to) = (laid.first, laid.first + laid.len());
    let after = |at: u32, n: u32| match at {
        at if at + n <= from => Ok(at),
        at if at >= to => Ok(at - (to - from)),
        _ => Err("a program reads a laid word as another".to_string()),
    };
    if statement.iter().any(|w| w[1] >= from) {
        return Err("the wiring is after the laid words".into());
    }
    for s in &mut steps {
        // A run ends where the next starts: the one before the laid words, at them.
        s.last = after(s.last, 0)?;
        for o in &mut s.ops {
            match o {
                Op::Word(at, w) if *at == from => {
                    if *w != laid.word {
                        return Err("the laid word is another than the one checked".into());
                    }
                    *o = Op::None;
                }
                Op::Input(0, at) if (from + 1..to).contains(at) && (*at - from - 1) % D == 0 => *o = Op::Input(2, laid.values[((*at - from - 1) / D) as usize]),
                Op::Input(0, at) => *at = after(*at, D)?,
                Op::Word(at, _) => *at = after(*at, 1)?,
                _ => {}
            }
        }
    }
    if r.0.is_empty() { Ok(Programs { steps, statement, laid }) } else { Err("words after the programs".into()) }
}

impl Programs {
    /// The statement's bit at the exports word `at`: its absorbed word and place.
    fn bit(&self, at: u32) -> Option<(u32, u8)> {
        self.statement.iter().find(|s| (s[2]..s[2] + 64 * EXPORT).contains(&at)).map(|s| (s[1], ((at - s[2]) / EXPORT) as u8))
    }
}

/// What the key's program checks, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Check {
    /// A value in the tower basis.
    Zero(E),
    Word(usize, u64),
    Same(usize, usize),
    Grind(usize, u32),
    /// Not a check: what an operation of its own left.
    Made(E),
    /// Not a check: a value the program lays for the transcript, in the tower basis.
    Laid(E),
}

/// A program as a graph, and what it checks.
struct Checks {
    g: Graph,
    zero: Vec<Id>,
    words: Vec<(u32, u64)>,
}

/// What the structured operations of the programs are made of: the book's entries, the bodies, and which body each is that starts at a
/// step of a run.
struct Parts<'a> {
    entries: Vec<&'a [u16]>,
    bodies: Vec<Body>,
    calls: BTreeMap<(usize, usize), usize>,
    /// The lists of a room that its loops run over, in units; of each list, where it starts.
    lists: RefCell<(Vec<u16>, BTreeMap<Vec<u16>, u16>)>,
    /// The layout each list of selectors is of.
    layouts: RefCell<BTreeMap<u16, Vec<Segment>>>,
}

/// A segment of a layout's tiling as the machine runs over it: its variables, the index of its block, and its list.
#[derive(Clone, Debug)]
struct Segment {
    vars: u32,
    sel: u64,
    list: Option<u16>,
    /// Covers of both axes, and variables of the first.
    covers: u32,
}

/// How many values `ops` make.
fn made(ops: &[Op]) -> usize {
    ops.iter().filter(|o| !matches!(o, Op::Zero(_) | Op::Word(..) | Op::None)).count()
}

/// The first words of the transcript that `ops` read, absorbed and drawn.
fn first_words(ops: &[Op], drawn: &BTreeMap<u32, u32>) -> (Option<u32>, Option<u32>) {
    let first = |s: u8| ops.iter().filter_map(|o| if let Op::Input(t, at) = o { (*t == s).then(|| if s == 1 { drawn.get(at).copied() } else { Some(*at) })? } else { None }).min();
    (first(0), first(1))
}

impl Body {
    /// The computation of `span` in `step`, if it reads nothing but the transcript and what it is given.
    fn of(step: &Step, span: &Span, drawn: &BTreeMap<u32, u32>) -> Option<Self> {
        let (ops, before) = (&step.ops[span.first..span.last], made(&step.ops[..span.first]) as u32);
        let (a, d) = first_words(ops, drawn);
        let (a, d, args) = (a.unwrap_or(0), d.unwrap_or(0), span.args.len() as u32);
        let given: BTreeMap<u32, u32> = span.args.iter().enumerate().rev().map(|(i, x)| (*x, i as u32)).collect();
        let name = |x: &u32| if *x >= before { Some(x - before + args) } else { given.get(x).copied() };
        let names = |l: &[u32]| l.iter().map(name).collect::<Option<Vec<_>>>();
        let ops = ops
            .iter()
            .map(|o| {
                Some(match o {
                    Op::Input(0, at) => Op::Input(0, at - a),
                    Op::Input(1, at) => Op::Input(1, drawn.get(at)? - d),
                    Op::Input(..) | Op::Word(..) | Op::None => return None,
                    Op::Const(c) => Op::Const(*c),
                    Op::Lin(c, t) => Op::Lin(*c, t.iter().map(|(x, k)| Some((name(x)?, *k))).collect::<Option<_>>()?),
                    Op::Mul(x, y) => Op::Mul(name(x)?, name(y)?),
                    Op::Zero(x) => Op::Zero(name(x)?),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let inner = step.spans.iter().filter(|s| s.kind != kind::BODY && s.first >= span.first && s.last <= span.last);
        let spans = inner
            .map(|s| Some(Span { first: s.first - span.first, last: s.last - span.first, args: names(&s.args)?, outs: names(&s.outs)?, ..s.clone() }))
            .collect::<Option<_>>()?;
        Some(Body { args: args as usize, ops, outs: names(&span.outs)?, spans })
    }
}

impl<'a> Parts<'a> {
    /// Those of `p`: a body is a computation that occurs twice.
    fn of(p: &Programs, entries: Vec<&'a [u16]>, drawn: &BTreeMap<u32, u32>) -> Self {
        let mut all: Vec<(Body, Vec<(usize, usize)>)> = Vec::new();
        for (i, s) in p.steps.iter().enumerate() {
            for span in s.spans.iter().filter(|s| s.kind == kind::BODY) {
                let Some(b) = Body::of(s, span, drawn) else { continue };
                match all.iter_mut().find(|x| x.0 == b) {
                    Some(x) => x.1.push((i, span.first)),
                    None => all.push((b, vec![(i, span.first)])),
                }
            }
        }
        all.retain(|b| b.1.len() > 1);
        let calls = all.iter().enumerate().flat_map(|(n, b)| b.1.iter().map(move |at| (*at, n))).collect();
        Parts { entries, bodies: all.into_iter().map(|b| b.0).collect(), calls, lists: RefCell::default(), layouts: RefCell::default() }
    }

    /// Where the lists have `list`. The first unit of the code is none of theirs.
    fn list(&self, list: Vec<u16>) -> Made<u16> {
        let (all, at) = &mut *self.lists.borrow_mut();
        if let Some(i) = at.get(&list) {
            return Ok(*i);
        }
        let i = u16::try_from(1 + all.len()).map_err(|_| "lists too long")?;
        all.extend(&list);
        at.insert(list, i);
        Ok(i)
    }

    /// The selectors of a tiling's pieces (Lean `TransparentClosing.flatTiling`) at a point of `vars` coordinates: their list, how many,
    /// the depth of the deepest, and which of them each piece's is.
    fn selectors(&self, tiling: &[u64], vars: u32) -> Made<(u16, u32, Vec<u32>)> {
        struct Piece {
            part: usize,
            vars: u32,
            sel: u64,
            /// By axis: the free variables and the offset; or no free ones, and from where on it is one entry.
            covers: Vec<(bool, u32, u64)>,
        }
        let mut at = tiling.iter().copied();
        let mut next = || at.next().ok_or("a tiling that ends early".to_string());
        let mut segments = Vec::new();
        for _ in 0..next()? {
            let (vars, sel) = (next()? as u32, next()?);
            let parts = (0..next()?).map(|_| (0..next()?).map(|_| next().map(|x| x as u32)).collect::<Made<Vec<_>>>()).collect::<Made<Vec<_>>>()?;
            let mut pieces = Vec::new();
            for _ in 0..next()? {
                let (part, vars, sel) = (next()? as usize, next()? as u32, next()?);
                let axes = parts.get(part).ok_or("a piece of no part")?.len();
                let covers = (0..axes).map(|_| Ok(if next()? == 0 { (true, next()? as u32, next()?) } else { (false, 0, next()?) })).collect::<Made<Vec<_>>>()?;
                pieces.push(Piece { part, vars, sel, covers });
            }
            segments.push((vars, sel, parts, pieces));
        }
        // By place: one that starts as the one before does shares its products.
        let all: Vec<&Piece> = segments.iter().flat_map(|s| &s.3).collect();
        let mut order: Vec<usize> = (0..all.len()).collect();
        order.sort_by_key(|i| (all[*i].sel << all[*i].vars, all[*i].vars));
        let mut list = Vec::new();
        for i in &order {
            let p = all[*i];
            if p.vars > vars || vars - p.vars > 27 || p.sel >> (vars - p.vars) != 0 {
                return Err("a piece past what a key places".into());
            }
            list.extend([(vars - p.vars) as u16 | ((p.sel >> 16) as u16) << 5, p.sel as u16]);
        }
        let mut place = vec![0u32; all.len()];
        order.iter().enumerate().for_each(|(k, i)| place[*i] = k as u32);
        let depth = all.iter().map(|p| vars - p.vars).max().unwrap_or(0);
        let mut first = 0;
        let mut of = Vec::new();
        for (vars, sel, parts, pieces) in &segments {
            let here = &place[first..first + pieces.len()];
            first += pieces.len();
            // A grid: each cover of the first axis with each of the second, if there is one.
            let grid = || {
                let axes = parts.first().filter(|a| parts.len() == 1 && (1..=2).contains(&a.len()) && pieces.iter().all(|p| p.part == 0))?;
                let mut covers: [Vec<(bool, u32, u64)>; 2] = [Vec::new(), Vec::new()];
                for p in pieces {
                    p.covers.iter().zip(&mut covers).for_each(|(c, all)| if !all.contains(c) { all.push(*c) });
                }
                if axes.len() == 1 {
                    covers[1].push((true, 0, 0));
                }
                let whole = |i: usize| (covers[0][i / covers[1].len()], covers[1][i % covers[1].len()]);
                let is = pieces.len() == covers[0].len() * covers[1].len() && pieces.iter().enumerate().all(|(i, p)| p.covers[0] == whole(i).0 && p.covers.get(1).is_none_or(|c| *c == whole(i).1));
                // Each axis from its first entry on, without a gap: what a cover of one entry repeats is all that the others leave.
                let runs = covers.iter().zip([axes[0], *axes.get(1).unwrap_or(&0)]).all(|(c, a)| {
                    a <= 16 && c.iter().enumerate().try_fold(0, |at, (i, (block, free, offset))| (at == *offset && (*block || i + 1 == c.len())).then_some(at + (1u64 << free))).is_some()
                });
                if !is || !runs {
                    return None;
                }
                let mut l = vec![axes[0] as u16, covers[0].len() as u16, *axes.get(1).unwrap_or(&0) as u16, covers[1].len() as u16];
                for (block, free, offset) in covers.iter().flatten() {
                    l.extend([*free as u16 | u16::from(!block) << 8, (offset >> free) as u16]);
                }
                l.extend(here.iter().map(|x| *x as u16));
                Some(l)
            };
            let grid = grid();
            let covers = grid.as_ref().map_or(0, |l| (l[0] + l[1] + l[3]) as u32);
            of.push(Segment { vars: *vars, sel: *sel, list: grid.map(|l| self.list(l)).transpose()?, covers });
        }
        let list = self.list(list)?;
        self.layouts.borrow_mut().insert(list, of);
        Ok((list, depth, place))
    }
}

/// The programs as one graph. A value a run exports to the claim batch is that value, and a bit of the statement is that bit, so the
/// checks that say so are none.
///
/// With `parts`, the structured operations are [`Loop`]s; without, everything is the steps it is made of.
fn assemble(p: &Programs, drawn: &BTreeMap<u32, u32>, parts: Option<&Parts<'_>>) -> Made<(Checks, BTreeMap<u32, Id>)> {
    let mut out = Checks { g: Graph::default(), zero: Vec::new(), words: Vec::new() };
    let mut exports: BTreeMap<u32, Id> = BTreeMap::new();
    for (i, s) in p.steps.iter().enumerate() {
        out.lay(&s.ops, &s.spans, Vec::new(), Some((p, drawn, &mut exports)), parts, i)?;
    }
    let used = out.g.order(&out.zero);
    if used.iter().any(|x| matches!(out.g.get(*x), Node::Given(_))) {
        return Err("a program reads a value nothing exports".into());
    }
    Ok((out, exports))
}

/// What a run has beside its own values: the programs, the drawn word at each of the duplex's offsets, and the values exported so far.
type Around<'a> = (&'a Programs, &'a BTreeMap<u32, u32>, &'a mut BTreeMap<u32, Id>);

impl Checks {
    /// Lay `ops` over the graph, after the values `v`: of the run `step`, or without `around` of a body. The values.
    fn lay(&mut self, ops: &[Op], spans: &[Span], mut v: Vec<Id>, mut around: Option<Around<'_>>, parts: Option<&Parts<'_>>, step: usize) -> Made<Vec<Id>> {
        let mut past = 0;
        let mut spans = spans.iter().filter(|_| parts.is_some()).peekable();
        for (i, o) in ops.iter().enumerate() {
            if i < past {
                continue;
            }
            while let (Some(span), Some(parts)) = (spans.next_if(|s| s.first <= i), parts) {
                if span.first < i {
                    continue;
                }
                let steps = &ops[span.first..span.last];
                let at = match &around {
                    Some((_, drawn, _)) => first_words(steps, drawn),
                    None => {
                        let first = |s: u8| steps.iter().filter_map(|o| if let Op::Input(t, at) = o { (*t == s).then_some(*at) } else { None }).min();
                        (first(0), first(1))
                    }
                };
                let g = &mut self.g;
                let value = match scaled_sum(g, span, &v) {
                    None => batched(g, span, &v, parts)?,
                    x => x,
                };
                if let Some(x) = value {
                    let before = v.len();
                    v.resize(before + made(steps), Id::MAX);
                    if let Some(out) = span.outs.first().filter(|o| **o as usize >= before) {
                        v[*out as usize] = x;
                    }
                    past = span.last;
                    break;
                }
                let l = if span.kind == kind::BODY {
                    let Some(body) = parts.calls.get(&(step, span.first)).filter(|_| around.is_some()) else { continue };
                    let args = span.args.iter().map(|x| v[*x as usize]).collect();
                    let kind = Kind::Body { body: *body as u32, outs: span.outs.len() as u32 };
                    Some(g.put(Node::Loop(Box::new(Loop { kind, args, at: (at.0.unwrap_or(0), at.1.unwrap_or(0)) }))))
                } else {
                    structured(g, span, &v, at, parts)?
                };
                let Some(l) = l else { continue };
                // The selectors are in the order of their places.
                let place = match g.get(l) {
                    Node::Loop(x) if span.kind == kind::SELECTORS => parts.selectors(&span.params, x.args.len() as u32)?.2,
                    _ => (0..span.outs.len() as u32).collect(),
                };
                let before = v.len();
                // A value inside that nothing outside is told of is none.
                v.resize(before + made(steps), Id::MAX);
                for (j, x) in span.outs.iter().enumerate().filter(|x| *x.1 as usize >= before) {
                    v[*x as usize] = g.put(Node::Out(l, place[j]));
                }
                for j in 0..steps.iter().filter(|o| matches!(o, Op::Zero(_))).count() {
                    self.zero.push(g.put(Node::Out(l, (span.outs.len() + j) as u32)));
                }
                past = span.last;
                break;
            }
            if i < past {
                continue;
            }
            let g = &mut self.g;
            let x = match (o, &mut around) {
                (Op::Input(0, at), _) => g.put(Node::Absorbed(*at)),
                (Op::Input(1, at), None) => g.put(Node::Drawn(*at)),
                (Op::Input(1, at), Some((_, drawn, _))) => g.put(Node::Drawn(*drawn.get(at).ok_or("a program reads a word nobody draws")?)),
                (Op::Input(2, at), Some((p, _, exports))) => match p.bit(*at) {
                    Some((w, b)) => g.put(Node::Bit(w, b)),
                    None => match exports.get(at) {
                        Some(x) => *x,
                        None => g.put(Node::Given(*at)),
                    },
                },
                (Op::Input(..), _) => return Err("a program reads a fourth stream".into()),
                (Op::Const(c), _) => g.constant(*c),
                (Op::Lin(c, t), _) => g.sum(*c, t.iter().map(|(i, k)| (v[*i as usize], *k)).collect::<Vec<_>>()),
                (Op::Mul(a, b), _) => g.mul(v[*a as usize], v[*b as usize]),
                (Op::Zero(a), Some((_, _, exports))) => {
                    self.zero(v[*a as usize], exports)?;
                    continue;
                }
                (Op::Zero(a), None) => {
                    self.zero.push(v[*a as usize]);
                    continue;
                }
                (Op::Word(at, w), _) => {
                    self.words.push((*at, *w));
                    continue;
                }
                (Op::None, _) => continue,
            };
            v.push(x);
        }
        Ok(v)
    }
}

/// The entries of a region's rows in a book, as the machine's loops read them (`op::CONSTANTS`, `op::ROWS`): its constants by side, and its
/// terms by shift and side, each a list of records. A record's first unit says where it is: the shift in the low eight bits, the side
/// in the two above, whether its key is a row, and whether it ends its side and its shift.
fn entry(span: &Span) -> Made<Option<Vec<u16>>> {
    let unit = |x: u64| u16::try_from(x).map_err(|_| "rows past what a book holds".to_string());
    let mut at = span.params.iter().copied();
    let mut next = || at.next().ok_or("rows that end early".to_string());
    let mut out = Vec::new();
    let head = |shift: u64, side: u64, by_row: u64, end_side: bool, end_shift: bool| {
        if shift > 0xff || side > 2 || by_row > 1 {
            return Err("a shift, a side or an order past what a book numbers".to_string());
        }
        Ok(shift as u16 | (side as u16) << 8 | (by_row as u16) << 10 | u16::from(end_side) << 11 | u16::from(end_shift) << 12)
    };
    match span.kind {
        kind::CONSTANTS => {
            next()?;
            for _ in 0..next()? {
                let (side, groups) = (next()?, next()?);
                for g in 0..groups {
                    out.push(head(0, side, 0, g + 1 == groups, false)?);
                    let c = next()?;
                    out.extend((0..4).map(|i| (c >> (16 * i)) as u16));
                    let n = next()?;
                    out.push(unit(n)?);
                    for _ in 0..n {
                        out.push(unit(next()?)?);
                    }
                }
            }
        }
        kind::ROWS => {
            (next()?, next()?);
            for _ in 0..next()? {
                let (shift, sides) = (next()?, next()?);
                for s in 0..sides {
                    let (side, by_row, groups) = (next()?, next()?, next()?);
                    for g in 0..groups {
                        let last = g + 1 == groups;
                        out.push(head(shift, side, by_row, last, last && s + 1 == sides)?);
                        out.push(unit(next()?)?);
                        let n = next()?;
                        out.push(unit(n)?);
                        for _ in 0..n {
                            out.push(unit(next()?)?);
                        }
                    }
                }
            }
        }
        _ => return Ok(None),
    }
    Ok((!out.is_empty()).then_some(out))
}

/// The rows of the circuits that `programs`, Lean's, run over: a word of kind, how many
/// entries, where each starts and the last ends, in units, and their units, four a word. A room's circuits are among those of the
/// room that has every kind of item, so one book serves the rooms of a program.
pub fn book(programs: &[u8]) -> Made<Vec<u64>> {
    let mut entries: Vec<Vec<u16>> = Vec::new();
    for span in steps(&mut Reader(programs))?.iter().flat_map(|s| &s.spans) {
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

/// `eq` at the point `x` of each index of `list`, as two tables and a product each, where that is fewer products than each by itself.
fn products(g: &mut Graph, list: &[u64], x: &[Id], parts: &Parts<'_>) -> Made<Option<Id>> {
    let (vars, n) = (x.len() as u32, list.len() as u32);
    let low = vars / 2;
    if !(4..=16).contains(&vars) || n + (1 << low) + (1 << (vars - low)) >= n * (vars - 1) {
        return Ok(None);
    }
    let most = |f: &dyn Fn(u64) -> u64| list.iter().map(|x| f(*x)).max().unwrap_or(0) as u32 + 1;
    let (lows, highs) = (most(&|x| x & ((1 << low) - 1)), most(&|x| x >> low));
    let mut args = Vec::new();
    for (half, len) in [(&x[..low as usize], lows), (&x[low as usize..], highs)] {
        let t = g.put(Node::Loop(Box::new(Loop { kind: Kind::Table, args: half.to_vec(), at: (0, 0) })));
        args.extend((0..len).map(|i| g.put(Node::Out(t, i))));
    }
    let list = parts.list(list.iter().map(|x| *x as u16).collect())?;
    Ok(Some(g.put(Node::Loop(Box::new(Loop { kind: Kind::Index { list, n, low, lows }, args, at: (0, 0) })))))
}

/// The sum by powers of one value times each of others is that value times the others' sum by powers: `sum_i beta^i (k x_i) =
/// k sum_i beta^i x_i`, one product and not one a value. The value of such a `HORNER` over all that a `Scale` leaves.
fn scaled_sum(g: &mut Graph, span: &Span, v: &[Id]) -> Option<Id> {
    if span.kind != kind::HORNER {
        return None;
    }
    let args: Vec<Id> = span.args.iter().map(|x| v[*x as usize]).collect();
    let (values, beta) = args.split_at(args.len().checked_sub(1)?);
    let Node::Out(l, 0) = g.get(*values.first()?) else { return None };
    let l = *l;
    let Node::Loop(s) = g.get(l).clone() else { return None };
    if s.kind != Kind::Scale || s.args.len() != values.len() + 1 || values.len() < 4 || values.iter().enumerate().any(|(i, x)| *g.get(*x) != Node::Out(l, i as u32)) {
        return None;
    }
    let inner = g.put(Node::Loop(Box::new(Loop { kind: Kind::Horner, args: s.args[1..].iter().chain(beta).copied().collect(), at: (0, 0) })));
    let sum = g.put(Node::Out(inner, 0));
    Some(g.mul(s.args[0], sum))
}

/// A value of the plan by which the machine adds up `eq(x, w)` by powers of `beta` over the words of ports (`op::RUNS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    /// `beta^n`.
    Power(u32),
    /// `prod_(t < free) (1 + x_t + x_t beta^(2^t))`: the sum over a block of `2^free` words is this times `eq` of its place.
    Free(u32),
    /// `eq` of a place at the coordinates from `free` to `top`: `(top, the place from the top on, 32 - free, free)`, so that these are in
    /// the order the machine makes them in.
    Place(u32, u32, u32, u32),
    /// `u + v c`.
    Step(Option<u32>, u32, u32),
    /// `u + r_t (u + v)`.
    Choose(u32, Option<u32>, u32),
}

/// How [`Plan::sums`] cuts the words: the words that are alike from coordinate `low` on are one product of `eq` of that place, and a sum
/// over the coordinates below, which runs that start alike share; `whole` a run of few such pieces is their sum, each piece's power of
/// `beta` being in the sum over the low coordinates; and `apart` a run ends where another port's does.
#[derive(Clone, Copy)]
struct Cut {
    low: u32,
    whole: bool,
    apart: bool,
}

/// The values of a plan, each once.
#[derive(Default)]
struct Plan {
    parts: Vec<Part>,
    at: BTreeMap<Part, u32>,
}

impl Plan {
    fn put(&mut self, p: Part) -> u32 {
        *self.at.entry(p).or_insert_with(|| {
            self.parts.push(p);
            self.parts.len() as u32 - 1
        })
    }

    fn place(&mut self, free: u32, top: u32, w: u32) -> u32 {
        self.put(Part::Place(top, w << free, 32 - free, free))
    }

    /// `a`, of `n` words, and `b` after it.
    fn join(&mut self, a: u32, n: u32, b: u32) -> u32 {
        let power = self.put(Part::Power(n));
        self.put(Part::Step(Some(a), power, b))
    }

    /// The sum over the `n` consecutive words from `w` on.
    fn run(&mut self, w: u32, n: u32, vars: u32, cut: Cut) -> u32 {
        let side = 1 << cut.low;
        // Whole blocks, each as long as may be, and parts of the shortest: `eq` of the place, the sum over the free coordinates.
        let (mut pieces, mut at) = (Vec::new(), w);
        while at < w + n {
            let left = w + n - at;
            let (free, len, sum) = if at % side == 0 && left >= side {
                let free = (cut.low..=vars).rev().find(|k| at % (1 << k) == 0 && left >= 1 << k).unwrap_or(cut.low);
                (free, 1 << free, (free != 0).then(|| self.put(Part::Free(free))))
            } else {
                let (from, len) = (at % side, left.min(side - at % side));
                let mut sum = self.place(0, cut.low, from + len - 1);
                for j in (from..from + len - 1).rev() {
                    let e = self.place(0, cut.low, j);
                    sum = self.join(e, 1, sum);
                }
                (cut.low, len, Some(sum))
            };
            let place = (free != vars).then(|| self.place(free, vars, at >> free));
            pieces.push((at - w, len, place, sum));
            at += len;
        }
        if cut.whole && pieces.len() < 4 {
            let mut all = None;
            for (before, _, place, sum) in pieces {
                let sum = match (sum, before) {
                    (s, 0) => s,
                    (None, n) => Some(self.put(Part::Power(n))),
                    (Some(s), n) => {
                        let power = self.put(Part::Power(n));
                        Some(self.put(Part::Step(None, power, s)))
                    }
                };
                all = match (all, place, sum) {
                    (None, Some(p), None) => Some(p),
                    (None, None, s) => s,
                    (u, Some(p), Some(s)) => Some(self.put(Part::Step(u, p, s))),
                    _ => unreachable!("a run of a word at least, each word once"),
                };
            }
            return all.expect("a piece");
        }
        let mut all = None;
        for (_, len, place, sum) in pieces.into_iter().rev() {
            let piece = match (place, sum) {
                (Some(p), Some(s)) => self.put(Part::Step(None, p, s)),
                (p, s) => p.or(s).expect("a block of all words has free coordinates"),
            };
            all = Some(all.map_or(piece, |rest| self.join(piece, len, rest)));
        }
        all.expect("a piece")
    }

    /// The sum over each of `ports`, lists of words. Runs that occur more than once are made once, and so are two neighbours that do: of
    /// these those that occur most are joined first.
    fn sums(&mut self, ports: &[&[u64]], vars: u32, cut: Cut) -> Vec<u32> {
        let runs: Vec<Vec<&[u64]>> = ports.iter().map(|p| p.chunk_by(|a, b| a + 1 == *b).collect()).collect();
        let ends: BTreeSet<u64> = runs.iter().flatten().filter(|_| cut.apart).flat_map(|r| [r[0], r[r.len() - 1] + 1]).collect();
        let mut len: BTreeMap<u32, u32> = BTreeMap::new();
        let mut lists: Vec<Vec<u32>> = Vec::new();
        for port in runs {
            let pieces = port.into_iter().flat_map(|r| r.chunk_by(|_, b| !ends.contains(b)));
            lists.push(pieces.map(|r| {
                let x = self.run(r[0] as u32, r.len() as u32, vars, cut);
                len.insert(x, r.len() as u32);
                x
            }).collect());
        }
        loop {
            let mut n: BTreeMap<(u32, u32), usize> = BTreeMap::new();
            for l in &lists {
                // Of three alike in a row, one pair.
                let mut i = 0;
                while i + 1 < l.len() {
                    *n.entry((l[i], l[i + 1])).or_default() += 1;
                    i += 1 + usize::from(l[i] == l[i + 1] && l.get(i + 2) == Some(&l[i]));
                }
            }
            let best = n.into_iter().filter(|x| x.1 > 1).max_by_key(|(p, n)| (*n, len[&p.0].is_power_of_two(), core::cmp::Reverse(*p)));
            let Some(((a, b), _)) = best else { break };
            let both = self.join(a, len[&a], b);
            len.insert(both, len[&a] + len[&b]);
            for l in &mut lists {
                let mut out = Vec::with_capacity(l.len());
                let mut i = 0;
                while i < l.len() {
                    let two = l[i..].starts_with(&[a, b]);
                    out.push(if two { both } else { l[i] });
                    i += 1 + usize::from(two);
                }
                *l = out;
            }
        }
        lists.iter().map(|l| l[..l.len() - 1].iter().rev().fold(l[l.len() - 1], |sum, a| self.join(*a, len[a], sum))).collect()
    }

    /// `sum_p eq(r, p) x_p` for the values `x`, of `coordinates` coordinates `r`.
    fn chosen(&mut self, mut x: Vec<u32>, coordinates: u32) -> u32 {
        for t in 0..coordinates {
            x = x.chunks(2).map(|p| if p.get(1) == Some(&p[0]) { p[0] } else { self.put(Part::Choose(p[0], p.get(1).copied(), t)) }).collect();
        }
        x[0]
    }

    /// The list of the operation that leaves the values `outs`, how many values it keeps beside them, and its products.
    fn list(&self, vars: u32, outs: &[u32]) -> (Vec<u16>, u32, usize) {
        // What the sums need, each after what it needs.
        let (mut seen, mut steps, mut powers, mut free) = (BTreeSet::new(), Vec::new(), BTreeSet::new(), 0);
        let mut places = BTreeSet::new();
        let mut stack: Vec<(u32, bool)> = outs.iter().map(|x| (*x, false)).collect();
        while let Some((x, done)) = stack.pop() {
            if done {
                steps.push(x);
            } else if seen.insert(x) {
                match self.parts[x as usize] {
                    Part::Power(n) => _ = powers.insert(n),
                    Part::Free(k) => free = free.max(k),
                    p @ Part::Place(..) => _ = places.insert(p),
                    Part::Step(u, v, c) => stack.extend([(x, true), (v, false), (c, false)].into_iter().chain(u.map(|u| (u, false)))),
                    Part::Choose(u, v, _) => stack.extend([(x, true), (u, false)].into_iter().chain(v.map(|v| (v, false)))),
                }
            }
        }
        let squares = powers.iter().map(|n| n.ilog2() + 1).max().unwrap_or(1).max(free);
        // A power that is no square: that of its bits below the highest, times that.
        let mut power: BTreeMap<u32, u16> = (0..squares).map(|t| (1 << t, t as u16)).collect();
        let mut more = Vec::new();
        for n in powers {
            let mut sum = 0;
            for t in (0..squares).filter(|t| n >> t & 1 == 1) {
                let next = sum + (1 << t);
                if !power.contains_key(&next) {
                    more.extend([power[&sum], t as u16]);
                    power.insert(next, power.len() as u16);
                }
                sum = next;
            }
        }
        let before = power.len() + free as usize;
        let place: BTreeMap<Part, usize> = places.iter().enumerate().map(|(i, p)| (*p, before + i)).collect();
        let step: BTreeMap<u32, usize> = steps.iter().enumerate().map(|(i, x)| (*x, before + places.len() + i)).collect();
        let name = |x: u32| match self.parts[x as usize] {
            Part::Power(n) => power[&n],
            Part::Free(k) => (power.len() + k as usize - 1) as u16,
            p @ Part::Place(..) => place[&p] as u16,
            _ => step[&x] as u16,
        };
        let counts = [vars, free, squares, more.len() as u32 / 2, places.len() as u32, steps.len() as u32, outs.len() as u32];
        let mut out: Vec<u16> = counts.iter().map(|x| *x as u16).collect();
        let mut products = more.len() / 2 + (2 * free as usize).saturating_sub(1) + steps.len();
        out.extend(more);
        let mut last = None;
        for p in &places {
            let Part::Place(top, w, _, free) = *p else { unreachable!("a place") };
            out.extend([(free | top << 8) as u16, (w >> free) as u16]);
            let here = (free as usize, top as usize, w >> free);
            let (same, other) = machine::alike(last, here);
            products += here.1 - here.0 - same - usize::from(same == 0 || other);
            last = Some(here);
        }
        let or = |x: Option<u32>| x.map_or(NONE, name);
        out.extend(steps.iter().flat_map(|x| match self.parts[*x as usize] {
            Part::Step(u, v, c) => [or(u), name(v), name(c)],
            Part::Choose(u, v, t) => [name(u), or(v), 0x8000 | t as u16],
            _ => unreachable!("a step"),
        }));
        out.extend(outs.iter().map(|x| name(*x)));
        (out, vars + (before + places.len() + steps.len()) as u32, products)
    }
}

/// The plans of `sum_p eq(r, p) sum_i beta^i eq(x, w_(p, i))` for the words `w` of the ports after each one's first `before`, when there
/// are any, and with one after it of `sum_p eq(r, p) eq(x, w_(p, 0))` when `before` is one: by way of cutting the words, the list, how
/// many values it keeps, and its products.
pub(super) fn plans(ports: &[&[u64]], before: usize, vars: u32, coordinates: u32) -> Vec<(Vec<u16>, u32, usize)> {
    let after: Vec<&[u64]> = ports.iter().map(|w| &w[before..]).collect();
    let of = |cut: Cut| {
        let mut plan = Plan::default();
        let mut outs = Vec::new();
        if after.iter().all(|w| !w.is_empty()) {
            let sums = plan.sums(&after, vars, cut);
            outs.push(plan.chosen(sums, coordinates));
        }
        if before == 1 {
            let firsts = ports.iter().map(|w| plan.run(w[0] as u32, 1, vars, cut)).collect();
            outs.push(plan.chosen(firsts, coordinates));
        }
        plan.list(vars, &outs)
    };
    let ways = [(false, false), (false, true), (true, false), (true, true)];
    (0..=vars.min(4)).flat_map(|low| ways.map(|(whole, apart)| of(Cut { low, whole, apart }))).collect()
}

/// The value of a `RUNS`, the sum by powers of the weights of the claims on a segment, from the sums over its ports' words.
fn batched(g: &mut Graph, span: &Span, v: &[Id], parts: &Parts<'_>) -> Made<Option<Id>> {
    let ([before, ports, n, words @ ..], kind::RUNS) = (&span.params[..], span.kind) else { return Ok(None) };
    let args: Vec<Id> = span.args.iter().map(|x| v[*x as usize]).collect();
    let (before, ports, n) = (*before as usize, *ports as usize, *n as usize);
    if args.len() < 14 + ports || words.len() != n * ports.max(1) || before > 1 || n < before || n == 0 || args.iter().any(|x| matches!(g.get(*x), Node::Bit(..))) {
        return Ok(None);
    }
    let (tau, rest) = args.split_at(6);
    let (pi, rest) = rest.split_at(ports);
    let (low, rest) = rest.split_at(6);
    let (x, beta) = rest.split_at(rest.len() - 1);
    let vars = x.len() as u32;
    if vars > 16 || words.iter().any(|w| w >> vars != 0) {
        return Ok(None);
    }
    // The ports' weights are `eq` at a point: of no coordinate, of one, or a table's.
    let point = match pi {
        [] => Vec::new(),
        [one] if *g.get(*one) == Node::Const(ONE) => Vec::new(),
        [not, r] if *g.get(*not) == Node::Sum(ONE, vec![(*r, ONE)]) => vec![*r],
        _ => match g.get(pi[0]) {
            Node::Out(t, 0) if pi.iter().enumerate().all(|(i, x)| *g.get(*x) == Node::Out(*t, i as u32)) => match g.get(*t) {
                Node::Loop(l) if l.kind == Kind::Table => l.args.clone(),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        },
    };
    // The way of cutting the words that leaves the fewest products.
    let plans = plans(&words.chunks(n).collect::<Vec<_>>(), before, vars, point.len() as u32);
    let (list, work, _) = plans.into_iter().min_by_key(|(list, _, products)| (*products, list.len())).ok_or("no way to cut")?;
    // The words after each port's first, when a port has any: the claim on the enable words alone has none.
    let rest = n > before;
    let outs = u32::from(rest) + before as u32;
    let kind = Kind::Runs { list: parts.list(list)?, vars, outs, work };
    let sums = g.put(Node::Loop(Box::new(Loop { kind, args: [x, &point, beta].concat(), at: (0, 0) })));
    // `eq` of the low six coordinates: at `tau`, by one more power for the words after the first, and at zero for that.
    let mut value = None;
    if rest {
        let at: Vec<Id> = low.iter().zip(tau).map(|(x, t)| g.sum(ONE, [(*x, ONE), (*t, ONE)])).collect();
        let sum = g.put(Node::Out(sums, 0));
        value = Some(g.prod(at.into_iter().chain([sum]).chain(beta.iter().copied().take(before))));
    }
    if before == 1 {
        let zero: Vec<Id> = low.iter().map(|x| g.sum(ONE, [(*x, ONE)])).collect();
        let first = g.put(Node::Out(sums, u32::from(rest)));
        let first = g.prod(zero.into_iter().chain([first]));
        value = Some(value.map_or(first, |v| g.add(v, first)));
    }
    Ok(value)
}

/// The structured operation of `span`, a value of the graph, if the machine runs its kind.
fn structured(g: &mut Graph, span: &Span, v: &[Id], words: (Option<u32>, Option<u32>), parts: &Parts<'_>) -> Made<Option<Id>> {
    let mut args: Vec<Id> = span.args.iter().map(|x| v[*x as usize]).collect();
    // Sums over the statement's bits have instructions of their own.
    if args.iter().any(|x| matches!(g.get(*x), Node::Bit(..))) {
        return Ok(None);
    }
    let mut at = (0, 0);
    let param = |i: usize| span.params.get(i).map(|x| *x as u32).ok_or("a structured operation without its parameters".to_string());
    let kind = match span.kind {
        kind::TABLE if (2..=12).contains(&args.len()) => Kind::Table,
        kind::ROUNDS | kind::QUADS => {
            at = (words.0.ok_or("rounds without messages")?, words.1.ok_or("rounds without challenges")?);
            if span.kind == kind::QUADS { Kind::Quads { vars: param(0)? } } else { Kind::Rounds { degree: param(0)?, vars: param(1)? } }
        }
        kind::CONSTANTS | kind::ROWS => {
            let Some(e) = entry(span)? else { return Ok(None) };
            let entry = parts.entries.iter().position(|b| *b == e).ok_or("rows that are not in the book")? as u16;
            let rows = param(0)?;
            if span.kind == kind::ROWS {
                // No value for a word past the last that a record reads: a record's key is a word or its items are.
                let (all, mut words, mut i) = (param(1)?, 0, 0);
                while i < e.len() {
                    let (n, by_row) = (e[i + 2] as usize, e[i] >> 10 & 1 == 1);
                    let read = if by_row { e[i + 3..i + 3 + n].iter().copied().max() } else { Some(e[i + 1]) };
                    words = words.max(read.map_or(0, |w| w as u32 + 1));
                    i += 3 + n;
                }
                args.drain((rows + words) as usize..(rows + all) as usize);
                Kind::Rows { entry, rows, words }
            } else {
                Kind::Constants { entry, rows }
            }
        }
        kind::INDEX => return products(g, &span.params, &args, parts),
        kind::COLUMNS => {
            let (low, high) = args.split_at(param(0)? as usize);
            let Some(table) = products(g, &span.params[1..], high, parts)? else { return Ok(None) };
            let low = g.prod(low.to_vec());
            args = [low].into_iter().chain((0..span.outs.len() as u32).map(|i| g.put(Node::Out(table, i)))).collect();
            Kind::Scale
        }
        kind::SCALE if args.len() > 3 => Kind::Scale,
        kind::HALVE if args.len() > 7 && args.len() % 2 == 0 => Kind::Halve,
        kind::HORNER if args.len() > 3 => Kind::Horner,
        kind::DOT if args.len() > 5 => Kind::Dot,
        kind::SELECTORS if !span.outs.is_empty() => {
            let (list, depth, place) = parts.selectors(&span.params, args.len() as u32)?;
            Kind::Selectors { list, n: place.len() as u32, depth }
        }
        kind::TILING if span.outs.len() == 1 => {
            // The point of the claim, its constants among what is given; then the table's point and the selectors.
            let given = span.params.iter().filter(|x| **x == 2).count();
            let mut values = args[..given].iter();
            let z: Vec<Id> = span.params.iter().map(|x| if *x == 2 { *values.next().expect("counted") } else { g.constant([*x, 0, 0]) }).collect();
            let rest = &args[given..];
            let Some((i, Node::Out(l, _))) = rest.iter().enumerate().find_map(|(i, x)| match g.get(*x) {
                Node::Out(l, _) if matches!(g.get(*l), Node::Loop(l) if matches!(l.kind, Kind::Selectors { .. })) => Some((i, g.get(*x).clone())),
                _ => None,
            }) else {
                return Ok(None);
            };
            let Node::Loop(s) = g.get(l).clone() else { return Ok(None) };
            let Kind::Selectors { list, n, .. } = s.kind else { return Ok(None) };
            // The segments whose block the constants do not rule out.
            let layouts = parts.layouts.borrow();
            let on = |s: &&Segment| span.params[s.vars as usize..].iter().enumerate().all(|(i, x)| *x == 2 || *x == s.sel >> i & 1);
            let segments: Vec<&Segment> = layouts[&list].iter().filter(on).collect();
            let [Segment { vars, list: Some(tiling), covers, .. }] = segments[..] else { return Ok(None) };
            if span.params[*vars as usize..].contains(&2) {
                return Ok(None);
            }
            args = z[..*vars as usize].iter().chain(&rest[..i]).copied().collect();
            args.extend((0..n).map(|j| g.put(Node::Out(l, j))));
            Kind::Tiling { list: *tiling, vars: *vars, point: i as u32, covers: *covers }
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
            let mut seen = ZERO;
            for (y, k) in &t {
                let Node::Bit(w, b) = self.g.get(*y) else { continue };
                let l = w.checked_sub(at).filter(|l| (*l as usize) < LIMBS).ok_or("a bit of another word")? as usize;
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
            for l in 0..LIMBS {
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
    let take = |g: &mut Graph, at: &mut u32| {
        *at += D;
        g.put(Node::Absorbed(*at - D))
    };
    let draws = |g: &mut Graph, draw: &mut u32| {
        *draw += D;
        g.put(Node::Drawn(*draw - D))
    };
    // The lanes: their value at the point's first six coordinates is the claim's.
    let lanes = at;
    let mut s: Vec<Id> = (0..64).map(|_| take(g, &mut at)).collect();
    for z in &point[..6] {
        s = s.chunks_exact(2).map(|p| line(g, p[0], p[1], *z)).collect();
    }
    checks.push(g.add(s[0], value));
    draw += D; // eta, for more claims than one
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
    at += D; // the high coefficient, which the queries check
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
    /// Absorbed values that the transcript has not taken when they are read.
    Written(u32, u32, u32),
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
    /// Where a body's code starts.
    Body(u32),
    /// The first of up to eight registers in a row, below `2^13`, and in the three bits above it how many less one.
    Run(u32, u32),
}

/// What all the code of a key shares: its constants, and those of the base field.
#[derive(Default)]
struct Shared {
    consts: BTreeMap<E, u16>,
    scalars: Vec<u64>,
    scalar_at: BTreeMap<u64, u16>,
    /// Where the constants of each degree's rounds start among those of the base field.
    newton: BTreeMap<u32, u16>,
    /// Of each body, in the order it makes them, which of its checks each is; and its code.
    bodies: Vec<(Vec<usize>, Vec<u16>)>,
    /// Registers that bodies use.
    frame: u32,
}

struct Writer<'a> {
    g: &'a Graph,
    uses: Vec<u32>,
    at: BTreeMap<Id, u32>,
    regs: u32,
    code: Vec<Ins>,
    shared: &'a mut Shared,
    /// Which of the values checked each check of a structured operation is, by the operation and its value; and those checked so far.
    inside: BTreeMap<(Id, u32), usize>,
    order: Vec<usize>,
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
    /// The turn whose own absorbed words are read before it runs: the one that absorbs what is being laid.
    early: Option<usize>,
}

/// Terms and products an operation has at most, so that it fits a transaction many times over.
const TERMS: usize = 200;
const PRODUCTS: usize = 60;

/// The turn after which so many words are taken and so many drawn.
type Turn<'a> = &'a dyn Fn((u32, u32)) -> usize;

impl<'a> Writer<'a> {
    /// A writer of the code of `g` that makes `roots`, whose words of the transcript are counted from `at`.
    fn new(g: &'a Graph, roots: &[Id], shared: &'a mut Shared, turn: Turn<'_>, at: (u32, u32)) -> Self {
        let (mut used, mut words, mut inside) = (BTreeMap::new(), [BTreeMap::new(), BTreeMap::new()], BTreeMap::new());
        for x in g.order(roots) {
            match g.get(x) {
                Node::Out(l, i) => {
                    let n = used.entry(*l).or_insert(1);
                    *n = (i + 1).max(*n);
                }
                Node::Absorbed(i) => {
                    words[0].insert(*i, turn((at.0 + i + D, 0)));
                }
                Node::Drawn(i) => {
                    words[1].insert(*i, turn((0, at.1 + i + D)));
                }
                _ => {}
            }
        }
        for (i, x) in roots.iter().enumerate() {
            if let Node::Out(l, j) = g.get(*x) {
                inside.insert((*l, *j), i);
            }
        }
        Writer {
            uses: g.uses(roots),
            g,
            at: BTreeMap::new(),
            regs: 0,
            code: Vec::new(),
            shared,
            inside,
            order: Vec::new(),
            alpha: 0,
            lanes: 0,
            z: Vec::new(),
            r: Vec::new(),
            loops: BTreeMap::new(),
            used,
            blocks: Vec::new(),
            words,
            early: None,
        }
    }

    /// Lay `values` for the turn `turn`, which absorbs them after the words of the proof it absorbs: those are read as they are
    /// written, since the transcript takes them and the laid ones at once.
    fn laid(&mut self, values: &[Id], turn: usize) -> Made<()> {
        self.early = Some(turn);
        let at = values.iter().map(|x| self.value(*x)).collect::<Made<Vec<_>>>();
        self.early = None;
        let at = at?;
        let n = at.len() as u32;
        let dst = self.block(n);
        self.code.push(Ins::Loop(op::LAID, 0, dst, n, [Unit::Is(n)].into_iter().chain(at.into_iter().map(Unit::At)).collect()));
        Ok(())
    }

    /// The last words of the transcript that each value reads, absorbed and drawn. The values the opening's own operations read are
    /// `rest`, and come first; then theirs are known.
    fn last_reads(&self, rest: &[Id], roots: &[Id]) -> Vec<(u32, u32)> {
        let g = self.g;
        let later = |a: (u32, u32), b: (u32, u32)| (a.0.max(b.0), a.1.max(b.1));
        let mut reads = vec![(0u32, 0u32); g.nodes.len()];
        for pass in [rest, roots] {
            for x in g.order(pass) {
                let of = |ids: &[Id]| ids.iter().fold((0, 0), |m, y| later(m, reads[*y as usize]));
                reads[x as usize] = match g.get(x) {
                    Node::Const(_) | Node::Arg(_) => (0, 0),
                    Node::Absorbed(at) => (at + D, 0),
                    Node::Drawn(at) => (0, at + D),
                    Node::Bit(at, _) => (at + 1, 0),
                    Node::Given(i) if *i == u32::MAX - RING => later((self.lanes + 64 * D, 0), reads[self.alpha as usize]),
                    Node::Given(i) if *i == u32::MAX - FROB => later(reads[self.alpha as usize], later(of(&self.z), of(&self.r))),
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
                        // A body waits for its words itself: it is begun when those before them are there.
                        later(of(&l.args), (l.at.0 + D * messages * vars, l.at.1 + D * vars))
                    }
                };
            }
        }
        reads
    }

    /// Check that `z`, the `i`-th of the values checked, is zero.
    fn check(&mut self, z: Id, i: usize) -> Made<()> {
        match self.g.get(z) {
            Node::Const(ZERO) => return Err("a check that is none".into()),
            // One that a structured operation makes.
            Node::Out(l, _) if matches!(self.g.get(*l), Node::Loop(o) if matches!(o.kind, Kind::Body { .. })) => return self.run(*l).map(|_| ()),
            Node::Sum(..) | Node::Prod(_) if !self.at.contains_key(&z) && !matches!(self.g.get(z), Node::Prod(f) if f.len() > 2) => self.sum(z, None)?,
            _ => {
                let v = self.value(z)?;
                self.code.push(Ins::Sum { dst: None, terms: vec![v], products: Vec::new(), scaled: Vec::new() });
            }
        }
        self.order.push(i);
        Ok(())
    }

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
        let runs = at.chunk_by(|a, b| self.next(a, b)).count();
        self.code.push(if runs < at.len() / 2 && runs < 256 {
            Ins::Loop(op::LAY, runs as u32, dst, n, self.runs(&at))
        } else {
            Ins::Loop(op::COPY, 0, dst, n, [Unit::Is(n)].into_iter().chain(at.into_iter().map(Unit::At)).collect())
        });
        Ok(Unit::Block(dst, n))
    }

    /// Values as runs of registers in a row: where each starts, and how many.
    fn runs(&self, list: &[Operand]) -> Vec<Unit> {
        let of = |run: &[Operand]| [if let Operand::Reg(r) = run[0] { Unit::Block(r, run.len() as u32) } else { Unit::At(run[0]) }, Unit::Is(run.len() as u32)];
        list.chunk_by(|a, b| self.next(a, b)).flat_map(of).collect()
    }

    /// The registers of the structured operation `x`.
    fn run(&mut self, x: Id) -> Made<u32> {
        if let Some(r) = self.loops.get(&x) {
            return Ok(*r);
        }
        let Node::Loop(l) = self.g.get(x).clone() else { return Err("a value of nothing".into()) };
        let (at, used) = ([Unit::Is(l.at.0), Unit::Is(l.at.1)], self.used.get(&x).copied().unwrap_or(1));
        let n = l.args.len() as u32;
        let (o, small, len, units) = match l.kind {
            Kind::Body { body, outs } => return self.call(x, &l, body, outs),
            Kind::Table => (op::TABLE, n, used, vec![Unit::Is(used), self.row(&l.args)?]),
            Kind::Rounds { degree, vars } => (op::ROUNDS, degree, vars + 1, [&[Unit::Is(vars), Unit::At(self.value(l.args[0])?)][..], &at, &[Unit::Is(self.newton(degree) as u32)]].concat()),
            Kind::Quads { vars } => (op::QUADS, 0, vars + 1, [&[Unit::Is(vars), Unit::At(self.value(l.args[0])?)][..], &at].concat()),
            Kind::Horner => {
                let (beta, values) = l.args.split_last().ok_or("a sum of nothing")?;
                (op::HORNER, 0, 1, vec![Unit::Is(n - 1), self.row(values)?, Unit::At(self.value(*beta)?)])
            }
            Kind::Scale => (op::SCALE, 0, n - 1, vec![Unit::Is(n - 1), self.row(&l.args[1..])?, Unit::At(self.value(l.args[0])?)]),
            Kind::Halve => (op::HALVE, 0, n / 2, vec![Unit::Is(n / 2), self.row(&l.args)?]),
            Kind::Dot => return self.dot(x, &l.args),
            Kind::Runs { list, vars, outs, work } => {
                let (x, rest) = l.args.split_at(vars as usize);
                let (beta, r) = rest.split_last().ok_or("runs without their value")?;
                let r = if r.is_empty() { Unit::Is(NONE as u32) } else { self.row(r)? };
                (op::RUNS, 0, outs + work, vec![Unit::Is(list as u32), self.row(x)?, Unit::At(self.value(*beta)?), r])
            }
            Kind::Index { list, n, low, lows } => {
                let (a, b) = l.args.split_at(lows as usize);
                (op::INDEX, low, n, vec![Unit::Is(n), Unit::Is(list as u32), self.row(a)?, self.row(b)?])
            }
            Kind::Selectors { list, n: pieces, depth } => (op::SELECTORS, n, pieces + depth + 1, vec![Unit::Is(pieces), Unit::Is(list as u32), self.row(&l.args)?]),
            Kind::Tiling { list, vars, point, covers } => {
                let (z, r) = l.args.split_at(vars as usize);
                let (r, s) = r.split_at(point as usize);
                (op::TILING, vars, 2 + covers, vec![Unit::Is(list as u32), self.row(z)?, self.row(r)?, self.row(s)?])
            }
            // Each leaves its sum in its first register; the others are what it keeps between calls.
            Kind::Constants { entry, rows } => {
                let (r, rest) = l.args.split_at(rows as usize);
                let [bits @ .., gamma, g2] = rest else { return Err("constants without their sides".into()) };
                let sides = [Unit::At(self.value(*gamma)?), Unit::At(self.value(*g2)?)];
                (op::CONSTANTS, 0, 2, [&[Unit::Is(entry as u32), self.row(r)?, self.row(bits)?][..], &sides].concat())
            }
            Kind::Rows { entry, rows, words } => {
                let (r, w) = l.args.split_at(rows as usize);
                let (w, rest) = w.split_at(words as usize);
                let [forms @ .., gamma, g2] = rest else { return Err("rows without their sides".into()) };
                let sides = [Unit::At(self.value(*gamma)?), Unit::At(self.value(*g2)?)];
                (op::ROWS, 0, 3, [&[Unit::Is(entry as u32), self.row(r)?, self.row(w)?, self.row(forms)?][..], &sides].concat())
            }
        };
        let dst = self.block(len);
        self.code.push(Ins::Loop(o, small, dst, len, units));
        self.loops.insert(x, dst);
        Ok(dst)
    }

    /// Run the body `body`, of `outs` values, on the values `args`. It takes them in the first registers there are and leaves its own
    /// after them, where the next call would; so they are moved.
    fn call(&mut self, x: Id, l: &Loop, body: u32, outs: u32) -> Made<u32> {
        let args = l.args.iter().map(|x| self.value(*x)).collect::<Made<Vec<_>>>()?;
        let n = args.len() as u32;
        let mut units = vec![Unit::Body(body), Unit::Is(l.at.0), Unit::Is(l.at.1)];
        let runs = self.runs(&args);
        let small = u8::try_from(runs.len() / 2).map_err(|_| "a body given values from too many places")? as u32;
        units.extend(runs);
        self.code.push(Ins::Loop(op::CALL, small, 0, 0, units));
        for j in self.shared.bodies[body as usize].0.clone() {
            self.order.push(*self.inside.get(&(x, outs + j as u32)).ok_or("a check of a body that is none")?);
        }
        let dst = self.block(outs);
        self.code.push(Ins::Loop(op::MOVE, 0, dst, outs, vec![Unit::Is(outs), Unit::Is(n)]));
        self.loops.insert(x, dst);
        Ok(dst)
    }

    /// The sum of the products of the first half of `args`, each with one of the second.
    fn dot(&mut self, x: Id, args: &[Id]) -> Made<u32> {
        let at = args.iter().map(|x| self.value(*x)).collect::<Made<Vec<_>>>()?;
        let (a, b) = at.split_at(at.len() / 2);
        let n = a.len() as u32;
        let row = |l: &[Operand]| if let (Operand::Reg(r), true) = (l[0], l.windows(2).all(|p| self.next(&p[0], &p[1]))) { Some(Unit::Block(r, n)) } else { None };
        let ins = match (row(a), row(b)) {
            (Some(a), Some(b)) => (op::INNER, 0, vec![Unit::Is(n), a, b]),
            (Some(r), None) if n < 256 => (op::GATHER, n, [r, Unit::Is(NONE as u32)].into_iter().chain(b.iter().map(|x| Unit::At(*x))).collect()),
            (None, Some(r)) if n < 256 => (op::GATHER, n, [r, Unit::Is(NONE as u32)].into_iter().chain(a.iter().map(|x| Unit::At(*x))).collect()),
            _ => (op::DOT, 0, Vec::new()),
        };
        let dst = self.reg();
        if ins.0 == op::DOT {
            let mut sums = Vec::new();
            for some in a.iter().zip(b).collect::<Vec<_>>().chunks(PRODUCTS) {
                let r = self.reg();
                let products = some.iter().map(|(a, b)| (vec![**a], vec![**b])).collect();
                self.code.push(Ins::Sum { dst: Some(r), terms: core::mem::take(&mut sums), products, scaled: Vec::new() });
                sums.push(Operand::Reg(r));
            }
            self.code.push(Ins::Sum { dst: Some(dst), terms: sums, products: Vec::new(), scaled: Vec::new() });
        } else {
            self.code.push(Ins::Loop(ins.0, ins.1, dst, 1, ins.2));
        }
        self.loops.insert(x, dst);
        Ok(dst)
    }

    /// `x` as `1 + a + b`.
    fn factor(&mut self, x: Id) -> Made<[Operand; 2]> {
        let (zero, one) = (self.constant(ZERO), self.constant(ONE));
        Ok(match self.short(x) {
            Some((ONE, t)) if t.len() < 3 => {
                let a = self.value(t[0])?;
                [a, if t.len() == 2 { self.value(t[1])? } else { zero }]
            }
            _ => [self.value(x)?, one],
        })
    }

    /// Whether `b` is the register after `a`, in one row.
    fn next(&self, a: &Operand, b: &Operand) -> bool {
        matches!((a, b), (Operand::Reg(a), Operand::Reg(b)) if a + 1 == *b && self.blocks[*a as usize] == self.blocks[*b as usize])
    }

    /// The product of `f` in the register `dst`: factors whose registers follow one another, or that follow one another with one
    /// constant, are one run.
    fn product(&mut self, f: &[Id], dst: u32) -> Made<()> {
        let mut pairs = f.iter().map(|x| self.factor(*x)).collect::<Made<Vec<_>>>()?;
        let place = |x: &Operand| if let Operand::Reg(r) = x { (0, self.blocks[*r as usize], *r) } else { (1, 0, 0) };
        pairs.iter_mut().filter(|p| place(&p[0]) > place(&p[1])).for_each(|p| p.swap(0, 1));
        pairs.sort_by_key(|[a, b]| {
            let (a, (kind, block, b)) = (place(a), place(b));
            (kind, a.1, block, b.wrapping_sub(a.2) * u32::from(kind == 0), a.2)
        });
        // By constant, where there is one.
        pairs.sort_by_key(|[_, b]| if let Operand::Const(c) = b { 1 + *c as u32 } else { 0 });
        let mut units = Vec::new();
        let mut runs = 0;
        for run in pairs.chunk_by(|x, y| self.next(&x[0], &y[0]) && (self.next(&x[1], &y[1]) || matches!((x[1], y[1]), (Operand::Const(a), Operand::Const(b)) if a == b))) {
            for run in run.chunks(8) {
                let Operand::Reg(first) = run[0][0] else { return Err("a product of constants".into()) };
                units.extend([Unit::Run(first, run.len() as u32), if let Operand::Reg(r) = run[0][1] { Unit::Block(r, run.len() as u32) } else { Unit::At(run[0][1]) }]);
                runs += 1;
            }
        }
        self.code.push(Ins::Loop(op::PROD, runs, dst, 1, units));
        Ok(())
    }

    /// Read the value at word `at` of a stream, and those after it that the program reads too and the same turn brings.
    fn read(&mut self, stream: usize, at: u32) -> u32 {
        let turn = self.words[stream][&at];
        let there = |i: &u32| self.words[stream].get(&(at + D * i)) == Some(&turn);
        let node = |i: u32| if stream == 0 { Node::Absorbed(at + D * i) } else { Node::Drawn(at + D * i) };
        let ids: Vec<Id> = (0..200).take_while(there).map(|i| self.g.ids[&node(i)]).take_while(|x| !self.at.contains_key(x)).collect();
        let n = ids.len() as u32;
        let dst = self.block(n);
        self.code.push(match stream {
            0 if self.early == Some(turn) => Ins::Written(dst, at, n),
            0 => Ins::Absorbed(dst, at, n),
            _ => Ins::Drawn(dst, at, n),
        });
        ids.into_iter().enumerate().for_each(|(i, x)| {
            self.at.insert(x, dst + i as u32);
        });
        dst
    }

    fn constant(&mut self, c: E) -> Operand {
        let n = self.shared.consts.len() as u16;
        Operand::Const(*self.shared.consts.entry(c).or_insert(n))
    }

    /// A constant of the base field.
    fn scalar(&mut self, x: u64) -> u16 {
        let all = &mut self.shared.scalars;
        *self.shared.scalar_at.entry(x).or_insert_with(|| {
            all.push(x);
            all.len() as u16 - 1
        })
    }

    /// The first of the constants of rounds of degree `d`.
    fn newton(&mut self, d: u32) -> u16 {
        let all = &mut self.shared.scalars;
        *self.shared.newton.entry(d).or_insert_with(|| {
            all.extend(differences(d));
            (all.len() - differences(d).len()) as u16
        })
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
            Node::Arg(i) => i,
            Node::Prod(f) if f.len() > 2 => {
                let r = self.reg();
                self.product(&f, r)?;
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
            // Of two sums, or a square of one.
            Node::Prod(f) if f.iter().any(|x| self.short(*x).is_some()) => {
                let r = self.reg();
                self.product(&f, r)?;
                r
            }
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
            } else if k[1..] == [0; 2] {
                let v = self.value(y)?;
                scaled.push((self.scalar(k[0]), v));
            } else {
                let (l, r) = (self.operands(y)?, self.constant(k));
                products.push((l, vec![r]));
            }
        }
        for (w, list) in bits {
            for list in list.chunks(TERMS) {
                let r = self.reg();
                let row = list.iter().enumerate().all(|(i, x)| x.0 as usize == i) && list.windows(2).all(|x| self.next(&x[0].1, &x[1].1));
                self.code.push(match list[0].1 {
                    Operand::Reg(first) if row => Ins::Loop(op::BITS, list.len() as u32, r, 1, vec![Unit::Is(w), Unit::Block(first, list.len() as u32)]),
                    _ => Ins::Select(r, w, list.to_vec()),
                });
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
        // Products of registers in a row, each with another.
        let single = scaled.is_empty() && terms.len() < 2 && products.len() > 2 && products.len() < 256 && products.iter().all(|(a, b)| (a.len(), b.len()) == (1, 1));
        for side in 0..2 {
            let mut list: Vec<(Operand, Operand)> = if single { products.iter().map(|(a, b)| if side == 0 { (a[0], b[0]) } else { (b[0], a[0]) }).collect() } else { break };
            list.sort_by_key(|p| if let Operand::Reg(r) = p.0 { r } else { 0 });
            if let (Operand::Reg(first), true) = (list[0].0, list.windows(2).all(|p| self.next(&p[0].0, &p[1].0))) {
                let n = list.len() as u32;
                let r = dst.unwrap_or_else(|| self.reg());
                let base = if let Some(t) = terms.first() { Unit::At(*t) } else { Unit::Is(NONE as u32) };
                let units = [Unit::Block(first, n), base].into_iter().chain(list.iter().map(|p| Unit::At(p.1))).collect();
                self.code.push(Ins::Loop(op::GATHER, n, r, 1, units));
                if dst.is_none() {
                    self.code.push(Ins::Sum { dst, terms: vec![Operand::Reg(r)], products: Vec::new(), scaled: Vec::new() });
                }
                return Ok(());
            }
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
                    Unit::Is(_) | Unit::Body(_) => Vec::new(),
                    Unit::At(x) => vec![x],
                    Unit::Block(r, n) | Unit::Run(r, n) => (r..r + n).map(Operand::Reg).collect(),
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    /// The registers it writes: the first, and how many.
    fn dst(&self) -> Option<(u32, u32)> {
        match self {
            Ins::Absorbed(d, _, n) | Ins::Drawn(d, _, n) | Ins::Written(d, _, n) | Ins::Loop(_, _, d, n, _) => Some((*d, *n)),
            Ins::Select(d, ..) | Ins::Ring(d, ..) | Ins::Frob(d, ..) => Some((*d, 1)),
            Ins::Sum { dst, .. } => dst.map(|d| (d, 1)),
            _ => None,
        }
    }
}

/// The units of the code, and how many registers there are with it: each is free again once nothing reads it. The first `given` are
/// what they are called, and those before `first` are never free. `starts` says where bodies start.
fn encode(code: &[Ins], given: u32, first: u32, starts: &[u16], end: u8) -> Made<(Vec<u16>, usize)> {
    let mut last: BTreeMap<u32, usize> = BTreeMap::new();
    for (i, x) in code.iter().enumerate() {
        x.reads().into_iter().for_each(|r| {
            if let Operand::Reg(r) = r {
                last.insert(r, i);
            }
        });
    }
    let mut free: BTreeSet<u16> = BTreeSet::new();
    let (mut names, mut n): (BTreeMap<u32, u16>, u16) = ((0..given).map(|i| (i, i as u16)).collect(), first as u16);
    let mut out = Vec::new();
    let short = |x: u32| u16::try_from(x).map_err(|_| "a place past 65535".to_string());
    for (i, x) in code.iter().enumerate() {
        let read = |names: &BTreeMap<u32, u16>, r: &Operand| match r {
            Operand::Reg(r) => names[r],
            Operand::Const(c) => CONST + c,
        };
        let reads: Vec<u16> = x.reads().iter().map(|r| read(&names, r)).collect();
        // An operation reads everything before it writes, but for the one that takes many calls.
        let ends: Vec<u32> = x.reads().into_iter().filter_map(|r| if let Operand::Reg(r) = r { (r >= given && last[&r] == i).then_some(r) } else { None }).collect();
        let give = |names: &mut BTreeMap<u32, u16>, free: &mut BTreeSet<u16>| ends.iter().for_each(|r| free.extend(names.remove(r)));
        // The units of a structured operation, by the names before it.
        let units: Vec<u16> = match x {
            Ins::Loop(.., u) => u
                .iter()
                .map(|u| match u {
                    Unit::Is(x) => short(*x),
                    Unit::At(x) => Ok(read(&names, x)),
                    Unit::Block(r, _) => Ok(names[r]),
                    Unit::Body(b) => Ok(starts[*b as usize]),
                    Unit::Run(r, _) if names[r] >= 1 << 13 => Err("a register past 8191".into()),
                    Unit::Run(r, n) => Ok(names[r] | (*n as u16 - 1) << 13),
                })
                .collect::<Made<_>>()?,
            _ => Vec::new(),
        };
        if !matches!(x, Ins::Frob(..) | Ins::Loop(..)) {
            give(&mut names, &mut free);
        }
        let mut unread = Vec::new();
        let dst = match x.dst() {
            None | Some((_, 0)) => NONE,
            // What a body leaves is where it is looked for.
            Some((d, _)) if d < given => d as u16,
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
            Ins::Written(_, at, n) => out.extend([op::WRITTEN as u16 | (*n as u16) << 8, dst, short(*at)?]),
            Ins::Loop(o, small, ..) => {
                out.extend([*o as u16 | (*small as u16) << 8, dst]);
                out.extend(units);
            }
            Ins::Sum { terms, products, scaled, .. } if scaled.is_empty() && matches!((&terms[..], &products[..]), ([_, _], []) | ([] | [_], [_])) && products.iter().all(|(a, b)| (a.len(), b.len()) == (1, 1)) => {
                let o = [op::MUL, op::MUL_ADD, op::ADD][terms.len()];
                out.extend([o as u16, dst]);
                next(&mut out, terms.len() + 2 * products.len());
            }
            Ins::Sum { terms, products, scaled, .. } if scaled.is_empty() && products.len() > 1 && products.iter().all(|(a, b)| (a.len(), b.len()) == (1, 1)) => {
                out.extend([op::DOT as u16 | (products.len() as u16) << 8, terms.len() as u16, dst]);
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
    out.push(end as u16);
    Ok((out, n as usize))
}

/// The transcript as turns of words absorbed and then drawn, and which drawn word each of the duplex's drawn-stream offsets is
/// (`TransparentVm.Cursor`), for Lean's programs. The absorbed words `laid`, from the first to one past the last, are none of a proof's:
/// they are the last their turn absorbs, and which turn that is, is the third thing returned.
fn turns(events: &[Event], laid: Option<(u32, u32)>) -> Made<(Vec<[u64; 2]>, BTreeMap<u32, u32>, Option<usize>)> {
    let (mut turns, mut map): (Vec<[u64; 2]>, _) = (Vec::new(), BTreeMap::new());
    let (mut blocks, mut place, mut drawn) = (0, None, 0);
    let (mut pending, mut open) = (0, false);
    let (mut absorbed, mut lays, mut turn) = (0, false, None);
    for e in events {
        match e {
            Event::Absorb => {
                if laid.is_some_and(|(from, to)| (from..to).contains(&absorbed)) {
                    lays = true;
                } else if lays {
                    return Err("a turn absorbs words of the proof after laid ones".into());
                } else {
                    pending += 1;
                }
                absorbed += 1;
                (place, open) = (None, false);
            }
            Event::Draw => {
                if !open {
                    if core::mem::take(&mut lays) {
                        turn = Some(turns.len());
                    }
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
                if lays {
                    return Err("laid words that no draw follows".into());
                }
                if open || pending != 0 {
                    turns.push([core::mem::take(&mut pending), 0]);
                }
                (place, open) = (None, false);
            }
        }
    }
    if lays || laid.is_some_and(|(from, to)| from < to) != turn.is_some() {
        return Err("laid words that the transcript does not absorb".into());
    }
    Ok((turns, map, turn))
}

/// The turns as the key has them: the words of the proof absorbed, the words drawn, and how many turns in a row are so. The turn
/// `laid` is by itself, marked, and followed by its word: the first that the check lays for it.
pub fn packed(turns: &[[u64; 2]], laid: Option<(usize, u64)>) -> Vec<u64> {
    let runs = |t: &[[u64; 2]]| t.chunk_by(|a, b| a == b).map(|t| t[0][0] | t[0][1] << 16 | (t.len() as u64) << 32).collect::<Vec<_>>();
    match laid {
        None => runs(turns),
        Some((i, word)) => [runs(&turns[..i]), vec![turns[i][0] | turns[i][1] << 16 | 1 << 32 | LAID_TURN, word], runs(&turns[i + 1..])].concat(),
    }
}

fn tower(x: &E) -> E {
    x.map(to_tower)
}

/// `dual_Y(v)^(2^b)` by `b` then `v`, as masks over `1, Y, ..`: `dual_Y` the trace-dual of that basis of `F_2[Y]/(f)`, the subfield of
/// the field that its constants over `F_2` make (`dsig_binfield::pcs::RingFrobCoeffs`).
pub(super) fn dual_y() -> Vec<u64> {
    let of = |m: u32| -> E { core::array::from_fn(|i| (m >> i & 1) as u64) };
    let mask = |x: &E| (0..LIMBS).fold(0u64, |m, i| m | x[i] << i);
    let trace = |x: E| {
        let (mut acc, mut cur) = (ZERO, x);
        for _ in 0..LIMBS {
            acc = add(&acc, &cur);
            cur = mul(&cur, &cur);
        }
        acc == ONE
    };
    let dual = (0..LIMBS).map(|v| (0..1u32 << LIMBS).find(|m| (0..LIMBS).all(|u| trace(mul(&of(1 << u), &of(*m))) == (u == v))).expect("a dual basis"));
    let mut row: Vec<E> = dual.map(of).collect();
    let mut out = Vec::new();
    for _ in 0..LIMBS {
        out.extend(row.iter().map(mask));
        row = row.iter().map(|x| mul(x, x)).collect();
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

/// The tables of the ring switch, which are the same in every key: `(FROB_X, FROB_Y)`.
pub fn ring_tables() -> (Vec<u64>, Vec<u64>) {
    (conjugates(), dual_y())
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
    /// What the check lays, for the turn that absorbs it.
    Laid(usize),
}

/// The key of a form.
pub fn make(form: &Form<'_>) -> Made<Vec<u64>> {
    let o = &form.opening;
    let programs = read(form.programs, form.header.len(), form.statement)?;
    // The events are of a transcript, which absorbs the laid words; a proof and the programs as read have none of them.
    let lays = &programs.laid;
    let (turns, drawn, laid_turn) = turns(form.events, Some((lays.first, lays.first + lays.len())))?;
    let absorbed = form.events.iter().filter(|e| **e == Event::Absorb).count() - lays.len() as usize;
    let draws = form.events.iter().filter(|e| **e == Event::Draw).count();
    // The drawn words the opening starts at: past the align before it.
    let start = form.events.iter().position(|e| *e == Event::Align).ok_or("the opening does not start aligned")?;
    let before = |k: Event| form.events[..start].iter().filter(|e| **e == k).count() as u32 - if k == Event::Absorb { lays.len() } else { 0 };
    let parts = Parts::of(&programs, entries(form.book)?, &drawn);
    let (mut checks, exports) = assemble(&programs, &drawn, Some(&parts))?;
    if programs.steps.iter().map(|s| s.last).max() != Some(before(Event::Absorb)) {
        return Err("the programs end before the opening".into());
    }
    // The claim batch exports its claim last: the point, then the value.
    let vars = o.word_vars + 6;
    let end = programs.statement.iter().map(|s| s[2]).min().ok_or("no statement")?;
    let claim = |exports: &BTreeMap<u32, Id>| (0..=vars as u32).map(|i| exports.get(&(end - EXPORT * (vars as u32 + 1 - i))).copied().ok_or("no claim".to_string())).collect::<Made<Vec<_>>>();
    let opened = |checks: &mut Checks, claim: Vec<Id>| opening(o, checks, &claim[..vars], claim[vars], form.root, before(Event::Absorb), before(Event::Draw));
    // The same of the steps alone, to compare with.
    let (mut raw, plain) = assemble(&programs, &drawn, None)?;
    let lean = raw.zero.len();
    opened(&mut raw, claim(&plain)?)?;
    let (places, at, draw) = opened(&mut checks, claim(&exports)?)?;
    if (at as usize, draw as usize) != (absorbed, draws) {
        return Err(format!("the opening absorbs up to {at} of {absorbed} and draws up to {draw} of {draws}"));
    }
    // What is laid: each value as the run that exports it has it.
    let laid = lays.values.iter().map(|at| exports.get(at).copied().ok_or("a laid value that nothing exports".to_string())).collect::<Made<Vec<Id>>>()?;
    // Smaller, the values the two operations of their own read among the roots, and the laid ones.
    let roots: Vec<Id> = checks.zero.iter().copied().chain([places.alpha]).chain(places.z.iter().copied()).chain(places.r.iter().copied()).chain(laid).collect();
    // Body offsets refer to the first call in the original graph, before shrink
    // reorders nodes and drops unused values. Parts numbers the bodies densely.
    let mut first_call = vec![None; parts.bodies.len()];
    if !first_call.is_empty() {
        for node in &checks.g.nodes {
            if let Node::Loop(l) = node {
                if let Kind::Body { body, .. } = l.kind {
                    first_call[body as usize].get_or_insert(l.at);
                }
            }
        }
    }
    // Only the nodes are read from here on. Rebuilding interns the new graph afresh.
    raw.g.ids.clear();
    checks.g.ids.clear();
    let (g, roots) = shrink(checks.g, roots);
    let (zero, rest) = roots.split_at(checks.zero.len());
    let n = places.z.len();
    let (rest, laid) = rest.split_at(1 + n + places.r.len());
    // Each check where the transcript first has every word it reads: after the turn that takes or draws the last of them. A check
    // is written in that order, so the program runs beside the transcript, and the transcript beside the words as they are written.
    let ends: Vec<(u32, u32)> = turns
        .iter()
        .scan((0, 0), |s, t| {
            *s = (s.0 + t[0] as u32, s.1 + t[1] as u32);
            Some(*s)
        })
        .collect();
    // Both counts are cumulative. The turns still missing either input form a prefix.
    let turn = |(taken, drawn): (u32, u32)| ends.partition_point(|e| e.0 < taken || e.1 < drawn);
    let mut shared = Shared::default();
    // The bodies first: those that call them have to know what they check, and in what order.
    for (b, at) in parts.bodies.iter().zip(first_call) {
        let made = body(b, &parts, &mut shared, &turn, at.unwrap_or_default())?;
        shared.bodies.push(made);
    }
    let first = shared.frame;
    let mut w = Writer::new(&g, &roots, &mut shared, &turn, (0, 0));
    (w.alpha, w.lanes, w.z, w.r) = (rest[0], places.lanes, rest[1..1 + n].to_vec(), rest[1 + n..].to_vec());
    let reads = w.last_reads(&[rest, laid].concat(), zero);
    let same: Vec<_> = programs.statement.iter().map(|s| (s[0], s[1])).collect();
    let mut items: Vec<(usize, Item)> = Vec::new();
    // What is laid comes before everything else its turn brings, and is of what the transcript has by then: the words drawn before
    // the turn, and the words absorbed up to those the turn itself absorbs of the proof, which no loop reads for it.
    if let Some(t) = laid_turn {
        let had = if t == 0 { (0, 0) } else { ends[t - 1] };
        let late = |x: Id| reads[x as usize].0 > ends[t].0 || reads[x as usize].1 > had.1;
        if laid.iter().any(|x| late(*x)) || g.order(laid).into_iter().any(|x| matches!(g.get(x), Node::Loop(_)) && reads[x as usize].0 > had.0) {
            return Err("a laid value of words its turn does not have".into());
        }
        items.push((t, Item::Laid(t)));
    }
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
                w.check(zero[i], i)?;
            }
            Item::Laid(t) => w.laid(laid, t)?,
        }
    }
    let (code, order) = (core::mem::take(&mut w.code), core::mem::take(&mut w.order));
    drop(w);
    // A unit that is never run, then the lists, then the bodies, then the program.
    let (mut units, mut starts) = ([&[op::END as u16][..], &parts.lists.borrow().0].concat(), Vec::new());
    for (_, b) in &shared.bodies {
        starts.push(u16::try_from(units.len()).map_err(|_| "bodies too long")?);
        units.extend(b);
    }
    let start = units.len();
    let (code, regs) = encode(&code, 0, first, &starts, op::END)?;
    let code = [units, code].concat();
    if shared.consts.len() >= (u16::MAX - CONST) as usize {
        return Err("too many constants".into());
    }

    // The words.
    let mut key = vec![0u64; k::LEN];
    key[k::MAGIC] = KEY_MAGIC;
    key[k::ABSORBED] = absorbed as u64;
    key[k::HEADER] = form.header.len() as u64;
    key[k::STATEMENT] = form.statement as u64;
    let len = programs.statement.len() + 5;
    key[k::STATEMENT_LEN] = len as u64;
    key[k::ROOT] = form.root as u64;
    key[k::REGS] = regs as u64;
    key[k::START] = start as u64;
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
    let turns = packed(&turns, laid_turn.map(|t| (t, lays.word)));
    key[k::TURNS + 1] = turns.len() as u64;
    table(&mut key, k::TURNS, turns);
    let mut consts = vec![ZERO; shared.consts.len()];
    shared.consts.iter().for_each(|(e, i)| consts[*i as usize] = tower(e));
    key[k::CONSTS + 1] = consts.len() as u64;
    table(&mut key, k::CONSTS, consts.concat());
    let scalars: Vec<u64> = shared.scalars.iter().map(|x| scalar(*x)).collect();
    key[k::SCALARS + 1] = scalars.len() as u64;
    table(&mut key, k::SCALARS, scalars);
    key[k::OPS + 1] = code.len() as u64;
    table(&mut key, k::OPS, code.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect());
    table(&mut key, k::FROB_X, conjugates());
    table(&mut key, k::FROB_Y, dual_y());
    table(&mut key, k::STEPS, o.steps.concat().into_iter().map(to_tower).collect());
    table(&mut key, k::FOLDS, places.folds.clone());

    let words: Vec<Check> = items
        .iter()
        .filter_map(|(_, i)| match *i {
            Item::Word(at, x) => Some(Check::Word(at as usize, x)),
            Item::Same(a, b) => Some(Check::Same(a as usize, b as usize)),
            Item::Grind(at, bits) => Some(Check::Grind(at as usize, bits)),
            Item::Zero(_) | Item::Laid(_) => None,
        })
        .collect();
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
        let given = |w: &[u64], at: usize| -> E { core::array::from_fn(|i| w[at + i]) };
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
                        (Some((w, b)), _) => [absorb(w)[0] >> b & 1, 0, 0],
                        (None, Some(x)) => *x,
                        (None, None) => {
                            open.insert(i, *at);
                            ZERO
                        }
                    }),
                    Op::Const(c) => v.push(*c),
                    Op::Lin(c, t) => {
                        let x = t.iter().fold(*c, |s, (j, k)| add(&s, &if *k == ONE { v[*j as usize] } else { mul(&v[*j as usize], k) }));
                        if let Some(at) = t.iter().find_map(|(j, k)| open.get(j).filter(|_| *k == ONE)) {
                            left.insert(i, (x, *at));
                        }
                        v.push(x);
                    }
                    Op::Mul(a, b) => v.push(mul(&v[*a as usize], &v[*b as usize])),
                    Op::Zero(a) => {
                        if let Some((x, at)) = left.get(a).filter(|l| !exports.contains_key(&l.1)) {
                            exports.insert(*at, *x);
                        } else {
                            want.push(v[*a as usize]);
                        }
                    }
                    Op::Word(..) | Op::None => {}
                }
            }
        }
        let absorbed: Vec<u64> = check[n..].to_vec();
        let drawn_words: Vec<u64> = check[c::LEN..c::LEN + draws].to_vec();
        // The program beside its transcript: it lays what a turn absorbs before the turn, and reads nothing before it is there.
        machine::follows(&HostKeccak256, key, book, &mut check.clone()).map_err(|e| format!("the key's program does not follow its transcript: {e:?}"))?;
        let got = machine::checks(&HostKeccak256, key, book, &mut check).map_err(|e| format!("the key's program: {e:?}"))?;
        let of = |f: fn(&Check) -> Option<E>| got.iter().filter_map(f).collect::<Vec<_>>();
        let made = of(|c| if let Check::Made(x) = c { Some(*x) } else { None });
        let said = of(|c| if let Check::Zero(x) = c { Some(*x) } else { None });
        let read: Vec<&Check> = got.iter().filter(|c| !matches!(c, Check::Zero(_) | Check::Made(_) | Check::Laid(_))).collect();
        // What the key lays is what the runs export, value by value.
        let lays = p.laid.values.iter().map(|at| exports.get(at).map(tower).ok_or("a laid value that nothing exports".to_string())).collect::<Made<Vec<E>>>()?;
        if of(|c| if let Check::Laid(x) = c { Some(*x) } else { None }) != lays {
            return Err("the key lays other values than the runs export".into());
        }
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
                Node::Bit(w, b) => [absorbed[*w as usize] >> b & 1, 0, 0],
                Node::Given(g) if *g == u32::MAX - RING => made[0].map(from_tower),
                Node::Given(g) if *g == u32::MAX - FROB => made[1].map(from_tower),
                Node::Given(_) | Node::Loop(_) | Node::Out(..) | Node::Arg(_) => ZERO,
                Node::Sum(c, t) => t.iter().fold(*c, |s, (y, k)| add(&s, &if *k == ONE { v[*y as usize] } else { mul(&v[*y as usize], k) })),
                Node::Prod(f) => f.iter().fold(ONE, |p, y| mul(&p, &v[*y as usize])),
            };
        }
        if raw.1.iter().zip(&zeros).any(|(x, z)| tower(&v[*x as usize]) != *z) {
            return Err("the opening's checks are not the key's".into());
        }
    }
    Ok(())
}

/// The code of a body: in the order it makes them, which of its checks each is, and the units. It has what it is given in the first
/// registers and leaves its values in those after. The words it reads are counted from its own first, which is at `at` when it is
/// first run.
fn body(b: &Body, parts: &Parts<'_>, shared: &mut Shared, turn: Turn<'_>, at: (u32, u32)) -> Made<(Vec<usize>, Vec<u16>)> {
    let mut c = Checks { g: Graph::default(), zero: Vec::new(), words: Vec::new() };
    let args = (0..b.args as u32).map(|i| c.g.put(Node::Arg(i))).collect();
    let v = c.lay(&b.ops, &b.spans, args, None, Some(parts), 0)?;
    let roots: Vec<Id> = c.zero.iter().copied().chain(b.outs.iter().map(|x| v[*x as usize])).collect();
    let (g, roots) = shrink(c.g, roots);
    let (zero, outs) = roots.split_at(c.zero.len());
    let given = (b.args + outs.len()) as u32;
    let mut w = Writer::new(&g, &roots, shared, turn, at);
    w.block(b.args as u32);
    let left = w.block(outs.len() as u32);
    let reads = w.last_reads(&[], &roots);
    let mut items: Vec<(usize, usize)> = zero.iter().enumerate().map(|(i, z)| (turn((at.0 + reads[*z as usize].0, at.1 + reads[*z as usize].1)), i)).collect();
    items.sort();
    for (_, i) in items {
        w.check(zero[i], i)?;
    }
    let values = outs.iter().map(|x| w.value(*x).map(Unit::At)).collect::<Made<Vec<_>>>()?;
    let n = values.len() as u32;
    w.code.push(Ins::Loop(op::COPY, 0, left, n, [Unit::Is(n)].into_iter().chain(values).collect()));
    let (code, order) = (core::mem::take(&mut w.code), core::mem::take(&mut w.order));
    let (units, regs) = encode(&code, given, given, &[], op::RET)?;
    shared.frame = shared.frame.max(regs as u32);
    Ok((order, units))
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

/// The profile of the program of the key `key`, without the bodies it calls.
pub fn profile(key: &[u64]) -> Made<Profile> {
    let n = key[k::OPS + 1] as usize;
    let unit = |i: usize| (key[key[k::OPS] as usize + i / 4] >> (16 * (i % 4))) as u16;
    let mut p = Profile { registers: key[k::REGS] as usize, constants: key[k::CONSTS + 1] as usize, ..Profile::default() };
    let mut pc = key[k::START] as usize;
    while pc < n {
        let (o, m) = (unit(pc) as u8, (unit(pc) >> 8) as usize);
        p.operations += 1;
        pc += match o {
            op::END => break,
            op::RET => 1,
            op::CALL => {
                p.loops += 1;
                5 + 2 * m
            }
            op::MOVE => 4,
            op::LAY => 2 + 2 * m,
            op::HORNER | op::SCALE | op::INNER => {
                p.loops += 1;
                5
            }
            op::INDEX | op::SELECTORS | op::TILING | op::RUNS => {
                p.loops += 1;
                if o == op::SELECTORS { 5 } else { 6 }
            }
            op::PROD => {
                p.products += (0..m).map(|i| 1 + (unit(pc + 2 + 2 * i) >> 13) as usize).sum::<usize>() - 1;
                2 + 2 * m
            }
            op::BITS => {
                p.selected += m;
                4
            }
            op::GATHER => {
                p.products += m;
                p.sums += 1;
                4 + m
            }
            op::DOT => {
                p.products += m;
                p.sums += 1;
                3 + unit(pc + 1) as usize + 2 * m
            }
            op::ABSORBED | op::DRAWN | op::WRITTEN => {
                p.read += m;
                3
            }
            op::LAID => {
                p.loops += 1;
                3 + unit(pc + 2) as usize
            }
            op::TABLE | op::HALVE | op::ROUNDS | op::QUADS | op::CONSTANTS | op::ROWS | op::COPY => {
                p.loops += 1;
                match o {
                    op::TABLE | op::HALVE => 4,
                    op::QUADS => 6,
                    op::CONSTANTS | op::ROUNDS => 7,
                    op::ROWS => 8,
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
