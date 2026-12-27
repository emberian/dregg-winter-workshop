// SPDX-License-Identifier: AGPL-3.0-or-later
//! A search for a cheaper circuit with the same statement, and the offer that it makes (Lean `Dsig.Compiler.SlabSupercompile`, `PanZk.ZkLean.AutonomousBountyLoop`).
//!
//! [`supercompile_slbc_slrn`] reads a circuit of 64-bit words (`SLBC` v1) and the order in which a prover computes its words (`SLRN`), and gives another
//! circuit that has a witness on exactly the same public words and weighs less, an order for it, and a list of [`Pass`]es as the reason. The search is
//! trusted for nothing: a pass here does what `Pass.run` does in Lean, where `replay_same` proves that a list of passes keeps the statement, so whoever
//! replays the list in Lean has the proof. [`check`] replays it here.
//!
//! What it does, over and over until nothing gets lighter:
//!
//! * a word that is a linear form of others is read as the form and no longer committed. An AND with a mask that is a run of ones is such a form;
//! * rows, products and table reads that compute the same thing are kept once;
//! * a product with zero or a power of two is a shift;
//! * `c * a + c * b` is one product, modulo `2 ^ 64`, when nobody reads the high halves;
//! * a carry row and its sum become the one-row adder when nobody else reads the carries;
//! * what nothing reads is dropped.
//!
//! **The order.** [`run_ok`] is Lean's `Circuit.runOkFast`: each definition reads inputs and earlier words, and every word is reached. Without it a circuit
//! may ask for a witness that only its author has. The inputs stay the inputs of the circuit that was given.
//!
//! **The offer** names its finder in what is proved ([`Upgrade::certificate`]) and travels in a single-use envelope ([`seal`]) until its place in the ledger is fixed. The name alone
//! stops a copy of the offer. It does not stop somebody who reads the new circuit in time from writing the same reason under another name; the envelope does.
//!
//! Orders with uniform blocks or calls are refused ([`HuntError::Unsupported`]).

use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

use dsig_slab::word_ops::{MaskCode, ShiftOp};

use super::slot_encrypt::{GGM_TAPE_BYTES, GgmEnvelopeError, PreFetchedTicket, SealedPayload, Setup, SingleUseTicketEnvelope, Vector, seal_single_use_ticket};

/// Passes over a circuit at most. Each makes it lighter or shorter, so this only bounds the time.
const MOST_ROUNDS: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HuntError {
    Malformed(&'static str),
    Unsupported(&'static str),
    /// The order does not compute every word from the inputs.
    Order,
    /// The certificate does not show what it says.
    Refused(&'static str),
    Seal(GgmEnvelopeError),
}

// ---------------------------------------------------------------------------------------------
// Forms
// ---------------------------------------------------------------------------------------------

pub type Term = (u32, ShiftOp);

/// A constant and shifted words, added without carries (Lean `SlabLin`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Form {
    pub k: u64,
    pub terms: Vec<Term>,
}

impl Form {
    fn word(i: u32) -> Self {
        Form { k: 0, terms: vec![(i, ShiftOp::Id)] }
    }

    fn doubled(i: u32) -> Self {
        Form { k: 0, terms: vec![(i, ShiftOp::Sll(1))] }
    }

    fn xor(&self, o: &Self) -> Self {
        Form { k: self.k ^ o.k, terms: self.terms.iter().chain(&o.terms).copied().collect() }
    }

    /// Lean `norm`: equal terms cancel, the others stay in order.
    fn norm(&self) -> Self {
        let mut live = HashMap::<Term, usize>::new();
        for (i, &t) in self.terms.iter().enumerate() {
            if live.remove(&t).is_none() {
                live.insert(t, i);
            }
        }
        let terms = self.terms.iter().enumerate()
            .filter_map(|(i, &t)| (live.get(&t) == Some(&i)).then_some(t))
            .collect();
        Form { k: self.k, terms }
    }

    fn is_zero(&self) -> bool {
        self.k == 0 && self.terms.is_empty()
    }

    /// Lean `eqForm`.
    fn same(&self, o: &Self) -> bool {
        self.xor(o).norm().is_zero()
    }

    /// Lean `bareWord?`.
    fn bare(&self) -> Option<u32> {
        match self.terms[..] {
            [(i, ShiftOp::Id)] if self.k == 0 => Some(i),
            _ => None,
        }
    }

    fn reads(&self, x: u32) -> bool {
        self.terms.iter().any(|t| t.0 == x)
    }

    fn without(&self, x: u32) -> Self {
        Form { k: self.k, terms: self.terms.iter().filter(|t| t.0 != x).copied().collect() }
    }

    fn on(&self, x: u32) -> Vec<ShiftOp> {
        self.terms.iter().filter(|t| t.0 == x).map(|t| t.1).collect()
    }

    /// Lean `solveFor`: the form is zero, and this is what it makes `x`.
    fn solved(&self, x: u32) -> Option<Self> {
        (self.on(x)[..] == [ShiftOp::Id]).then(|| self.without(x))
    }

    fn shifted(&self) -> u64 {
        self.terms.iter().filter(|t| t.1 != ShiftOp::Id).count() as u64
    }

    /// The terms in an order that does not depend on how they were written.
    fn sorted(&self) -> Self {
        let mut f = self.norm();
        f.terms.sort_unstable();
        f
    }
}

/// Which bit of a word each bit of a shifted word is.
type Bits = [Option<u8>; 64];

/// The one operation for a selection of bits, remembered (Lean `SlabShiftOp.fit?`).
#[derive(Default)]
struct Ops {
    masked: HashMap<(ShiftOp, u64), Option<Option<ShiftOp>>>,
    after: HashMap<(ShiftOp, ShiftOp), Option<ShiftOp>>,
    plain: HashMap<ShiftOp, ShiftOp>,
}

fn bits_of(op: ShiftOp) -> Bits {
    std::array::from_fn(|i| op.src_bit(i).map(|s| s as u8))
}

fn run_of_ones(v: u64) -> Option<MaskCode> {
    (0..7u8).find_map(|k| {
        let p = 1usize << k;
        let bit = |t: usize| v >> t & 1 == 1;
        let len = (0..p).filter(|t| bit(*t)).count();
        let start = (0..p).find(|t| bit(*t) && !bit((t + p - 1) % p)).unwrap_or(0);
        let m = MaskCode { k, start: start as u8, lenm1: (len.checked_sub(1)? % 64) as u8 };
        (m.bits() == v && start < p && len <= p).then_some(m)
    })
}

fn fit(f: &Bits) -> Option<ShiftOp> {
    let mask = run_of_ones((0..64).filter(|i| f[*i].is_some()).fold(0, |m, i| m | 1 << i))?;
    let first = (0..64).find(|i| f[*i].is_some())?;
    let from = f[first]? as usize;
    (0..64usize).find_map(|ash| {
        let op = ShiftOp::Rsm { rot: ((from + 64 - (first + ash).min(63)) % 64) as u8, ash: ash as u8, mask };
        (bits_of(op) == *f).then_some(op)
    })
}

impl Ops {
    /// Lean `SlabShiftOp.andConst?`: `Some(None)` is the zero term.
    fn masked(&mut self, op: ShiftOp, m: u64) -> Option<Option<ShiftOp>> {
        *self.masked.entry((op, m)).or_insert_with(|| {
            let f: Bits = std::array::from_fn(|i| if m >> i & 1 == 1 { op.src_bit(i).map(|s| s as u8) } else { None });
            if f.iter().all(Option::is_none) { Some(None) } else { fit(&f).map(Some) }
        })
    }

    /// Lean `SlabLin.andConst?`.
    fn and(&mut self, l: &Form, m: u64) -> Option<Form> {
        let mut terms = Vec::new();
        for (i, op) in &l.terms {
            terms.extend(self.masked(*op, m)?.map(|o| (*i, o)));
        }
        Some(Form { k: l.k & m, terms })
    }

    /// Lean `SlabLin.shift?`.
    fn shift(&mut self, op: ShiftOp, l: &Form) -> Option<Form> {
        let one = |i: &ShiftOp| fit(&std::array::from_fn(|b| i.src_bit(op.src_bit(b)?).map(|s| s as u8)));
        let terms = l.terms.iter().map(|(i, o)| Some((*i, (*self.after.entry((op, *o)).or_insert_with(|| one(o)))?))).collect::<Option<_>>()?;
        Some(Form { k: op.apply(l.k), terms })
    }

    /// Lean `plain`.
    fn plain(&mut self, l: &Form) -> Form {
        Form { k: l.k, terms: l.terms.iter().map(|(i, o)| (*i, *self.plain.entry(*o).or_insert_with(|| fit(&bits_of(*o)).unwrap_or(*o)))).collect() }
    }
}

// ---------------------------------------------------------------------------------------------
// Circuits and orders
// ---------------------------------------------------------------------------------------------

/// `(a & b) ^ c = 0`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Row(pub [Form; 3]);

/// `lhs * rhs = lo + 2^64 hi`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Mul(pub [Form; 4]);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    addr_bits: u32,
    tuple: u32,
    /// A public table never changes under renaming. Keep its allocation across search branches.
    /// A witness table instead names the word where the slice begins.
    source: Result<Arc<Vec<u64>>, u32>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Read {
    table: u32,
    addr: Form,
    vals: Vec<Form>,
}

/// An `SLBC` v1 circuit (Lean `SlabCircuit` without blocks).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circuit {
    pub words: u32,
    pub public: Vec<u32>,
    pub rows: Vec<Row>,
    pub muls: Vec<Mul>,
    tables: Vec<Table>,
    reads: Vec<Read>,
}

/// How a row determines a word (Lean `Kind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Row,
    Carry,
    Sum,
}

/// A definition of an order (Lean `Def`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Def {
    Word { kind: Kind, x: u32, row: u32 },
    Mul { row: u32 },
    Div { q: u32, r: u32, n: u32, d: u32 },
    WideDiv { q: u32, r: u32, hi: u32, lo: u32, d: u32 },
    MaskedCarry { x: u32, mask: u32, row: u32, mask_row: u32 },
    LaneAdd { x: u32, row: u32 },
    Read { x: u32, read: u32 },
}

/// Which words are given, each with the place of its value, and how the others follow.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Order {
    pub inputs: Vec<(u32, u32)>,
    pub defs: Vec<Def>,
}

struct In<'a>(&'a [u8]);

impl In<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], HuntError> {
        let (h, t) = self.0.split_first_chunk::<N>().ok_or(HuntError::Malformed("truncated"))?;
        self.0 = t;
        Ok(*h)
    }
    fn u8(&mut self) -> Result<u8, HuntError> {
        Ok(self.take::<1>()?[0])
    }
    fn u32(&mut self) -> Result<u32, HuntError> {
        self.take().map(u32::from_le_bytes)
    }
    fn u64(&mut self) -> Result<u64, HuntError> {
        self.take().map(u64::from_le_bytes)
    }
    /// A count of things of `least` bytes or more.
    fn count(&mut self, least: usize) -> Result<usize, HuntError> {
        let n = self.u32()? as usize;
        if n.checked_mul(least).is_none_or(|b| b > self.0.len()) { Err(HuntError::Malformed("truncated")) } else { Ok(n) }
    }
    fn word(&mut self, words: u32) -> Result<u32, HuntError> {
        Some(self.u32()?).filter(|i| *i < words).ok_or(HuntError::Malformed("a word that is not there"))
    }
    fn form(&mut self, words: u32) -> Result<Form, HuntError> {
        let k = self.u64()?;
        let n = self.count(6)?;
        let terms = (0..n)
            .map(|_| {
                let i = self.word(words)?;
                let [tag, arg] = self.take()?;
                let op = if tag == 0x80 {
                    let [ash, k, start, lenm1] = self.take()?;
                    if arg >= 64 || ash >= 64 || k >= 7 || start >= 64 || lenm1 >= 64 {
                        return Err(HuntError::Malformed("a masked shift out of range"));
                    }
                    ShiftOp::Rsm { rot: arg, ash, mask: MaskCode { k, start, lenm1 } }
                } else {
                    Some(tag).filter(|t| *t < 8).and_then(|t| ShiftOp::decode_lean_tag(t, arg)).ok_or(HuntError::Malformed("an unknown shift"))?
                };
                Ok((i, op))
            })
            .collect::<Result<_, _>>()?;
        Ok(Form { k, terms })
    }
    fn forms<const N: usize>(&mut self, words: u32) -> Result<[Form; N], HuntError> {
        let mut f: [Form; N] = std::array::from_fn(|_| Form::default());
        for f in &mut f {
            *f = self.form(words)?;
        }
        Ok(f)
    }
}

fn put(out: &mut Vec<u8>, xs: &[u32]) {
    xs.iter().for_each(|x| out.extend(x.to_le_bytes()));
}

fn put_form(out: &mut Vec<u8>, f: &Form) {
    out.extend(f.k.to_le_bytes());
    put(out, &[f.terms.len() as u32]);
    for (i, op) in &f.terms {
        put(out, &[*i]);
        match op {
            ShiftOp::Rsm { rot, ash, mask } => out.extend([0x80, *rot, *ash, mask.k, mask.start, mask.lenm1]),
            op => {
                let (tag, arg) = op.encode_lean_tag().expect("every shift that `SLBC` has");
                out.extend([tag, arg]);
            }
        }
    }
}

#[cfg(any(test, feature = "decode-counts"))]
thread_local! {
    pub static CIRCUIT_DECODES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub static ORDER_DECODES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl Circuit {
    pub fn decode(bytes: &[u8]) -> Result<Self, HuntError> {
        #[cfg(any(test, feature = "decode-counts"))]
        CIRCUIT_DECODES.set(CIRCUIT_DECODES.get() + 1);
        let mut r = In(bytes);
        if &r.take()? != b"SLBC" {
            return Err(HuntError::Malformed("not a circuit"));
        }
        if r.u32()? != 1 {
            return Err(HuntError::Unsupported("a circuit with uniform blocks or sum rows"));
        }
        let words = r.u32()?;
        let [public, rows, muls, tables, reads] = [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
        let public = (0..public).map(|_| r.word(words)).collect::<Result<_, _>>()?;
        let rows = (0..rows).map(|_| r.forms(words).map(Row)).collect::<Result<_, _>>()?;
        let muls = (0..muls).map(|_| r.forms(words).map(Mul)).collect::<Result<_, _>>()?;
        let tables: Vec<Table> = (0..tables)
            .map(|_| {
                let (addr_bits, tuple, kind) = (r.u32()?, r.u32()?, r.u8()?);
                let cells = 1usize.checked_shl(addr_bits).and_then(|n| n.checked_mul(tuple as usize)).filter(|_| (1..=32).contains(&addr_bits) && tuple > 0);
                let cells = cells.ok_or(HuntError::Malformed("a table's size"))?;
                let source = match kind {
                    0 if cells.checked_mul(8).is_some_and(|b| b <= r.0.len()) => Ok(Arc::new((0..cells).map(|_| r.u64()).collect::<Result<_, _>>()?)),
                    1 => Err(Some(r.u32()?).filter(|o| (*o as usize).checked_add(cells).is_some_and(|e| e <= words as usize)).ok_or(HuntError::Malformed("a table past the words"))?),
                    _ => return Err(HuntError::Malformed("a table")),
                };
                Ok(Table { addr_bits, tuple, source })
            })
            .collect::<Result<_, _>>()?;
        let reads = (0..reads)
            .map(|_| {
                let (table, vals) = (r.u32()?, r.u32()?);
                if tables.get(table as usize).is_none_or(|t| t.tuple != vals) {
                    return Err(HuntError::Malformed("a read of no table"));
                }
                Ok(Read { table, addr: r.form(words)?, vals: (0..vals).map(|_| r.form(words)).collect::<Result<_, _>>()? })
            })
            .collect::<Result<_, _>>()?;
        if !r.0.is_empty() {
            return Err(HuntError::Malformed("bytes left over"));
        }
        Ok(Circuit { words, public, rows, muls, tables, reads })
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = b"SLBC".to_vec();
        put(&mut out, &[1, self.words]);
        put(&mut out, &[self.public.len(), self.rows.len(), self.muls.len(), self.tables.len(), self.reads.len()].map(|n| n as u32));
        put(&mut out, &self.public);
        self.rows.iter().flat_map(|r| &r.0).chain(self.muls.iter().flat_map(|m| &m.0)).for_each(|f| put_form(&mut out, f));
        for t in &self.tables {
            put(&mut out, &[t.addr_bits, t.tuple]);
            match &t.source {
                Ok(ws) => {
                    out.push(0);
                    ws.iter().for_each(|w| out.extend(w.to_le_bytes()));
                }
                Err(at) => {
                    out.push(1);
                    put(&mut out, &[*at]);
                }
            }
        }
        for r in &self.reads {
            put(&mut out, &[r.table, r.vals.len() as u32]);
            std::iter::once(&r.addr).chain(&r.vals).for_each(|f| put_form(&mut out, f));
        }
        out
    }

    fn forms(&self) -> impl Iterator<Item = &Form> {
        self.rows.iter().flat_map(|r| &r.0).chain(self.muls.iter().flat_map(|m| &m.0)).chain(self.reads.iter().flat_map(|r| std::iter::once(&r.addr).chain(&r.vals)))
    }

    /// The words of the tables that are in the witness.
    fn table_words(&self) -> impl Iterator<Item = u32> + '_ {
        self.tables.iter().filter_map(|t| t.source.as_ref().err().map(|at| *at..at + (t.tuple << t.addr_bits))).flatten()
    }

    /// Compact the substitution result in place. Only witness tables have a word address.
    fn renamed(mut self, words: u32, to: &[Option<u32>]) -> Option<Self> {
        self.words = words;
        let rename = |i: &mut u32| {
            *i = to[*i as usize]?;
            Some(())
        };
        self.public.iter_mut().try_for_each(rename)?;
        for table in &mut self.tables {
            if let Err(at) = &mut table.source {
                rename(at)?;
            }
        }
        let forms = self.rows.iter_mut().flat_map(|r| &mut r.0)
            .chain(self.muls.iter_mut().flat_map(|m| &mut m.0))
            .chain(self.reads.iter_mut().flat_map(|r| std::iter::once(&mut r.addr).chain(&mut r.vals)));
        for (i, _) in forms.flat_map(|f| &mut f.terms) {
            rename(i)?;
        }
        Some(self)
    }

    pub fn cost(&self) -> Cost {
        let shifted = self.rows.iter().flat_map(|r| &r.0).chain(self.muls.iter().flat_map(|m| &m.0)).map(Form::shifted).sum();
        Cost { mul_rows: self.muls.len() as u64, and_rows: self.rows.len() as u64, shifted_terms: shifted, shout_lookups: self.reads.len() as u64 }
    }

    /// What there is to read of the circuit with an order for it (Lean `SkewRatchetBounty.Kernel.nodes`): a node for each linear form and each of its terms, each
    /// read, each input and each definition.
    pub fn nodes(&self, o: &Order) -> u64 {
        let form = |f: &Form| 1 + f.terms.len() as u64;
        let rows: u64 = self.rows.iter().flat_map(|r| &r.0).chain(self.muls.iter().flat_map(|m| &m.0)).map(form).sum();
        let reads: u64 = self.reads.iter().map(|r| 1 + form(&r.addr) + r.vals.iter().map(form).sum::<u64>()).sum();
        rows + reads + (o.inputs.len() + o.defs.len()) as u64
    }
}

impl Order {
    pub fn decode(bytes: &[u8]) -> Result<Self, HuntError> {
        #[cfg(any(test, feature = "decode-counts"))]
        ORDER_DECODES.set(ORDER_DECODES.get() + 1);
        let mut r = In(bytes);
        if &r.take()? != b"SLRN" || r.u32()? != 1 {
            return Err(HuntError::Malformed("not an order"));
        }
        let inputs = (0..r.count(8)?).map(|_| Ok((r.u32()?, r.u32()?))).collect::<Result<_, _>>()?;
        let n = r.count(8)?;
        let defs = (0..n)
            .map(|_| {
                Ok(match r.u32()? {
                    k @ (0 | 2 | 12) => {
                        Def::Word { kind: [Kind::Row, Kind::Carry, Kind::Sum][if k == 12 { 2 } else { k as usize / 2 }], x: r.u32()?, row: r.u32()? }
                    }
                    5 => {
                        let [_, _, row] = [r.u32()?, r.u32()?, r.u32()?];
                        Def::Mul { row }
                    }
                    6 => Def::Div { q: r.u32()?, r: r.u32()?, n: r.u32()?, d: r.u32()? },
                    14 => Def::WideDiv { q: r.u32()?, r: r.u32()?, hi: r.u32()?, lo: r.u32()?, d: r.u32()? },
                    7 => Def::MaskedCarry { x: r.u32()?, mask: r.u32()?, row: r.u32()?, mask_row: r.u32()? },
                    9 => Def::LaneAdd { x: r.u32()?, row: r.u32()? },
                    11 => Def::Read { x: r.u32()?, read: r.u32()? },
                    _ => return Err(HuntError::Unsupported("an order with calls or blocks")),
                })
            })
            .collect::<Result<_, _>>()?;
        if r.0.is_empty() { Ok(Order { inputs, defs }) } else { Err(HuntError::Malformed("bytes left over")) }
    }

    /// Lean `encodeRun`.
    pub fn encode(&self, c: &Circuit) -> Vec<u8> {
        let mut out = b"SLRN".to_vec();
        put(&mut out, &[1, self.inputs.len() as u32]);
        self.inputs.iter().for_each(|(w, v)| put(&mut out, &[*w, *v]));
        put(&mut out, &[self.defs.len() as u32]);
        for d in &self.defs {
            match *d {
                Def::Word { kind, x, row } => put(&mut out, &[[0, 2, 12][kind as usize], x, row]),
                Def::Mul { row } => {
                    let m = c.muls.get(row as usize);
                    let half = |i: usize| m.and_then(|m| m.0[i].bare()).unwrap_or(0);
                    put(&mut out, &[5, half(2), half(3), row]);
                }
                Def::Div { q, r, n, d } => put(&mut out, &[6, q, r, n, d]),
                Def::WideDiv { q, r, hi, lo, d } => put(&mut out, &[14, q, r, hi, lo, d]),
                Def::MaskedCarry { x, mask, row, mask_row } => put(&mut out, &[7, x, mask, row, mask_row]),
                Def::LaneAdd { x, row } => put(&mut out, &[9, x, row]),
                Def::Read { x, read } => put(&mut out, &[11, x, read]),
            }
        }
        out
    }
}

/// What a circuit constrains, by kind (Lean `costOf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Cost {
    pub mul_rows: u64,
    pub and_rows: u64,
    pub shifted_terms: u64,
    pub shout_lookups: u64,
}

/// What each kind counts for (Lean `Weights`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Weights {
    pub mul: u64,
    pub and: u64,
    pub shifted: u64,
    pub shout: u64,
}

impl Default for Weights {
    /// A choice, not a measurement.
    fn default() -> Self {
        Weights { mul: 16, and: 4, shifted: 1, shout: 8 }
    }
}

impl Cost {
    pub fn weigh(&self, w: &Weights) -> u128 {
        [(w.mul, self.mul_rows), (w.and, self.and_rows), (w.shifted, self.shifted_terms), (w.shout, self.shout_lookups)].iter().map(|(a, b)| u128::from(*a) * u128::from(*b)).sum()
    }
}

// ---------------------------------------------------------------------------------------------
// What determines a word
// ---------------------------------------------------------------------------------------------

/// `x + y + cin` by its carries `q` (Lean `carryRow`).
fn carry_row(x: &Form, y: &Form, cin: &Form, q: u32) -> Row {
    let l = Form::doubled(q).xor(cin);
    Row([x.xor(&l), y.xor(&l), Form::word(q).xor(&l)])
}

/// The operands and carry in of a carry row of `q` (Lean `carryStep`, `rowCarries`).
fn carries(q: u32, r: &Row) -> Option<[Form; 3]> {
    let [a, b, c] = &r.0;
    let cin = Form { k: c.k, terms: c.terms.iter().skip(2).copied().collect() };
    let cut = |l: &Form| Form { k: l.k ^ cin.k, terms: l.terms[..l.terms.len().saturating_sub(1 + cin.terms.len())].to_vec() };
    let (x, y) = (cut(a), cut(b));
    let one_bit = (cin.terms.is_empty() && cin.k <= 1) || (cin.k == 0 && matches!(cin.terms[..], [(_, ShiftOp::Srl(63))]));
    (one_bit && carry_row(&x, &y, &cin, q) == *r).then_some([x, y, cin])
}

impl Kind {
    /// The words that `x` follows from by this row, if it does (Lean `Kind.defines`, with `Step.reads`).
    fn defines(self, x: u32, r: &Row) -> Option<Vec<u32>> {
        let [a, b, c] = &r.0;
        let words = |fs: &[Form]| fs.iter().flat_map(|f| f.terms.iter().map(|t| t.0)).filter(|i| *i != x).collect::<Vec<_>>();
        match self {
            Kind::Row => (!a.reads(x) && !b.reads(x) && c.on(x) == [ShiftOp::Id]).then(|| words(&r.0)),
            Kind::Carry => carries(x, r).filter(|p| p.iter().all(|f| !f.reads(x))).map(|p| words(&p)),
            Kind::Sum => {
                let one = [ShiftOp::Sll(1)];
                let both = c.on(x);
                (a.on(x) == one && b.on(x) == one && (both == [ShiftOp::Sll(1), ShiftOp::Id] || both == [ShiftOp::Id, ShiftOp::Sll(1)])).then(|| words(&r.0))
            }
        }
    }
}

const KINDS: [Kind; 3] = [Kind::Row, Kind::Carry, Kind::Sum];

/// The halves of a product whose four forms are words (Lean `mulDefines`): operands, then halves.
fn product(m: &Mul) -> Option<[u32; 4]> {
    let [a, b, lo, hi] = [m.0[0].bare()?, m.0[1].bare()?, m.0[2].bare()?, m.0[3].bare()?];
    (lo != hi && ![a, b].contains(&lo) && ![a, b].contains(&hi)).then_some([a, b, lo, hi])
}

#[path = "bounty_division_rows.rs"]
mod division_rows;

/// Matching `mcarryStep` and `rowMCarries` leaves the two operands before
/// their common last term. The mask is computed later by its own row.
fn masked_carry(x: u32, mask: u32, row: &Row, mask_row: &Row) -> Option<Vec<u32>> {
    let [a, b, c] = &row.0;
    let [dst, bits, m] = &mask_row.0;
    let shift = (mask, ShiftOp::Sll(1));
    if dst.bare() != Some(x) || !bits.terms.is_empty() || m.bare() != Some(mask)
        || c.terms != [(x, ShiftOp::Id), shift] || a.terms.last() != Some(&shift) || b.terms.last() != Some(&shift)
    {
        return None;
    }
    Some(a.terms[..a.terms.len() - 1].iter().chain(&b.terms[..b.terms.len() - 1]).map(|t| t.0).collect())
}

/// The lane-local shifts and the unshifted terms must name the same operands
/// in the order used by Lean's `laddStep`. Only the four low bits may carry in.
fn lane_add(x: u32, row: &Row) -> Option<Vec<u32>> {
    let [a, b, c] = &row.0;
    let (u, v) = (b.terms.first()?.0, a.terms.first()?.0);
    let sh = ShiftOp::sll16(1);
    let id = ShiftOp::Id;
    const MASK: u64 = 0x7fff_7fff_7fff_7fff;
    let k = ((a.k >> 1) & MASK) | ((c.k ^ a.k) & !MASK);
    let cin = c.k ^ a.k ^ k;
    (a.k == sh.apply(k) && b.k == 0 && cin & !0x0001_0001_0001_0001 == 0
        && a.terms == [(v, sh), (x, sh)] && b.terms == [(u, sh), (x, sh)]
        && c.terms == [(v, sh), (u, sh), (x, sh), (v, id), (u, id), (x, id)]).then(|| vec![u, v])
}

#[derive(Clone, Copy)]
struct Division {
    q: u32,
    r: u32,
    hi: Option<u32>,
    lo: u32,
    d: u32,
}

impl Division {
    fn from_def(def: Def) -> Option<Self> {
        match def {
            Def::Div { q, r, n, d } => Some(Self { q, r, hi: None, lo: n, d }),
            Def::WideDiv { q, r, hi, lo, d } => Some(Self { q, r, hi: Some(hi), lo, d }),
            _ => None,
        }
    }

    fn def(self) -> Def {
        let Self { q, r, hi, lo, d } = self;
        match hi {
            Some(hi) => Def::WideDiv { q, r, hi, lo, d },
            None => Def::Div { q, r, n: lo, d },
        }
    }

    fn base(self) -> Option<u32> {
        let b = self.q.checked_sub(if self.hi.is_some() { 1 } else { 2 })?;
        b.checked_add(7)?;
        Some(b)
    }

    fn reads(self) -> impl Iterator<Item = u32> {
        self.hi.into_iter().chain([self.lo, self.d])
    }

    fn valid(self, rows: &HashSet<&Row>, muls: &HashSet<&Mul>) -> bool {
        let Some(b) = self.base() else { return false };
        if self.r != self.q + 1 {
            return false;
        }
        let contains = |rs: &[Row], m: &Mul| muls.contains(m) && rs.iter().all(|r| rows.contains(r));
        if let Some(hi) = self.hi {
            let (rs, m) = division_rows::wide(b, hi, self.lo, self.d);
            contains(&rs, &m)
        } else {
            let (rs, m) = division_rows::narrow(b, self.lo, self.d);
            contains(&rs, &m)
        }
    }
}

/// Lean `Circuit.runOkFast`: every definition is one, reads only what is known by then, and every word is reached.
pub fn run_ok(c: &Circuit, o: &Order) -> bool {
    // A definition produces at most two words. Reject impossible headers before
    // allocating the coverage map for a listing.
    if u64::from(c.words) > o.inputs.len() as u64 + 2 * o.defs.len() as u64 {
        return false;
    }
    let mut known = vec![false; c.words as usize];
    for (w, _) in &o.inputs {
        match known.get_mut(*w as usize) {
            Some(k) => *k = true,
            None => return false,
        }
    }
    let has_div = divisions(o).next().is_some();
    let rows: HashSet<&Row> = if has_div {
        c.rows.iter().collect()
    } else {
        HashSet::new()
    };
    let muls: HashSet<&Mul> = if has_div {
        c.muls.iter().collect()
    } else {
        HashSet::new()
    };
    for d in &o.defs {
        let step = match *d {
            Def::Word { kind, x, row } => c.rows.get(row as usize).and_then(|r| kind.defines(x, r)).map(|r| (r, vec![x])),
            Def::Mul { row } => c.muls.get(row as usize).and_then(product).map(|[a, b, lo, hi]| (vec![a, b], vec![lo, hi])),
            Def::Div { .. } | Def::WideDiv { .. } => Division::from_def(*d)
                .filter(|v| v.valid(&rows, &muls)).map(|v| (v.reads().collect(), vec![v.q, v.r])),
            Def::MaskedCarry { x, mask, row, mask_row } => c.rows.get(row as usize)
                .and_then(|r| masked_carry(x, mask, r, c.rows.get(mask_row as usize)?)).map(|reads| (reads, vec![x])),
            Def::LaneAdd { x, row } => c.rows.get(row as usize).and_then(|r| lane_add(x, r)).map(|reads| (reads, vec![x])),
            Def::Read { x, read } => c
                .reads
                .get(read as usize)
                .filter(|r| r.vals.first().and_then(Form::bare) == Some(x) && c.tables[r.table as usize].source.is_ok())
                .map(|r| (r.addr.terms.iter().map(|t| t.0).collect(), vec![x])),
        };
        let Some((reads, gives)) = step else { return false };
        if reads.iter().chain(&gives).any(|i| *i >= c.words) || !reads.iter().all(|i| known[*i as usize]) {
            return false;
        }
        gives.iter().for_each(|i| known[*i as usize] = true);
    }
    known.iter().all(|k| *k)
}

/// An order of `c` from `inputs`, if there is one of the kinds that [`Def`] has. The divisions are told, since their rows alone do not say who finds the quotient.
fn schedule(c: &Circuit, inputs: &[(u32, u32)], divisions: &[Division]) -> Option<Order> {
    // Each row, product, read and division waits for its words; `readers` says who waits for a word.
    let words_of = |fs: &[Form]| {
        let mut v: Vec<u32> = fs.iter().flat_map(|f| f.terms.iter().map(|t| t.0)).collect();
        v.sort_unstable();
        v.dedup();
        v
    };
    let (r, m, t) = (c.rows.len(), c.rows.len() + c.muls.len(), c.rows.len() + c.muls.len() + c.reads.len());
    let mut items: Vec<Vec<u32>> = c.rows.iter().map(|r| words_of(&r.0)).collect();
    items.extend(c.muls.iter().map(|m| words_of(&m.0[..2])));
    items.extend(c.reads.iter().map(|r| words_of(std::slice::from_ref(&r.addr))));
    // Re-find the two rows after a pass: their indices can both change.
    let masks: HashMap<_, _> = c.rows.iter().enumerate().filter_map(|(i, Row([a, b, z]))| {
        if !b.terms.is_empty() { return None; }
        Some(((a.bare()?, z.bare()?), i))
    }).collect();
    let mut extra = Vec::new();
    for v in divisions {
        extra.push((v.def(), v.reads().collect::<Vec<_>>(), vec![v.q, v.r]));
    }
    for (row, rc) in c.rows.iter().enumerate() {
        let &[(x, ShiftOp::Id), (mask, ShiftOp::Sll(1))] = rc.0[2].terms.as_slice() else { continue };
        let Some(&mr) = masks.get(&(x, mask)) else { continue };
        if let Some(reads) = masked_carry(x, mask, rc, &c.rows[mr]) {
            let def = Def::MaskedCarry { x, mask, row: row as u32, mask_row: mr as u32 };
            extra.push((def, reads, vec![x]));
        }
    }
    items.extend(extra.iter().map(|(_, reads, _)| {
        let mut ws = reads.clone();
        ws.sort_unstable();
        ws.dedup();
        ws
    }));
    let mut readers = vec![Vec::new(); c.words as usize];
    for (j, ws) in items.iter().enumerate() {
        ws.iter().for_each(|w| readers[*w as usize].push(j));
    }
    let mut unknown: Vec<usize> = items.iter().map(Vec::len).collect();
    let mut known = vec![false; c.words as usize];
    let mut fresh: Vec<u32> = Vec::new();
    for (w, _) in inputs {
        if !std::mem::replace(known.get_mut(*w as usize)?, true) {
            fresh.push(*w);
        }
    }
    let mut ready: VecDeque<usize> = (0..items.len()).filter(|j| unknown[*j] == 0 || (*j < r && unknown[*j] == 1)).collect();
    let mut defs = Vec::new();
    loop {
        while let Some(w) = fresh.pop() {
            for j in &readers[w as usize] {
                unknown[*j] -= 1;
                if unknown[*j] == usize::from(*j < r) {
                    ready.push_back(*j);
                }
            }
        }
        let Some(j) = ready.pop_front() else { break };
        let (def, gives) = if j < r {
            let Some(x) = items[j].iter().copied().find(|w| !known[*w as usize]) else { continue };
            let row = j as u32;
            let def = if let Some(kind) = KINDS.into_iter().find(|k| k.defines(x, &c.rows[j]).is_some()) {
                Def::Word { kind, x, row }
            } else if lane_add(x, &c.rows[j]).is_some() {
                Def::LaneAdd { x, row }
            } else {
                continue;
            };
            (def, vec![x])
        } else if j < m {
            let Some([_, _, lo, hi]) = product(&c.muls[j - r]) else { continue };
            (Def::Mul { row: (j - r) as u32 }, vec![lo, hi])
        } else if j < t {
            let rd = &c.reads[j - m];
            let Some(x) = rd.vals[0].bare().filter(|_| c.tables[rd.table as usize].source.is_ok()) else { continue };
            (Def::Read { x, read: (j - m) as u32 }, vec![x])
        } else {
            let (def, _, gives) = &extra[j - t];
            (*def, gives.clone())
        };
        // One that gives nothing new is a check, and one that would give a word again is no definition of the other either.
        if gives.iter().any(|w| known[*w as usize]) {
            continue;
        }
        gives.iter().for_each(|w| known[*w as usize] = true);
        fresh.extend(gives);
        defs.push(def);
    }
    Some(Order { inputs: inputs.to_vec(), defs }).filter(|o| run_ok(c, o))
}

// ---------------------------------------------------------------------------------------------
// The passes
// ---------------------------------------------------------------------------------------------

/// Why a form is zero (Lean `Src`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Src {
    Row(u32),
    MulLo(u32, u32),
    MulHi(u32, u32),
    Read(u32, u32, u32),
    Copy { kind: Kind, x: u32, y: u32, j: u32, k: u32 },
}

/// A step that keeps the statement (Lean `Pass`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pass {
    Subst(Vec<(u32, Src)>),
    Shift { m: Mul, swap: bool },
    Dead { x: u32, kind: Kind, row: Row },
    DeadMul { lo: u32, hi: u32, mul: Mul },
    Fuse { q: u32, x: u32, a: Form, b: Form, k: bool, carries: Row, sum: Row, one: Row },
    Factor { c: Form, a: Form, b: Form, lo1: u32, hi1: u32, lo2: u32, hi2: u32, x: u32, m: Mul, n: Mul, sum: Row, one: Row },
}

type Subst = Vec<Option<Form>>;

/// Only compaction can move or drop words. The search can reuse its input and division
/// indices unchanged after every other pass.
enum Renaming {
    Identity,
    Compact(Vec<Option<u32>>),
}

/// Lean `applyOp?`.
fn apply(op: ShiftOp, e: &Form) -> Option<Form> {
    if op == ShiftOp::Id {
        return Some(e.clone());
    }
    let terms = e.terms.iter().map(|(i, o)| (*o == ShiftOp::Id).then_some((*i, op))).collect::<Option<_>>()?;
    Some(Form { k: op.apply(e.k), terms })
}

/// Lean `substLin`, where `linOk` holds.
fn subst(s: &Subst, l: &Form) -> Option<Form> {
    let mut out = Form { k: l.k, terms: Vec::with_capacity(l.terms.len()) };
    for t in &l.terms {
        match &s[t.0 as usize] {
            Some(e) => {
                let e = apply(t.1, e)?;
                out.k ^= e.k;
                out.terms.extend(e.terms);
            }
            None => out.terms.push(*t),
        }
    }
    Some(out.norm())
}

/// Lean `reduce σ L 8`.
fn reduce(s: &Subst, l: &Form) -> Form {
    let mut l = l.clone();
    for _ in 0..8 {
        if !l.terms.iter().any(|t| s[t.0 as usize].is_some()) {
            break;
        }
        match subst(s, &l) {
            Some(n) => l = n,
            None => break,
        }
    }
    l
}

/// Lean `linPart`.
fn linear(r: &Row) -> Option<Form> {
    let [a, b, c] = &r.0;
    for (k, o) in [(a, b), (b, a)] {
        if k.terms.is_empty() {
            return match k.k {
                0 => Some(c.clone()),
                u64::MAX => Some(o.xor(c)),
                _ => None,
            };
        }
    }
    None
}

impl Ops {
    /// Lean `rowForm`.
    fn row_form(&mut self, r: &Row) -> Option<Form> {
        let [a, b, c] = &r.0;
        linear(r).or_else(|| {
            if b.terms.is_empty() {
                self.and(a, b.k).map(|l| l.xor(c))
            } else if a.terms.is_empty() {
                self.and(b, a.k).map(|l| l.xor(c))
            } else {
                a.same(b).then(|| a.xor(c))
            }
        })
    }

    /// Lean `powForms`: the halves of a product whose left operand is zero or a power of two.
    fn powers(&mut self, l: &Form, r: &Form) -> Option<[Form; 2]> {
        match l.k {
            _ if !l.terms.is_empty() => None,
            0 => Some([Form::default(), Form::default()]),
            1 => Some([r.clone(), Form::default()]),
            k if k.is_power_of_two() => {
                let s = k.trailing_zeros() as u8;
                Some([self.shift(ShiftOp::Sll(s), r)?, self.shift(ShiftOp::Srl(64 - s), r)?])
            }
            _ => None,
        }
    }

    fn powers_of(&mut self, m: &Mul, swap: bool) -> Option<[Form; 2]> {
        if swap { self.powers(&m.0[1], &m.0[0]) } else { self.powers(&m.0[0], &m.0[1]) }
    }

    fn shift_rows(&mut self, m: &Mul, swap: bool) -> Option<[Row; 2]> {
        let [lo, hi] = self.powers_of(m, swap)?;
        let linear = |a: &Form, b: &Form| Row([Form::default(), Form::default(), a.xor(b)]);
        Some([linear(&m.0[2], &lo), linear(&m.0[3], &hi)])
    }

    fn idle_row(&mut self, r: &Row) -> bool {
        self.row_form(r).is_some_and(|l| l.norm().is_zero())
    }

    /// Lean `Src.form`.
    fn form(&mut self, c: &Circuit, s: Src) -> Option<Form> {
        let mul = |j: u32| c.muls.get(j as usize);
        let same = |m: &Mul, n: &Mul| (m.0[0].same(&n.0[0]) && m.0[1].same(&n.0[1])) || (m.0[0].same(&n.0[1]) && m.0[1].same(&n.0[0]));
        match s {
            Src::Row(j) => self.row_form(c.rows.get(j as usize)?),
            Src::MulLo(j, k) | Src::MulHi(j, k) => {
                let (m, n, half) = (mul(j)?, mul(k)?, if matches!(s, Src::MulLo(..)) { 2 } else { 3 });
                same(m, n).then(|| m.0[half].xor(&n.0[half]))
            }
            Src::Read(j, k, i) => {
                let (a, b) = (c.reads.get(j as usize)?, c.reads.get(k as usize)?);
                (a.table == b.table && a.addr.same(&b.addr)).then_some(())?;
                Some(a.vals.get(i as usize)?.xor(b.vals.get(i as usize)?))
            }
            Src::Copy { kind, x, y, j, k } => {
                let (r, t) = (c.rows.get(j as usize)?, c.rows.get(k as usize)?);
                kind.defines(x, r)?;
                let renamed = |f: &Form| Form { k: f.k, terms: f.terms.iter().map(|(i, o)| (if *i == y { x } else { *i }, *o)).collect() };
                (!t.0.iter().any(|f| f.reads(x)) && r.0.iter().zip(&t.0).all(|(a, b)| a.same(&renamed(b)))).then(|| Form::word(x).xor(&Form::word(y)))
            }
        }
    }

    /// The row of `z = x + y + k` (Lean `sumRow`), with its forms simplified.
    fn adder(&mut self, x: &Form, y: &Form, k: bool, z: u32) -> Option<Row> {
        let (x1, y1) = (self.shift(ShiftOp::Sll(1), x)?, self.shift(ShiftOp::Sll(1), y)?);
        let z1 = Form::doubled(z);
        let c = x1.xor(&y1).xor(x).xor(y).xor(&Form { k: u64::from(k), terms: vec![] });
        Some(Row([y1.norm().xor(&z1), x1.norm().xor(&z1), c.norm().xor(&z1).xor(&Form::word(z))]))
    }

    /// Lean `adds`.
    fn adds(&mut self, r: &Row, x: &Form, y: &Form, k: bool, z: u32) -> bool {
        let Some(s) = self.adder(x, y, k, z) else { return false };
        r.0.iter().zip(&s.0).all(|(a, b)| self.plain(a).same(&self.plain(b)))
    }

    /// Lean `Pass.run`, with the word that each old word is now.
    fn run(&mut self, c: &Circuit, p: &Pass) -> Option<(Circuit, Renaming)> {
        // Nothing of `ws` is read by what is left, nor by what a pass leaves alone.
        let unread = |rows: &[Row], muls: &[Mul], ws: &[u32]| {
            let left = Circuit { rows: rows.to_vec(), muls: muls.to_vec(), ..c.clone() };
            !left.forms().any(|f| ws.iter().any(|w| f.reads(*w))) && !c.public.iter().any(|i| ws.contains(i)) && !c.table_words().any(|i| ws.contains(&i))
        };
        let clear = |f: &Form, ws: &[u32]| !ws.iter().any(|w| f.reads(*w));
        match p {
            Pass::Subst(facts) => {
                let mut s: Subst = vec![None; c.words as usize];
                for (x, src) in facts {
                    let e = reduce(&s, &self.form(c, *src)?).norm().solved(*x)?;
                    *s.get_mut(*x as usize)? = Some(e);
                }
                for (x, _) in facts.iter().rev() {
                    if let Some(n) = s[*x as usize].as_ref().and_then(|e| subst(&s, e)) {
                        s[*x as usize] = Some(n);
                    }
                }
                c.table_words().all(|i| s[i as usize].is_none()).then_some(())?;
                let three = |r: &Row| Some(Row([subst(&s, &r.0[0])?, subst(&s, &r.0[1])?, subst(&s, &r.0[2])?]));
                let four = |m: &Mul| Some(Mul([subst(&s, &m.0[0])?, subst(&s, &m.0[1])?, subst(&s, &m.0[2])?, subst(&s, &m.0[3])?]));
                let public = c.public.iter().map(|i| s[*i as usize].as_ref().map_or(Some(*i), Form::bare)).collect::<Option<_>>()?;
                let mut rows = c.rows.iter().map(three).collect::<Option<Vec<_>>>()?;
                let mut muls = c.muls.iter().map(four).collect::<Option<Vec<_>>>()?;
                let read = |r: &Read| Some(Read { table: r.table, addr: subst(&s, &r.addr)?, vals: r.vals.iter().map(|v| subst(&s, v)).collect::<Option<_>>()? });
                let mut reads = c.reads.iter().map(read).collect::<Option<Vec<_>>>()?;
                rows.retain(|r| linear(r).is_none_or(|l| !l.is_zero()) && !self.idle_row(r));
                once(&mut rows);
                once(&mut muls);
                once(&mut reads);
                let left = Circuit { words: c.words, public, rows, muls, tables: c.tables.clone(), reads };
                // Lean `Circuit.compact`: the words that something reads, in order.
                let mut used = vec![false; c.words as usize];
                left.public.iter().copied().chain(left.table_words()).chain(left.forms().flat_map(|f| f.terms.iter().map(|t| t.0))).for_each(|i| used[i as usize] = true);
                if used.iter().all(|u| *u) {
                    return Some((left, Renaming::Identity));
                }
                let mut places = 0..;
                let to: Vec<Option<u32>> = used.iter().map(|u| if *u { places.next() } else { None }).collect();
                let n = places.start;
                Some((left.renamed(n, &to)?, Renaming::Compact(to)))
            }
            Pass::Shift { m, swap } => {
                c.muls.contains(m).then_some(())?;
                let rows = self.shift_rows(m, *swap)?.into_iter().chain(c.rows.iter().cloned()).collect();
                Some((Circuit { rows, muls: c.muls.iter().filter(|n| *n != m).cloned().collect(), ..c.clone() }, Renaming::Identity))
            }
            Pass::Dead { x, kind, row } => {
                let rows: Vec<Row> = c.rows.iter().filter(|r| *r != row).cloned().collect();
                (rows.len() < c.rows.len() && kind.defines(*x, row).is_some() && unread(&rows, &c.muls, &[*x])).then(|| (Circuit { rows, ..c.clone() }, Renaming::Identity))
            }
            Pass::DeadMul { lo, hi, mul } => {
                let muls: Vec<Mul> = c.muls.iter().filter(|m| *m != mul).cloned().collect();
                let ok = muls.len() < c.muls.len() && product(mul).is_some_and(|p| p[2..] == [*lo, *hi]) && unread(&c.rows, &muls, &[*lo, *hi]);
                ok.then(|| (Circuit { muls, ..c.clone() }, Renaming::Identity))
            }
            Pass::Fuse { q, x, a, b, k, carries, sum, one } => {
                let cin = Form { k: u64::from(*k), terms: vec![] };
                let rows: Vec<Row> = std::iter::once(one).chain(c.rows.iter().filter(|r| *r != carries && *r != sum)).cloned().collect();
                let total = a.xor(b).xor(&Form::doubled(*q)).xor(&cin).xor(&Form::word(*x));
                let ok = c.rows.contains(carries)
                    && c.rows.contains(sum)
                    && carries.0.iter().zip(&carry_row(a, b, &cin, *q).0).all(|(f, g)| f.same(g))
                    && self.row_form(sum)?.same(&total)
                    && self.adds(one, a, b, *k, *x)
                    && clear(a, &[*q])
                    && clear(b, &[*q])
                    && x != q
                    && unread(&rows[1..], &c.muls, &[*q]);
                ok.then(|| (Circuit { rows, ..c.clone() }, Renaming::Identity))
            }
            Pass::Factor { c: f, a, b, lo1, hi1, lo2, hi2, x, m, n, sum, one } => {
                let ws = [*lo1, *hi1, *lo2, *hi2];
                let is = |m: &Mul, a: &Form, lo: u32, hi: u32| {
                    ((m.0[0].same(f) && m.0[1].same(a)) || (m.0[0].same(a) && m.0[1].same(f))) && m.0[2].same(&Form::word(lo)) && m.0[3].same(&Form::word(hi))
                };
                let rows: Vec<Row> = std::iter::once(one).chain(c.rows.iter().filter(|r| *r != sum)).cloned().collect();
                let new = Mul([f.clone(), Form::word(*lo1), Form::word(*x), Form::word(*hi1)]);
                let muls: Vec<Mul> = std::iter::once(&new).chain(c.muls.iter().filter(|r| *r != m && *r != n)).cloned().collect();
                let ok = c.muls.contains(m)
                    && c.muls.contains(n)
                    && c.rows.contains(sum)
                    && is(m, a, *lo1, *hi1)
                    && is(n, b, *lo2, *hi2)
                    && self.adds(sum, &Form::word(*lo1), &Form::word(*lo2), false, *x)
                    && self.adds(one, a, b, false, *lo1)
                    && HashSet::from(ws).len() == 4
                    && !ws.contains(x)
                    && [f, a, b].into_iter().all(|f| clear(f, &ws))
                    && unread(&rows[1..], &muls[1..], &ws);
                ok.then(|| (Circuit { rows, muls, ..c.clone() }, Renaming::Identity))
            }
        }
    }
}

/// Lean `once`: each where it is first.
fn once<T: Clone + Eq + std::hash::Hash>(v: &mut Vec<T>) {
    let mut seen = HashSet::new();
    v.retain(|x| seen.insert(x.clone()));
}

// A shift removes *all* copies of its product, so a second shift of that product must fail.
// Every other shift sees the same operands. Each prepends [low, high], reversing the order
// of pairs but not their halves. Word indices stay fixed throughout the run.
fn apply_shifts(ops: &mut Ops, c: &mut Circuit, shifts: &[Pass]) -> Option<()> {
    if shifts.len() > c.muls.len() {
        return None;
    }
    let mut removed = HashMap::with_capacity(shifts.len());
    for pass in shifts {
        let Pass::Shift { m, .. } = pass else { return None };
        if removed.insert(m, false).is_some() {
            return None;
        }
    }
    c.muls.retain(|m| {
        if let Some(found) = removed.get_mut(m) {
            *found = true;
            false
        } else {
            true
        }
    });
    if !removed.values().all(|found| *found) {
        return None;
    }
    let mut rows = Vec::with_capacity(c.rows.len() + shifts.len() * 2);
    for pass in shifts.iter().rev() {
        let Pass::Shift { m, swap } = pass else { return None };
        rows.extend(ops.shift_rows(m, *swap)?);
    }
    rows.append(&mut c.rows);
    c.rows = rows;
    Some(())
}

// A failed run drops the entire private candidate, including any removals already made.
fn apply_passes(
    ops: &mut Ops,
    mut c: Circuit,
    mut ps: &[Pass],
    mut remap: impl FnMut(&[Option<u32>]) -> Option<()>,
) -> Option<Circuit> {
    while let Some((p, rest)) = ps.split_first() {
        if matches!(p, Pass::Shift { .. }) {
            let n = ps.iter().take_while(|p| matches!(p, Pass::Shift { .. })).count();
            apply_shifts(ops, &mut c, &ps[..n])?;
            ps = &ps[n..];
            continue;
        }

        // Dead passes leave word indices unchanged. Remove a run together and
        // restore its references in reverse to check unreadness at each original step.
        let n = ps.iter().take_while(|p| {
            matches!(p, Pass::Dead { .. } | Pass::DeadMul { .. })
        }).count();

        if n < 2 {
            let (next, renaming) = ops.run(&c, p)?;
            if let Renaming::Compact(to) = renaming {
                remap(&to)?;
            }
            c = next;
            ps = rest;
            continue;
        }

        let (batch, tail) = ps.split_at(n);
        let mut rows = HashSet::<&Row>::new();
        let mut muls = HashSet::<&Mul>::new();

        for p in batch {
            match p {
                Pass::Dead { row, .. } => rows.insert(row).then_some(())?,
                Pass::DeadMul { mul, .. } => muls.insert(mul).then_some(())?,
                _ => unreachable!(),
            }
        }

        if !rows.is_subset(&c.rows.iter().collect::<HashSet<_>>())
            || !muls.is_subset(&c.muls.iter().collect::<HashSet<_>>())
        {
            return None;
        }

        c.rows.retain(|r| !rows.contains(r));
        c.muls.retain(|m| !muls.contains(m));

        let mut live: HashSet<u32> = c.forms()
            .flat_map(|f| f.terms.iter().map(|t| t.0))
            .chain(c.public.iter().copied())
            .chain(c.table_words())
            .collect();

        for p in batch.iter().rev() {
            let forms: &[Form] = match p {
                Pass::Dead { x, kind, row } => {
                    if live.contains(x) {
                        return None;
                    }
                    kind.defines(*x, row)?;
                    &row.0
                }
                Pass::DeadMul { lo, hi, mul } => {
                    if live.contains(lo) || live.contains(hi)
                        || product(mul)?[2..] != [*lo, *hi]
                    {
                        return None;
                    }
                    &mul.0
                }
                _ => unreachable!(),
            };
            live.extend(forms.iter()
                .flat_map(|f| f.terms.iter().map(|t| t.0)));
        }
        ps = tail;
    }
    Some(c)
}

/// Lean `replay`.
pub fn replay(c: &Circuit, passes: &[Pass]) -> Option<Circuit> {
    apply_passes(&mut Ops::default(), c.clone(), passes, |_| Some(()))
}

// ---------------------------------------------------------------------------------------------
// The search
// ---------------------------------------------------------------------------------------------

#[derive(Clone)]
struct State {
    c: Circuit,
    order: Order,
}

/// How bold a pass of substitutions is.
#[derive(Clone, Copy)]
struct Bold {
    /// Read a form in more than one place when the rows it saves outweigh its shifts.
    spread: bool,
    /// Put constants into products alone, for the pass after to turn into shifts.
    constants: bool,
}

struct Search<'a> {
    ops: Ops,
    weights: &'a Weights,
    max_steps: u64,
    max_nodes: u64,
}

impl Search<'_> {
    /// Lighter, or as light with fewer words, or with fewer rows.
    fn rank(&self, c: &Circuit) -> (u128, u32, usize) {
        (c.cost().weigh(self.weights), c.words, c.rows.len())
    }

    /// The state after `ps`, if every pass runs and the end has an order from the same inputs.
    fn after(&mut self, s: &State, ps: &[Pass]) -> Option<State> {
        let mut inputs = s.order.inputs.clone();
        let mut divs: Vec<Division> = divisions(&s.order).collect();

        let c = apply_passes(&mut self.ops, s.c.clone(), ps, |to| {
            inputs.retain_mut(|(w, _)| {
                if let Some(next) = to[*w as usize] {
                    *w = next;
                    true
                } else {
                    false
                }
            });
            for v in &mut divs {
                for w in [&mut v.q, &mut v.r, &mut v.lo, &mut v.d].into_iter().chain(v.hi.iter_mut()) {
                    *w = to[*w as usize]?;
                }
            }
            Some(())
        })?;

        let order = schedule(&c, &inputs, &divs)?;
        Some(State { c, order })
    }

    /// The words that stay words: inputs, table words, and those of a division.
    fn fixed(&self, s: &State) -> Vec<bool> {
        let mut fixed = vec![false; s.c.words as usize];
        let divs = divisions(&s.order).flat_map(|v| {
            let b = v.base().expect("validated division");
            (b..=b + 7).chain(v.reads())
        });
        for i in s.order.inputs.iter().map(|p| p.0).chain(s.c.table_words()).chain(divs) {
            if let Some(f) = fixed.get_mut(i as usize) {
                *f = true;
            }
        }
        fixed
    }

    /// Substitutions that pay, each solved under those before it.
    fn facts(&mut self, s: &State, bold: Bold) -> Vec<(u32, Src)> {
        let c = &s.c;
        let n = c.words as usize;
        let mut fixed = self.fixed(s);
        // A copy alone may stand where an order needs a bare word, or a public one.
        let mut copies = vec![false; n];
        c.public.iter().for_each(|i| copies[*i as usize] = true);
        c.muls.iter().flat_map(|m| &m.0).flat_map(|f| &f.terms).for_each(|t| copies[t.0 as usize] = true);
        c.reads.iter().flat_map(|r| &r.vals).flat_map(|f| &f.terms).for_each(|t| copies[t.0 as usize] = true);
        let operand: HashSet<u32> = c.muls.iter().flat_map(|m| m.0[..2].iter().filter_map(Form::bare)).collect();
        let mut under = vec![false; n];
        let (mut plain_uses, mut shifted_uses) = (vec![0u64; n], vec![0u64; n]);
        for (i, op) in c.forms().flat_map(|f| &f.terms) {
            if *op == ShiftOp::Id {
                plain_uses[*i as usize] = plain_uses[*i as usize].saturating_add(1);
            } else {
                under[*i as usize] = true;
                shifted_uses[*i as usize] = shifted_uses[*i as usize].saturating_add(1);
            }
        }
        let mut made: Vec<Option<u32>> = vec![None; c.rows.len()];
        let mut copied: HashMap<(Kind, Row), (u32, u32)> = HashMap::new();
        let mut srcs = Vec::new();
        for d in &s.order.defs {
            if let Def::Word { kind, x, row } = *d {
                made[row as usize] = Some(x);
                // Two rows that say the same of two words, whatever the words are called.
                let blank = |f: &Form| Form { k: f.k, terms: f.terms.iter().map(|(i, o)| (if *i == x { u32::MAX } else { *i }, *o)).collect() }.sorted();
                match copied.entry((kind, Row(c.rows[row as usize].0.each_ref().map(blank)))) {
                    std::collections::hash_map::Entry::Occupied(e) => srcs.push(Src::Copy { kind, x: e.get().0, y: x, j: e.get().1, k: row }),
                    std::collections::hash_map::Entry::Vacant(e) => drop(e.insert((x, row))),
                }
            }
        }
        let mut seen: HashMap<[Form; 2], u32> = HashMap::new();
        for (j, m) in c.muls.iter().enumerate() {
            let j = j as u32;
            let mut key = [m.0[0].sorted(), m.0[1].sorted()];
            key.sort_unstable_by(|a, b| (a.k, &a.terms).cmp(&(b.k, &b.terms)));
            match seen.get(&key) {
                Some(i) => srcs.extend([Src::MulLo(*i, j), Src::MulHi(*i, j)]),
                None => drop(seen.insert(key, j)),
            }
        }
        let mut read: HashMap<(u32, Form), u32> = HashMap::new();
        for (j, r) in c.reads.iter().enumerate() {
            match read.get(&(r.table, r.addr.sorted())) {
                Some(i) => srcs.extend((0..r.vals.len() as u32).map(|v| Src::Read(*i, j as u32, v))),
                None => drop(read.insert((r.table, r.addr.sorted()), j as u32)),
            }
        }
        srcs.extend((0..c.rows.len() as u32).map(Src::Row));

        let mut sub: Subst = vec![None; n];
        let mut out = Vec::new();
        for src in srcs {
            let Some(l) = self.ops.form(c, src) else { continue };
            let row = l.shifted();
            let l = reduce(&sub, &l).norm();
            if l.terms.iter().any(|t| sub[t.0 as usize].is_some()) {
                continue;
            }
            let own = if let Src::Row(j) = src { made[j as usize] } else { None };
            // After normalization an identity term solves its word exactly
            // when no shifted occurrence remains. Score before copying the winner.
            let shifted_words: HashSet<u32> = l.terms.iter()
                .filter(|t| t.1 != ShiftOp::Id)
                .map(|t| t.0)
                .collect();
            let shifts = u128::from(l.shifted());
            let remaining = l.terms.len().saturating_sub(1);
            let bare = remaining == 1 && l.k == 0 && shifts == 0;
            let weight = u128::from(self.weights.shifted);
            let saved = u128::from(self.weights.and)
                + weight * u128::from(row);

            let best = l.terms.iter().filter_map(|&(x, op)| {
                let i = x as usize;
                if op != ShiftOp::Id || fixed[i] || shifted_words.contains(&x) {
                    return None;
                }
                let constant = remaining == 0
                    && (l.k == 0 || l.k.is_power_of_two())
                    && bold.constants
                    && operand.contains(&x)
                    && !c.public.contains(&x);

                if (bold.constants && !constant)
                    || (copies[i] && !bare && !constant)
                    || (under[i] && shifts > 0)
                {
                    return None;
                }

                let grown = u128::from(plain_uses[i].saturating_sub(1))
                    .saturating_mul(shifts)
                    .saturating_add(
                        u128::from(shifted_uses[i])
                            .saturating_mul(remaining.saturating_sub(1) as u128)
                    );
                let expense = weight.saturating_mul(grown);
                // With only products or lookups priced, a copy can still merge
                // two expensive consumers. The whole candidate is priced below.
                if expense > saved || (expense == saved && !bare && !constant) || (!bold.spread && grown > 0) {
                    return None;
                }

                Some((
                    Some(x) != own,
                    std::cmp::Reverse(saved - expense),
                    std::cmp::Reverse(x),
                ))
            }).min();

            let Some((_, _, std::cmp::Reverse(x))) = best else { continue };
            let e = l.without(x);
            // What the form reads is now read where `x` was.
            let i = x as usize;
            for (y, op) in &e.terms {
                let y = *y as usize;
                copies[y] |= copies[i];
                under[y] |= under[i] || *op != ShiftOp::Id;
                if *op == ShiftOp::Id {
                    plain_uses[y] = plain_uses[y].saturating_add(plain_uses[i]);
                    shifted_uses[y] = shifted_uses[y].saturating_add(shifted_uses[i]);
                } else {
                    shifted_uses[y] = shifted_uses[y].saturating_add(plain_uses[i]);
                }
            }
            fixed[i] = true;
            sub[i] = Some(e);
            out.push((x, src));
        }
        out
    }

    /// The rows and products that define what nothing reads, last first.
    fn dead(&self, s: &State) -> Vec<Pass> {
        let c = &s.c;
        let fixed = self.fixed(s);
        let mut uses = vec![0usize; c.words as usize];
        c.forms().flat_map(|f| &f.terms).map(|t| t.0).chain(c.public.iter().copied()).for_each(|i| uses[i as usize] += 1);
        let mut out = Vec::new();
        for d in s.order.defs.iter().rev() {
            let gone: Vec<u32> = match *d {
                Def::Word { kind, x, row } => {
                    let r = &c.rows[row as usize];
                    if fixed[x as usize] || uses[x as usize] != r.0.iter().map(|f| f.on(x).len()).sum::<usize>() {
                        continue;
                    }
                    out.push(Pass::Dead { x, kind, row: r.clone() });
                    r.0.iter().flat_map(|f| f.terms.iter().map(|t| t.0)).collect()
                }
                Def::Mul { row } => {
                    let m = &c.muls[row as usize];
                    let Some([_, _, lo, hi]) = product(m) else { continue };
                    if [lo, hi].iter().any(|x| fixed[*x as usize] || uses[*x as usize] != 1) {
                        continue;
                    }
                    out.push(Pass::DeadMul { lo, hi, mul: m.clone() });
                    m.0.iter().flat_map(|f| f.terms.iter().map(|t| t.0)).collect()
                }
                _ => continue,
            };
            gone.iter().for_each(|i| uses[*i as usize] -= 1);
        }
        // They are named by what they are, so the places of the others do not matter.
        out
    }

    /// Every carry row whose carries only its sum reads.
    fn fuse(&mut self, s: &State) -> Vec<Pass> {
        let (c, fixed) = (&s.c, self.fixed(s));
        let mut at: HashMap<u32, Vec<usize>> = HashMap::new();
        for (j, r) in c.rows.iter().enumerate() {
            let ws: HashSet<u32> = r.0.iter().flat_map(|f| f.terms.iter().map(|t| t.0)).collect();
            ws.into_iter().for_each(|w| at.entry(w).or_default().push(j));
        }
        let elsewhere: HashSet<u32> =
            c.muls.iter().flat_map(|m| &m.0).chain(c.reads.iter().flat_map(|r| std::iter::once(&r.addr).chain(&r.vals))).flat_map(|f| f.terms.iter().map(|t| t.0)).chain(c.public.iter().copied()).collect();
        let mut used = HashSet::new();
        let mut out = Vec::new();
        for d in &s.order.defs {
            let Def::Word { kind: Kind::Carry, x: q, row: j } = *d else { continue };
            let j = j as usize;
            let Some([a, b, cin]) = carries(q, &c.rows[j]).filter(|p| p[2].terms.is_empty() && !p[0].reads(q) && !p[1].reads(q)) else { continue };
            let [k1, k2] = at[&q][..] else { continue };
            let js = if k1 == j { k2 } else { k1 };
            if fixed[q as usize] || elsewhere.contains(&q) || used.contains(&js) || used.contains(&j) {
                continue;
            }
            let Some(l) = self.ops.row_form(&c.rows[js]) else { continue };
            let rest = l.xor(&a).xor(&b).xor(&Form::doubled(q)).xor(&cin).norm();
            let Some(x) = rest.bare().filter(|x| !a.reads(*x) && !b.reads(*x)) else { continue };
            let Some(one) = self.ops.adder(&a, &b, cin.k == 1, x) else { continue };
            used.extend([j, js]);
            out.push(Pass::Fuse { q, x, a, b, k: cin.k == 1, carries: c.rows[j].clone(), sum: c.rows[js].clone(), one });
        }
        out
    }

    /// The first two products of one factor whose low halves are only added.
    fn factor(&mut self, s: &State) -> Option<Pass> {
        let c = &s.c;
        let mut uses: HashMap<u32, usize> = HashMap::new();
        c.forms().flat_map(|f| &f.terms).map(|t| t.0).chain(c.public.iter().copied()).for_each(|i| *uses.entry(i).or_default() += 1);
        let makes: HashMap<u32, usize> = c.muls.iter().enumerate().filter_map(|(j, m)| Some((product(m)?[2], j))).collect();
        for d in &s.order.defs {
            let Def::Word { kind: Kind::Sum, x, row } = *d else { continue };
            let sum = &c.rows[row as usize];
            let ws: Vec<u32> = sum.0.iter().flat_map(|f| f.terms.iter().map(|t| t.0)).filter(|w| *w != x).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
            let [u, v] = ws[..] else { continue };
            // The two sides of the AND row identify the ordered slots of
            // sumRow. Their order need not follow allocation or scheduling.
            let (l1, l2) = if self.ops.adds(sum, &Form::word(u), &Form::word(v), false, x) {
                (u, v)
            } else if self.ops.adds(sum, &Form::word(v), &Form::word(u), false, x) {
                (v, u)
            } else {
                continue;
            };
            let (Some(i), Some(j)) = (makes.get(&l1), makes.get(&l2)) else { continue };
            let (m, n) = (&c.muls[*i], &c.muls[*j]);
            let (Some(p), Some(q)) = (product(m), product(n)) else { continue };
            let in_sum = |w: u32| sum.0.iter().map(|f| f.on(w).len()).sum::<usize>();
            if i == j || uses[&p[3]] != 1 || uses[&q[3]] != 1 || uses[&l1] != 1 + in_sum(l1) || uses[&l2] != 1 + in_sum(l2) {
                continue;
            }
            for (f, a, b) in [(p[0], p[1], [q[0], q[1]]), (p[1], p[0], [q[0], q[1]])] {
                let Some(b) = (if b[0] == f { Some(b[1]) } else if b[1] == f { Some(b[0]) } else { None }) else { continue };
                let (a, b) = (Form::word(a), Form::word(b));
                let Some(one) = self.ops.adder(&a, &b, false, l1) else { continue };
                let pass = Pass::Factor { c: Form::word(f), a, b, lo1: l1, hi1: p[3], lo2: l2, hi2: q[3], x, m: m.clone(), n: n.clone(), sum: sum.clone(), one };
                if self.ops.run(c, &pass).is_some() {
                    return Some(pass);
                }
            }
        }
        None
    }

    /// One round: the first thing that makes the circuit better.
    fn round(&mut self, s: &State) -> Option<(Vec<Pass>, State)> {
        let now = self.rank(&s.c);
        let mut tries: Vec<Vec<Pass>> = Vec::new();
        let mut dead = self.dead(s);
        dead.push(Pass::Subst(vec![]));
        tries.push(dead);
        for bold in [Bold { spread: true, constants: true }, Bold { spread: true, constants: false }, Bold { spread: false, constants: false }] {
            let first = Pass::Subst(self.facts(s, bold));
            if bold.constants {
                // There is an order again when those products are shifts.
                if let Some((c, _)) = self.ops.run(&s.c, &first) {
                    let shifts: Vec<Pass> =
                        c.muls.iter().filter_map(|m| [false, true].into_iter().find(|s| self.ops.powers_of(m, *s).is_some()).map(|swap| Pass::Shift { m: m.clone(), swap })).collect();
                    if !shifts.is_empty() {
                        tries.push(std::iter::once(first).chain(shifts).collect());
                    }
                }
            } else {
                tries.push(vec![first]);
            }
        }
        if let Some(p) = self.factor(s) {
            tries.push(vec![p, Pass::Subst(vec![])]);
        }
        for ps in tries {
            if let Some(n) = self.after(s, &ps)
                && self.rank(&n.c) < now && self.fits(&n)
            {
                return Some((ps, n));
            }
        }

        // The single-row adder may cost more shifted terms than the carry
        // and sum together. Keep it as an intermediate when it exposes a
        // common factor. Only the final kernel has to beat the incumbent.
        let mut ps = self.fuse(s);
        if ps.is_empty() {
            return None;
        }
        ps.push(Pass::Subst(vec![]));
        let fused = self.after(s, &ps)?;
        if self.rank(&fused.c) < now && self.fits(&fused) {
            return Some((ps, fused));
        }
        let last = [self.factor(&fused)?, Pass::Subst(vec![])];
        let n = self.after(&fused, &last)?;
        if self.rank(&n.c) >= now || !self.fits(&n) {
            return None;
        }
        ps.extend(last);
        Some((ps, n))
    }

    fn fits(&self, s: &State) -> bool {
        s.order.defs.len() as u64 <= self.max_steps
            && (self.max_nodes == u64::MAX || s.c.nodes(&s.order) <= self.max_nodes)
    }
}

fn divisions(o: &Order) -> impl Iterator<Item = Division> + '_ {
    o.defs.iter().copied().filter_map(Division::from_def)
}

/// A lighter circuit for the same statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Upgrade {
    pub slbc: Vec<u8>,
    pub slrn: Vec<u8>,
    /// Why the statement is the same.
    pub passes: Vec<Pass>,
    pub before: Cost,
    pub after: Cost,
    /// Words that a prover commits.
    pub words: [u32; 2],
}

/// Search for a circuit that weighs less than `slbc`, with an order from the same inputs. `None` when the search finds none.
pub fn supercompile_slbc_slrn(slbc: &[u8], slrn: &[u8], weights: &Weights) -> Result<Option<Upgrade>, HuntError> {
    search(slbc, slrn, weights, None)
}

/// Search within a kernel contract's budgets. An improvement may not use
/// more definitions than the incumbent, even when the terms allow more.
/// The unrestricted file optimizer can, for example, split one multiplication
/// into two individually scheduled shifts.
pub fn supercompile_for_bounty(
    slbc: &[u8], slrn: &[u8], weights: &Weights, given: usize, max_steps: u64, max_nodes: u64,
) -> Result<Option<Upgrade>, HuntError> {
    search(slbc, slrn, weights, Some((given, max_steps, max_nodes)))
}

fn search(slbc: &[u8], slrn: &[u8], weights: &Weights, limits: Option<(usize, u64, u64)>) -> Result<Option<Upgrade>, HuntError> {
    let old = Circuit::decode(slbc)?;
    let order = Order::decode(slrn)?;
    if !run_ok(&old, &order) {
        return Err(HuntError::Order);
    }
    let (max_steps, max_nodes) = if let Some((given, steps, nodes)) = limits {
        if !order.inputs.iter().all(|(w, at)| (*at as usize) < given && old.public.get(*at as usize) == Some(w)) {
            return Err(HuntError::Refused("an input that is not of the prompt"));
        }
        (steps.min(order.defs.len() as u64), nodes)
    } else {
        (u64::MAX, u64::MAX)
    };
    let mut search = Search { ops: Ops::default(), weights, max_steps, max_nodes };
    let mut s = State { c: old.clone(), order };
    let mut passes = Vec::new();
    for _ in 0..MOST_ROUNDS {
        let Some((ps, next)) = search.round(&s) else { break };
        passes.extend(ps);
        s = next;
    }
    let (before, after) = (old.cost(), s.c.cost());
    if after.weigh(weights) >= before.weigh(weights) {
        return Ok(None);
    }
    let up = Upgrade { slbc: s.c.encode(), slrn: s.order.encode(&s.c), passes, before, after, words: [old.words, s.c.words] };
    Ok(Some(up))
}

// ---------------------------------------------------------------------------------------------
// The certificate and the offer
// ---------------------------------------------------------------------------------------------

const CERT: &[u8; 8] = b"SLPASS01";

fn digest(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("solana-squared.brain-upgrade/v1");
    for p in parts {
        h.update(&(p.len() as u64).to_le_bytes()).update(p);
    }
    *h.finalize().as_bytes()
}

/// `u32` count, then each pass: its tag and its parts, forms as in `SLBC` (Lean `Dsig.Compiler.SlabSupercompileCodec`).
pub fn encode_passes(ps: &[Pass]) -> Vec<u8> {
    let mut out = Vec::new();
    put(&mut out, &[ps.len() as u32]);
    for p in ps {
        match p {
            Pass::Subst(fs) => {
                put(&mut out, &[0, fs.len() as u32]);
                for (x, s) in fs {
                    put(&mut out, &[*x]);
                    match *s {
                        Src::Row(j) => put(&mut out, &[0, j]),
                        Src::MulLo(j, k) => put(&mut out, &[1, j, k]),
                        Src::MulHi(j, k) => put(&mut out, &[2, j, k]),
                        Src::Read(j, k, i) => put(&mut out, &[5, j, k, i]),
                        Src::Copy { kind, x, y, j, k } => put(&mut out, &[6, kind as u32, x, y, j, k]),
                    }
                }
            }
            Pass::Shift { m, swap } => {
                put(&mut out, &[5]);
                m.0.iter().for_each(|f| put_form(&mut out, f));
                put(&mut out, &[u32::from(*swap)]);
            }
            Pass::Dead { x, kind, row } => {
                put(&mut out, &[1, *x, *kind as u32]);
                row.0.iter().for_each(|f| put_form(&mut out, f));
            }
            Pass::DeadMul { lo, hi, mul } => {
                put(&mut out, &[2, *lo, *hi]);
                mul.0.iter().for_each(|f| put_form(&mut out, f));
            }
            Pass::Fuse { q, x, a, b, k, carries, sum, one } => {
                put(&mut out, &[3, *q, *x, u32::from(*k)]);
                [a, b].into_iter().chain(&carries.0).chain(&sum.0).chain(&one.0).for_each(|f| put_form(&mut out, f));
            }
            Pass::Factor { c, a, b, lo1, hi1, lo2, hi2, x, m, n, sum, one } => {
                put(&mut out, &[4, *lo1, *hi1, *lo2, *hi2, *x]);
                [c, a, b].into_iter().chain(&m.0).chain(&n.0).chain(&sum.0).chain(&one.0).for_each(|f| put_form(&mut out, f));
            }
        }
    }
    out
}

pub fn decode_passes(bytes: &[u8]) -> Result<Vec<Pass>, HuntError> {
    const ANY: u32 = u32::MAX;
    let mut r = In(bytes);
    let kind = |r: &mut In<'_>| KINDS.get(r.u32()? as usize).copied().ok_or(HuntError::Malformed("a kind"));
    let flag = |r: &mut In<'_>| match r.u32()? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(HuntError::Malformed("a flag")),
    };
    let n = r.count(8)?;
    let ps = (0..n)
        .map(|_| {
            Ok(match r.u32()? {
                0 => {
                    let n = r.count(12)?;
                    let fact = |r: &mut In<'_>| {
                        let x = r.u32()?;
                        let s = match r.u32()? {
                            0 => Src::Row(r.u32()?),
                            1 => Src::MulLo(r.u32()?, r.u32()?),
                            2 => Src::MulHi(r.u32()?, r.u32()?),
                            5 => Src::Read(r.u32()?, r.u32()?, r.u32()?),
                            6 => Src::Copy { kind: kind(r)?, x: r.u32()?, y: r.u32()?, j: r.u32()?, k: r.u32()? },
                            _ => return Err(HuntError::Malformed("a fact")),
                        };
                        Ok((x, s))
                    };
                    Pass::Subst((0..n).map(|_| fact(&mut r)).collect::<Result<_, _>>()?)
                }
                5 => Pass::Shift { m: Mul(r.forms(ANY)?), swap: flag(&mut r)? },
                1 => Pass::Dead { x: r.u32()?, kind: kind(&mut r)?, row: Row(r.forms(ANY)?) },
                2 => Pass::DeadMul { lo: r.u32()?, hi: r.u32()?, mul: Mul(r.forms(ANY)?) },
                3 => {
                    let (q, x, k) = (r.u32()?, r.u32()?, flag(&mut r)?);
                    Pass::Fuse { q, x, k, a: r.form(ANY)?, b: r.form(ANY)?, carries: Row(r.forms(ANY)?), sum: Row(r.forms(ANY)?), one: Row(r.forms(ANY)?) }
                }
                4 => {
                    let [lo1, hi1, lo2, hi2, x] = [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
                    let [c, a, b] = r.forms(ANY)?;
                    Pass::Factor { c, a, b, lo1, hi1, lo2, hi2, x, m: Mul(r.forms(ANY)?), n: Mul(r.forms(ANY)?), sum: Row(r.forms(ANY)?), one: Row(r.forms(ANY)?) }
                }
                _ => return Err(HuntError::Malformed("a pass")),
            })
        })
        .collect::<Result<_, _>>()?;
    if r.0.is_empty() { Ok(ps) } else { Err(HuntError::Malformed("bytes left over")) }
}

impl Upgrade {
    /// The statement, with the finder in it, and its reason.
    pub fn certificate(&self, old_slbc: &[u8], old_slrn: &[u8], finder: &[u8; 32]) -> Vec<u8> {
        let mut out = CERT.to_vec();
        out.extend(finder);
        out.extend(digest(&[old_slbc, old_slrn]));
        out.extend(digest(&[&self.slbc, &self.slrn]));
        out.extend(encode_passes(&self.passes));
        out
    }
}

// Shared with ledger bounty checks and the sealed wallet deferral.
/// One move borrows its current kernel. A leg can check the prior commitment
/// before replaying the certificate, then reuse exactly that circuit for replay.
pub struct KernelInput<'a> {
    slbc: &'a [u8],
    slrn: &'a [u8],
    parsed: std::cell::OnceCell<Result<(Circuit, Cost), HuntError>>,
}

impl<'a> KernelInput<'a> {
    pub fn new(slbc: &'a [u8], slrn: &'a [u8]) -> Self {
        Self { slbc, slrn, parsed: std::cell::OnceCell::new() }
    }

    fn read(&self) -> Result<&(Circuit, Cost), HuntError> {
        self.parsed.get_or_init(|| {
            let circuit = Circuit::decode(self.slbc)?;
            let cost = circuit.cost();
            Ok((circuit, cost))
        }).as_ref().map_err(Clone::clone)
    }

    pub fn weight(&self, weights: &Weights) -> Result<u128, String> {
        Ok(self.read().map_err(|e| format!("the kernel in force: {e:?}"))?.1.weigh(weights))
    }
}

pub struct Measurements {
    pub weights: [u128; 2],
    pub definitions: [usize; 2],
    pub new_nodes: u64,
}

/// What a receiver asks of an offer: that it is of these two circuits and this finder, that its passes lead from one to the other, that the new one runs from the
/// inputs of the old and that it weighs less. The weights before and after. Every bounty says how many of the public words are the prompt's (`given`): each input must be one of those, and take the
/// value at its own place (Lean `Brain.runs`), so a submitter can never omit `given` or mark output wires as fake inputs with `defs: []`.
pub fn check(old: (&[u8], &[u8]), new: (&[u8], &[u8]), certificate: &[u8], finder: &[u8; 32], weights: &Weights, given: usize) -> Result<[u128; 2], HuntError> {
    Ok(check_measured(&KernelInput::new(old.0, old.1), new, certificate, finder, weights, given)?.weights)
}

pub fn check_measured(old: &KernelInput<'_>, new: (&[u8], &[u8]), certificate: &[u8], finder: &[u8; 32], weights: &Weights, given: usize) -> Result<Measurements, HuntError> {
    let mut r = In(certificate);
    if &r.take()? != CERT {
        return Err(HuntError::Malformed("not a certificate"));
    }
    if r.take()? != *finder {
        return Err(HuntError::Refused("it names another finder"));
    }
    if r.take()? != digest(&[old.slbc, old.slrn]) || r.take()? != digest(&[new.0, new.1]) {
        return Err(HuntError::Refused("it is of other circuits"));
    }
    let (a, cost) = old.read()?;
    let b = Circuit::decode(new.0)?;
    if replay(a, &decode_passes(r.0)?).as_ref() != Some(&b) {
        return Err(HuntError::Refused("its passes do not lead there"));
    }
    let (was, is) = (Order::decode(old.slrn)?, Order::decode(new.1)?);
    let values: HashSet<u32> = was.inputs.iter().map(|p| p.1).collect();
    if !run_ok(&b, &is) || !is.inputs.iter().all(|p| values.contains(&p.1)) {
        return Err(HuntError::Order);
    }
    if !is.inputs.iter().all(|(w, at)| (*at as usize) < given && b.public.get(*at as usize) == Some(w)) {
        return Err(HuntError::Refused("an input that is not of the prompt"));
    }
    let w = [cost.weigh(weights), b.cost().weigh(weights)];
    if w[1] >= w[0] || b.words > a.words {
        return Err(HuntError::Refused("it is no cheaper"));
    }
    Ok(Measurements { weights: w, definitions: [was.defs.len(), is.defs.len()], new_nodes: b.nodes(&is) })
}

/// The place in the committee's schedule that an envelope is for.
pub struct Ticket<'a> {
    pub setup: &'a Setup,
    pub epoch: u64,
    pub slab: u32,
    pub index: u32,
    pub threshold: usize,
    /// What the committee published for this ticket ([`super::slot_encrypt::verify_all_ticket_columns`]).
    pub keys: &'a [Vector],
    pub token: Option<PreFetchedTicket>,
}

impl Ticket<'_> {
    /// Shared transport for a word-circuit offer and a wallet deferral. Each
    /// caller serializes its own typed statement before sealing.
    pub fn seal(self, message: &[u8], seed: &[u8; GGM_TAPE_BYTES]) -> Result<SingleUseTicketEnvelope, HuntError> {
        seal_single_use_ticket(self.setup, self.epoch, self.slab, self.index, self.threshold, self.keys, self.token, message, seed)
            .map(|r| r.0).map_err(HuntError::Seal)
    }
}

/// The offer, sealed until the ledger has fixed its place. The seed has to be fresh.
pub fn seal(up: &Upgrade, old: (&[u8], &[u8]), bounty: [u8; 32], finder: [u8; 32], weights: &Weights, t: Ticket<'_>, seed: &[u8; GGM_TAPE_BYTES]) -> Result<SingleUseTicketEnvelope, HuntError> {
    let payload = SealedPayload::ZoleanSupercompilerBounty {
        bounty_account: bounty,
        submitter_owner: finder,
        claimed_wcet_cycles: u64::try_from(up.after.weigh(weights)).unwrap_or(u64::MAX),
        slbc_bytes: up.slbc.clone(),
        slrn_bytes: up.slrn.clone(),
        ratchet_cert_bytes: up.certificate(old.0, old.1, &finder),
    };
    t.seal(&payload.to_bytes(), seed)
}

#[cfg(test)]
#[path = "bounty_hunter_tests.rs"]
mod tests;
