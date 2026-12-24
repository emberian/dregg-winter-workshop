//! `ArxCo`'s receiver: `Dsig.Verifier.ArxC.receive` on unboxed field elements.
//!
//! The messages, draws, products and checks are the Lean definition's, in its order. The key's two
//! functions of the challenges, the constant (`ArxC.keyCst`) and the sub-slots' weights
//! (`ArxC.keyW`), are the same field elements found with fewer products:
//!
//! * Lean lays out every register's bits over the slot `eq(rho, .)` and takes up to four inner
//!   products of `w` bits a constraint. Here a register is known by the two values
//!   `l_j(r) = sum_b base_j[b] r[b]` its constraints read (`base_j` the bit weights of the rows'
//!   parity `j`). `l_j` is linear, so a sum's, an AND-XOR's or a copy's value is the sum of its
//!   operands', and only an op that moves bits (a rotation or shift, a mask) needs its bits laid out
//!   and one inner product.
//! * A slot word lies in one place of a table `eq(rho, .)` that is a product of a table over the
//!   word's bits and one over the words, so `l_j` of a slot word is one product.
use std::borrow::Cow;

use dsig_binfield::ext::{dot, dot2_shared_lhs, mul_add_slice, scale_slice};
use dsig_binfield::poly::{WordBitMap, eq_table};
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::field::Field as _;
use dsig_field::par;

use super::{clog, eq_points};
use crate::hidden::Algebra;
use crate::intmul_lean::Arena;
use crate::skip;

/// Ops of a run of [`Program::weight`].
const RUN: usize = 512;

const ZERO: BinExt = BinExt::ZERO;
const ONE: BinExt = BinExt::ONE;

/// A term of a `lin` op: its register, and the shift that moves its bits.
#[derive(Clone, Copy, Debug)]
struct Term {
    reg: usize,
    shift: Shift,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shift {
    Id,
    Rotr(usize),
    Shr(usize),
    Shl(usize),
}

impl Shift {
    /// The shift of a term's code word (`ArxC`'s tags `0 .. 3`, amounts below `w`).
    fn new(code: u64) -> Self {
        let k = (code & 255) as usize;
        match (code >> 8, k) {
            (_, 0) => Self::Id,
            (1, k) => Self::Rotr(k),
            (2, k) => Self::Shr(k),
            (_, k) => Self::Shl(k),
        }
    }

    /// `x` of `w` bits under the shift (`ArxC.shApply`).
    fn apply(self, x: u64, w: usize, mask: u64) -> u64 {
        match self {
            Self::Id => x,
            Self::Rotr(k) => (x >> k | x << (w - k)) & mask,
            Self::Shr(k) => x >> k,
            Self::Shl(k) => (x << k) & mask,
        }
    }

    /// Add the bits `x` under the shift to `out`.
    fn add(self, x: &[BinExt], out: &mut [BinExt]) {
        let w = out.len();
        match self {
            Self::Id => add(x, out),
            Self::Rotr(k) => {
                add(&x[k..], &mut out[..w - k]);
                add(&x[..k], &mut out[w - k..]);
            }
            Self::Shr(k) => add(&x[k..], &mut out[..w - k]),
            Self::Shl(k) => add(&x[..w - k], &mut out[k..]),
        }
    }
}

fn add(x: &[BinExt], out: &mut [BinExt]) {
    out.iter_mut().zip(x).for_each(|(o, &x)| *o ^= x);
}

/// An op, its registers by index and its advice word's index where it has one.
#[derive(Clone, Copy, Debug)]
enum Op {
    /// `Add`, `Sub` (`diff`): `x + y + (c << 1)` up to constants.
    Sum { x: usize, y: usize, a: usize, diff: bool },
    AddC { x: usize, c: u64, a: usize },
    /// The terms `first .. first + count`.
    Lin { first: usize, count: usize },
    AndX { x: usize, y: usize, z: usize, a: usize },
    /// `Mul`, `MulHi`: the advice word, with no constraint here.
    Mul { a: usize },
    Copy { x: usize, a: usize },
    Ltu { x: usize, y: usize, a: usize },
    AndC { x: usize, c: u64 },
    Sar { x: usize, k: usize },
}

/// The statement's words, zeros past the end where its counts name more; `None` where that is too
/// many to lay out.
fn full(words: &[u64]) -> Option<Cow<'_, [u64]>> {
    let count = |i: usize| words.get(i).copied().filter(|&x| x < 1 << 24);
    let [n, ops, outs, parts, terms] = [count(1)?, count(2)?, count(3)?, count(4)?, count(9)?];
    let len = (10 + parts + 5 * ops + outs + n + 2 * terms) as usize;
    if len <= words.len() {
        return Some(Cow::Borrowed(words));
    }
    (len < 1 << 24).then(|| {
        let mut out = words.to_vec();
        out.resize(len, 0);
        Cow::Owned(out)
    })
}

/// The program and the parts' shape, read from a statement's words (`ArxC`'s module doc).
struct Program<'a> {
    w: usize,
    inputs: usize,
    advice: usize,
    sa: usize,
    /// Sub-slot B's variables when the slot is split.
    sb: Option<usize>,
    kv: usize,
    /// `log2` of each part's instances.
    parts: Vec<usize>,
    ops: Vec<Op>,
    terms: Vec<Term>,
    outputs: &'a [u64],
    /// Every register's word on a zero slot.
    zeros: &'a [u64],
    /// By register, whether a constraint of parity `j` reads `l_j`, and whether its bits are read.
    reads: Vec<Reads>,
}

#[derive(Clone, Copy, Default)]
struct Reads {
    values: [bool; 2],
    bits: bool,
    /// The last op that reads the bits.
    last: usize,
}

impl Reads {
    /// Op `o` reads the register's bits.
    fn read_by(&mut self, o: usize) {
        self.bits = true;
        self.last = self.last.max(o);
    }
}

impl Op {
    /// The op's advice word, where it has one.
    fn advice(&self) -> Option<usize> {
        match *self {
            Op::Sum { a, .. } | Op::AddC { a, .. } | Op::AndX { a, .. } | Op::Mul { a } | Op::Copy { a, .. } | Op::Ltu { a, .. } => Some(a),
            Op::Lin { .. } | Op::AndC { .. } | Op::Sar { .. } => None,
        }
    }
}

impl<'a> Program<'a> {
    /// The program of the statement `words`, all of them there ([`full`]); `None` when `ArxC.wordsOk`
    /// refuses them.
    fn new(words: &'a [u64]) -> Option<Self> {
        let [w, n, ops, outs, m, advice, sa, sb, kv, terms] = *words.first_chunk::<10>()?;
        let small = |x: u64| x < 1 << 24;
        if !(w == 32 || w == 64) || ![n, ops, outs, terms].into_iter().all(small) || !(1..=64).contains(&m) || sa > 40 {
            return None;
        }
        let half = u64::from(w == 32);
        let [n, count, outs, m, terms] = [n, ops, outs, m, terms].map(|x| x as usize);
        let mut rest = words.get(10..)?;
        let mut next = |len: usize| -> Option<&'a [u64]> {
            let (a, b) = rest.split_at_checked(len)?;
            rest = b;
            Some(a)
        };
        let (parts, ops, outputs, zeros, terms) = (next(m)?, next(4 * count)?, next(outs)?, next(n + count)?, next(2 * terms)?);
        let mask = if w == 64 { u64::MAX } else { (1 << w) - 1 };
        let width = w as usize;
        if !zeros[..n].iter().all(|&z| z == 0) {
            return None;
        }
        // A shift by zero is `Id` for tag 0 only in the statement's encoding; every amount below
        // `w` moves the bits as the tag says.
        let ok = |t: &[u64]| {
            let (k, tag) = (t[1] & 255, t[1] >> 8);
            tag <= 3 && if tag == 0 { k == 0 } else { k < w }
        };
        let decoded: Vec<Term> = terms.chunks(2).map(|t| Term { reg: t[0].min(1 << 32) as usize, shift: Shift::new(t[1]) }).collect();
        let mut out = Vec::with_capacity(count);
        let (mut a, mut has_mul) = (0, false);
        for (o, rec) in ops.chunks(4).enumerate() {
            let reg = |r: u64| (r < (n + o) as u64).then_some(r as usize);
            let word = |c: u64| (c & mask == c).then_some(c);
            let here = a;
            a += 1;
            let (op, zero) = match rec[0] {
                0 | 7 => {
                    let (x, y, diff) = (reg(rec[1])?, reg(rec[2])?, rec[0] == 7);
                    let z = zeros[x] ^ zeros[y];
                    (Op::Sum { x, y, a: here, diff }, if diff { z ^ mask ^ 1 } else { z })
                }
                1 => {
                    let (x, c) = (reg(rec[1])?, word(rec[2])?);
                    (Op::AddC { x, c, a: here }, zeros[x] ^ c)
                }
                2 => {
                    a = here;
                    let (first, count) = (rec[2], rec[3]);
                    let c = word(rec[1])?;
                    let end = first.checked_add(count).filter(|&e| e <= decoded.len() as u64)?;
                    let (first, end) = (first as usize, end as usize);
                    let mut z = c;
                    for u in first..end {
                        let t = decoded[u];
                        if t.reg >= n + o || !ok(&terms[2 * u..2 * u + 2]) {
                            return None;
                        }
                        z ^= t.shift.apply(zeros[t.reg], width, mask);
                    }
                    (Op::Lin { first, count: end - first }, z)
                }
                3 => {
                    let (x, y, z) = (reg(rec[1])?, reg(rec[2])?, reg(rec[3])?);
                    (Op::AndX { x, y, z, a: here }, zeros[z])
                }
                4 | 5 => {
                    (reg(rec[1])?, reg(rec[2])?);
                    has_mul |= rec[0] == 4;
                    if w != 64 {
                        return None;
                    }
                    (Op::Mul { a: here }, 0)
                }
                6 => (Op::Copy { x: reg(rec[1])?, a: here }, 0),
                8 => (Op::Ltu { x: reg(rec[1])?, y: reg(rec[2])?, a: here }, 1),
                9 => {
                    a = here;
                    let (x, c) = (reg(rec[1])?, word(rec[2])?);
                    (Op::AndC { x, c }, zeros[x] & c)
                }
                10 => {
                    a = here;
                    let (x, k) = (reg(rec[1])?, Some(rec[2]).filter(|&k| k < w)?);
                    let z = zeros[x];
                    let fill = if z >> (w - 1) & 1 == 1 { mask & !(mask >> k) } else { 0 };
                    (Op::Sar { x, k: k as usize }, z >> k | fill)
                }
                _ => return None,
            };
            if zeros[n + o] != zero {
                return None;
            }
            out.push(op);
        }
        if advice != a as u64 || n + a + outs == 0 || outputs.iter().any(|&r| r >= (n + count) as u64) {
            return None;
        }
        if kv != u64::from(clog((a + outs) as u64)).max(1) {
            return None;
        }
        // The sub-slots (`ArxC.splitOk`).
        let bits = (n + a + outs) as u64 * w;
        let full = u64::from(clog(bits));
        let b = if bits.is_power_of_two() { 0 } else { u64::from(clog(bits - (1 << (full - 1)))).max(6) };
        let split = if bits.is_power_of_two() || has_mul || full - 1 <= b { (full, 0) } else { (full - 1, b) };
        if (sa, sb) != split {
            return None;
        }
        if !parts.iter().all(|&p| half <= p && p <= 40) || parts.windows(2).any(|p| p[1] >= p[0]) {
            return None;
        }
        let mut p = Self {
            w: width,
            inputs: n,
            advice: a,
            sa: sa as usize,
            sb: (sb != 0).then_some(sb as usize),
            kv: kv as usize,
            parts: parts.iter().map(|&p| p as usize).collect(),
            ops: out,
            terms: decoded,
            outputs,
            zeros,
            reads: Vec::new(),
        };
        p.reads = p.reads();
        Some(p)
    }

    fn half(&self) -> usize {
        usize::from(self.w == 32)
    }

    /// The terms of a `lin` op.
    fn terms(&self, first: usize, count: usize) -> &[Term] {
        &self.terms[first..first + count]
    }

    /// The place of slot word `k` among the committed words (`ArxC.committed`).
    fn committed(&self, k: usize) -> usize {
        if self.sb.is_none() || k >= self.inputs + self.advice {
            k
        } else if k < self.inputs {
            self.advice + k
        } else {
            k - self.inputs
        }
    }

    /// Which of a register's values and bits [`Self::weight`] reads.
    fn reads(&self) -> Vec<Reads> {
        let n = self.inputs;
        let mut out = vec![Reads::default(); n + self.ops.len()];
        for op in &self.ops {
            let (regs, a) = match *op {
                Op::Sum { x, y, a, .. } | Op::Ltu { x, y, a } | Op::AndX { x, y, a, .. } => ([Some(x), Some(y)], a),
                Op::AddC { x, a, .. } | Op::Copy { x, a } => ([Some(x), None], a),
                Op::Mul { .. } | Op::Lin { .. } | Op::AndC { .. } | Op::Sar { .. } => continue,
            };
            regs.into_iter().flatten().for_each(|r| out[r].values[a & 1] = true);
        }
        for (q, &r) in self.outputs.iter().enumerate() {
            out[r as usize].values[(self.advice + q) & 1] = true;
        }
        for (o, op) in self.ops.iter().enumerate().rev() {
            let Reads { values, bits, .. } = out[n + o];
            let mut pass = |r: usize, bits: bool| {
                let to = &mut out[r];
                to.values = [to.values[0] | values[0], to.values[1] | values[1]];
                if bits {
                    to.read_by(o);
                }
            };
            match *op {
                Op::Sum { x, y, .. } => {
                    pass(x, bits);
                    pass(y, bits);
                }
                Op::AddC { x, .. } => pass(x, bits),
                Op::AndX { z, .. } => pass(z, bits),
                Op::Lin { first, count } => {
                    let terms = self.terms(first, count);
                    if terms.iter().all(|t| t.shift == Shift::Id) {
                        terms.iter().for_each(|t| pass(t.reg, bits));
                    } else if values != [false; 2] || bits {
                        out[n + o].bits = true;
                        terms.iter().for_each(|t| out[t.reg].read_by(o));
                    }
                }
                Op::AndC { x, .. } | Op::Sar { x, .. } => {
                    if values != [false; 2] || bits {
                        out[n + o].bits = true;
                        out[x].read_by(o);
                    }
                }
                Op::Mul { .. } | Op::Copy { .. } | Op::Ltu { .. } => {}
            }
        }
        out
    }

    /// The bit weights of the rows of parity `j` for an instance's bits: `bitw` at the row's halves
    /// weighed by `eq(e, .)` (`ArxC.sideTabs`' first table), `e` empty weighing each by one.
    fn bases(&self, bitw: &[BinExt; skip::BITS], e: &[BinExt]) -> [Vec<BinExt>; 2] {
        let w = self.w;
        core::array::from_fn(|j| {
            let mut out = bitw[64 * j..64 * j + w].to_vec();
            if self.half() == 1 {
                let hi = &bitw[64 * j + w..64 * (j + 1)];
                match e.first() {
                    // `(1 + e) x + e y = x + e (x + y)`.
                    Some(&e) => out.iter_mut().zip(hi).for_each(|(x, &y)| *x ^= e * (*x ^ y)),
                    None => add(hi, &mut out),
                }
            }
            out
        })
    }

    /// `ArxC.cstSum`: the constant of `A + gamma B + gamma^2 C` at the rows' weights, `eq_k` the
    /// table of the constraint pairs.
    fn constant(&self, bitw: &[BinExt; skip::BITS], gamma: BinExt, eq_k: &[BinExt]) -> BinExt {
        let maps = self.bases(bitw, &[]).map(|b| {
            let mut weights = [ZERO; 64];
            weights[..self.w].copy_from_slice(&b);
            WordBitMap::new(&weights)
        });
        let mask = if self.w == 64 { u64::MAX } else { (1 << self.w) - 1 };
        let mut sides = [0; 3].map(|_| vec![ZERO; eq_k.len()]);
        let mut seed = |side: usize, k: usize, word: u64| {
            if word != 0 {
                sides[side][k >> 1] ^= maps[k & 1].eval(word);
            }
        };
        let z = |r: usize| self.zeros[r];
        for op in &self.ops {
            match *op {
                Op::Sum { x, y, a, diff: false } | Op::AndX { x, y, a, .. } => {
                    seed(0, a, z(x));
                    seed(1, a, z(y));
                }
                Op::Sum { x, y, a, diff: true } | Op::Ltu { x, y, a } => {
                    seed(0, a, z(x) ^ 1);
                    seed(1, a, z(y) ^ mask ^ 1);
                    seed(2, a, 1);
                }
                Op::AddC { x, c, a } => {
                    seed(0, a, z(x));
                    seed(1, a, c);
                }
                Op::Copy { x, a } => seed(2, a, z(x)),
                Op::Mul { .. } | Op::Lin { .. } | Op::AndC { .. } | Op::Sar { .. } => {}
            }
        }
        for (q, &r) in self.outputs.iter().enumerate() {
            seed(2, self.advice + q, z(r as usize));
        }
        let [a, b, c] = sides.map(|s| dot(eq_k, &s));
        a ^ gamma * (b ^ gamma * c)
    }

    /// `ArxC.runSum`: the weight at `rho` of the sub-slot of `rho.len()` variables from committed
    /// bit `from`, for the bit weights `base` of the rows' parities.
    fn weight(&self, base: &[Vec<BinExt>; 2], from: usize, rho: &[BinExt], gamma: BinExt, eq_k: &[BinExt]) -> BinExt {
        let (w, n) = (self.w, self.inputs);
        let (bit, word) = rho.split_at(w.trailing_zeros() as usize);
        let (eq_bit, eq_word) = (eq_table(bit), eq_table(word));
        // The table's entry of a slot word: its bits are `at(k) eq_bit[b]`. Words before `from` wrap
        // past the table.
        let at = |k: usize| eq_word.get(self.committed(k).wrapping_sub(from / w)).copied().unwrap_or(ZERO);
        // `l_j` of a slot word is `at` times `whole[j]`, of its carries `c << 1` times `carry[j]`.
        let whole = [0, 1].map(|j| dot(&base[j], &eq_bit));
        let carry = [0, 1].map(|j: usize| dot(&base[j][1..], &eq_bit[..w - 1]));
        let top = eq_bit[w - 1];

        let regs = n + self.ops.len();
        let mut values = vec![[ZERO; 2]; regs];
        // The registers whose bits are read, `None` for zero bits, each held until its last reader.
        let mut place: Vec<Option<Vec<BinExt>>> = vec![None; regs];
        let mut free: Vec<Vec<BinExt>> = Vec::new();
        for r in 0..n {
            let h = at(r);
            if h == ZERO {
                continue;
            }
            let reads = self.reads[r];
            values[r] = scaled(h, whole, reads.values);
            if reads.bits {
                let mut row = vec![ZERO; w];
                mul_add_slice(h, &eq_bit, &mut row);
                place[r] = Some(row);
            }
        }
        // By constraint pair: the operands `l(x)`, `l(y)` and `C`'s registers; by parity, the slot
        // words of `C` and of the carries, which enter all three sides.
        let pairs = eq_k.len();
        let (mut xs, mut ys, mut zs) = (vec![ZERO; pairs], vec![ZERO; pairs], vec![ZERO; pairs]);
        let (mut words, mut carries) = ([vec![ZERO; pairs], vec![ZERO; pairs]], [vec![ZERO; pairs], vec![ZERO; pairs]]);
        // The ops in runs. The bits of a register are of the bits of others and of slot words, and never of a value, so a
        // run's rows are laid out first, with sums alone, after the products `at(k) eq_bit`; and its values are found when the
        // inner products of the rows that moved are there. The products are tasks, whose results do not depend on their order.
        let mut slot = vec![ZERO; w * RUN];
        let mut laid: Vec<BinExt> = Vec::new();
        for (from, run) in self.ops.chunks(RUN).enumerate().map(|(i, run)| (i * RUN, run)) {
            // The table's entry of each op's advice word, and the bits of those whose register's bits are read.
            let hs: Vec<BinExt> = run.iter().map(|op| op.advice().map_or(ZERO, |a| at(n + a))).collect();
            par::for_each_aligned_chunk_mut(&mut slot[..w * run.len()], w, 64, |off, part| {
                for (i, out) in part.chunks_exact_mut(w).enumerate() {
                    let i = off / w + i;
                    if hs[i] != ZERO && self.reads[n + from + i].bits && !matches!(run[i], Op::Ltu { .. }) {
                        scale_slice(hs[i], &eq_bit, out);
                    }
                }
            });
            laid.clear();
            // By op of the run, the row among `laid` that its value is an inner product of; by row, which of the two values is read.
            let mut moved: Vec<Option<usize>> = vec![None; run.len()];
            let mut read: Vec<[bool; 2]> = Vec::new();
            for (i, op) in run.iter().enumerate() {
                let (o, h) = (from + i, hs[i]);
                let r = n + o;
                if !self.reads[r].bits {
                    continue;
                }
                let mut row: Option<Vec<BinExt>> = None;
                let mut moves = false;
                // The sum of the registers `regs`' bits under their shifts.
                let mut of = |parts: &mut dyn Iterator<Item = (usize, Shift)>| {
                    for (r, shift) in parts {
                        let Some(x) = &place[r] else { continue };
                        if let (None, Shift::Id) = (&row, shift) {
                            let mut out = free.pop().unwrap_or_default();
                            out.clear();
                            out.extend_from_slice(x);
                            row = Some(out);
                        } else {
                            let out = row.get_or_insert_with(|| {
                                let mut out = free.pop().unwrap_or_default();
                                out.clear();
                                out.resize(w, ZERO);
                                out
                            });
                            shift.add(x, out);
                        }
                    }
                };
                match *op {
                    Op::Sum { x, y, .. } => of(&mut [(x, Shift::Id), (y, Shift::Id)].into_iter()),
                    Op::AddC { x, .. } => of(&mut [(x, Shift::Id)].into_iter()),
                    Op::AndX { z, .. } => of(&mut [(z, Shift::Id)].into_iter()),
                    Op::Lin { first, count } => {
                        let terms = self.terms(first, count);
                        moves = terms.iter().any(|t| t.shift != Shift::Id);
                        of(&mut terms.iter().map(|t| (t.reg, t.shift)));
                    }
                    Op::AndC { x, c } => {
                        moves = true;
                        of(&mut [(x, Shift::Id)].into_iter());
                        row.iter_mut().flatten().enumerate().filter(|(b, _)| c >> b & 1 == 0).for_each(|(_, v)| *v = ZERO);
                    }
                    Op::Sar { x, k } => {
                        moves = true;
                        of(&mut [(x, Shift::Shr(k))].into_iter());
                        if let (Some(row), Some(x)) = (&mut row, &place[x]) {
                            row[w - k..].fill(x[w - 1]);
                        }
                    }
                    Op::Mul { .. } | Op::Copy { .. } | Op::Ltu { .. } => {}
                }
                if h != ZERO {
                    let row = row.get_or_insert_with(|| vec![ZERO; w]);
                    let word = &slot[w * i..w * (i + 1)];
                    match op {
                        Op::Sum { .. } | Op::AddC { .. } => add(&word[..w - 1], &mut row[1..]),
                        Op::Ltu { .. } => row[0] ^= h * top,
                        _ => add(word, row),
                    }
                }
                let done = |r: usize| self.reads[r].last == o;
                match *op {
                    Op::Sum { x, y, .. } => [x, y].into_iter().filter(|&r| done(r)).for_each(|r| free.extend(place[r].take())),
                    Op::AddC { x, .. } | Op::AndX { z: x, .. } | Op::AndC { x, .. } | Op::Sar { x, .. } if done(x) => free.extend(place[x].take()),
                    Op::Lin { first, count } => {
                        self.terms(first, count).iter().filter(|t| done(t.reg)).for_each(|t| free.extend(place[t.reg].take()));
                    }
                    _ => {}
                }
                if moves {
                    moved[i] = Some(read.len());
                    read.push(self.reads[r].values);
                    match &row {
                        Some(row) => laid.extend_from_slice(row),
                        None => laid.resize(laid.len() + w, ZERO),
                    }
                }
                place[r] = row;
            }
            let of_laid: Vec<[BinExt; 2]> = par::map_range(laid.len() / w, 32, |i| {
                let row = &laid[w * i..w * (i + 1)];
                match read[i] {
                    [true, true] => dot2_shared_lhs(row, &base[0], &base[1]),
                    one => [0, 1].map(|j| if one[j] { dot(row, &base[j]) } else { ZERO }),
                }
            });
            // The constraints, and the registers' values: of the bits where they moved, else of its parts.
            for (i, op) in run.iter().enumerate() {
                let (r, h) = (n + from + i, hs[i]);
                let reads = self.reads[r];
                if let Some(a) = op.advice() {
                    let (j, k) = (a & 1, a >> 1);
                    match *op {
                        Op::Sum { x, y, .. } | Op::Ltu { x, y, .. } => {
                            xs[k] ^= values[x][j];
                            ys[k] ^= values[y][j];
                            words[j][k] = h;
                            carries[j][k] = h;
                        }
                        Op::AddC { x, .. } => {
                            xs[k] ^= values[x][j];
                            words[j][k] = h;
                            carries[j][k] = h;
                        }
                        Op::AndX { x, y, .. } => {
                            xs[k] ^= values[x][j];
                            ys[k] ^= values[y][j];
                            words[j][k] = h;
                        }
                        Op::Copy { x, .. } => {
                            zs[k] ^= values[x][j];
                            words[j][k] = h;
                        }
                        _ => {}
                    }
                }
                let sum = |x: [BinExt; 2], y: [BinExt; 2]| [x[0] ^ y[0], x[1] ^ y[1]];
                values[r] = match *op {
                    _ if let Some(at) = moved[i] => of_laid[at],
                    Op::Sum { x, y, .. } => sum(sum(values[x], values[y]), scaled(h, carry, reads.values)),
                    Op::AddC { x, .. } => sum(values[x], scaled(h, carry, reads.values)),
                    Op::AndX { z, .. } => sum(values[z], scaled(h, whole, reads.values)),
                    Op::Lin { first, count } => self.terms(first, count).iter().fold([ZERO; 2], |v, t| sum(v, values[t.reg])),
                    Op::Mul { .. } | Op::Copy { .. } => scaled(h, whole, reads.values),
                    Op::Ltu { .. } => scaled(h * top, [base[0][0], base[1][0]], reads.values),
                    // No value of these is read, or their bits were laid out.
                    Op::AndC { .. } | Op::Sar { .. } => [ZERO; 2],
                };
            }
        }
        for (q, &r) in self.outputs.iter().enumerate() {
            let k = self.advice + q;
            zs[k >> 1] ^= values[r as usize][k & 1];
            words[k & 1][k >> 1] = at(n + k);
        }
        let of = |v: &[BinExt]| dot(eq_k, v);
        let by_parity = |v: &[Vec<BinExt>; 2], l: [BinExt; 2]| l[0] * of(&v[0]) ^ l[1] * of(&v[1]);
        let l = by_parity(&carries, carry);
        let c = of(&zs) ^ by_parity(&words, whole) ^ l;
        of(&xs) ^ l ^ gamma * (of(&ys) ^ l ^ gamma * c)
    }
}

/// `h l_j` where the value is read.
fn scaled(h: BinExt, l: [BinExt; 2], read: [bool; 2]) -> [BinExt; 2] {
    if h == ZERO {
        return [ZERO; 2];
    }
    [0, 1].map(|j| if read[j] { h * l[j] } else { ZERO })
}

/// `ArxC.wordsOk` of the statement `words`.
#[cfg(test)]
pub(crate) fn words_ok(words: &[u64]) -> bool {
    full(words).is_some_and(|w| Program::new(&w).is_some())
}

/// `ArxC.receive` for the statement `words` (which must be `wordsOk`) on `arena`, from an empty
/// scratch list and point: the token after it. The scratch list holds what the Lean definition's ends
/// with: the row point, the positions point and the values.
pub(crate) fn receive<A: Algebra>(words: &[u64], arena: &mut Arena<'_, A>) -> u64 {
    let words = full(words);
    let Some(p) = words.as_deref().and_then(Program::new) else { return arena.fail() };
    let domain = skip::domain();
    let (hv, pairs) = (p.half(), p.kv - 1);
    let vars = pairs + p.parts[0] - hv;
    let zero = || A::V::from(ZERO);

    // The outer zerocheck: `tau` and `alpha`, the skip message, the row rounds, the finals.
    let pinned = vars.min(skip::PINNED);
    let mut tau = domain.pin_point[..pinned].to_vec();
    tau.extend((pinned..vars).map(|_| arena.challenge()));
    let alpha = arena.challenge();
    let sent = arena.take(0, skip::BITS);
    let lambda = arena.challenge();
    let points = domain.point_weights(lambda);
    let mut claim = sent.into_iter().zip(&points[skip::BITS..]).fold(zero(), |v, (x, &w)| v + x * w);
    let nodes = Nodes::new();
    let mut s = Vec::with_capacity(vars);
    for _ in 0..vars {
        let msg = arena.take(1, 3);
        let r = arena.challenge();
        claim = nodes.cubic(claim, msg, r);
        s.push(r);
    }
    let finals: Vec<Vec<A::V>> = p.parts.iter().map(|_| arena.take(2, 3)).collect();
    let mut weight = eq_points(&tau, &s);
    let mut sum = claim;
    for (&lp, f) in p.parts.iter().zip(&finals) {
        // The part's rows leave the variables past its own at zero.
        let own = s[pairs + lp - hv..].iter().fold(weight, |v, &x| v * (ONE ^ x));
        sum = sum + (arena.product(f[0].clone(), f[1].clone()) + f[2].clone()) * own;
        weight *= alpha;
    }
    arena.check(sum);

    // The positions sum-check, from the finals and the constant.
    let gamma = arena.challenge();
    let gamma2 = gamma * gamma;
    let cube = gamma2 * gamma;
    let scales: Vec<BinExt> = core::iter::successors(Some(ONE), |&x| Some(x * cube)).take(p.parts.len()).collect();
    let bitw = domain.bit_weights(lambda);
    let eq_k = eq_table(&s[..pairs]);
    let constant = if arena.failed() { ZERO } else { p.constant(&bitw, gamma, &eq_k) };
    let mut claim = A::V::from(constant * scales.iter().fold(ZERO, |v, &x| v ^ x));
    for (f, &x) in finals.into_iter().zip(&scales) {
        for (v, g) in f.into_iter().zip([x, x * gamma, x * gamma2]) {
            claim = claim + v * g;
        }
    }
    let mut rho = Vec::with_capacity(p.sa + hv);
    for _ in 0..p.sa + hv {
        let msg = arena.take(3, 2);
        let r = arena.challenge();
        claim = nodes.quad(claim, msg, r);
        rho.push(r);
    }
    let per = 1 + usize::from(p.sb.is_some());
    let values = arena.take(4, per * p.parts.len());
    if !arena.failed() {
        let (at, e) = rho.split_at(p.sa);
        let weights = par::map_range(per, 1, |b| match p.sb {
            Some(sb) if b == 1 => {
                // Sub-slot B and its weights are zero past its variables.
                let z = rho[sb + hv..].iter().fold(ONE, |v, &x| v * (ONE ^ x));
                let (at, e) = rho[..sb + hv].split_at(sb);
                z * z * p.weight(&p.bases(&bitw, e), 1 << p.sa, at, gamma, &eq_k)
            }
            _ => p.weight(&p.bases(&bitw, e), 0, at, gamma, &eq_k),
        });
        for (vals, &x) in values.chunks(per).zip(&scales) {
            for (v, &w) in vals.iter().zip(&weights) {
                claim = claim + v.clone() * (w * x);
            }
        }
        arena.check(claim);
    }
    let mut t = 0;
    for &x in s.iter().chain(&rho) {
        t = arena.push_public(x);
    }
    for v in values {
        t = arena.push_carried(v);
    }
    t
}

/// The nodes `0, 1, a, a + 1` a round's values are sent at (`poly::interpolate_at`), the value at
/// one being the claim less the value at zero (`ArxC.nodeNext`).
struct Nodes {
    a: GF2_64,
    /// `1 / a`, `1 / (1 + a)` and their product.
    inv: [BinExt; 3],
}

impl Nodes {
    fn new() -> Self {
        let a = GF2_64(2);
        let [x, y] = [BinExt::domain_node(2), BinExt::domain_node(3)].map(|x| x.inverse());
        Self { a, inv: [x, y, x * y] }
    }

    /// `p(r)` for the degree-three round `[p(0), p(a), p(a + 1)]` of `claim`.
    fn cubic<V: crate::hidden::Val>(&self, claim: V, msg: Vec<V>, r: BinExt) -> V {
        let [m0, m1, m2]: [V; 3] = msg.try_into().unwrap_or_else(|_| unreachable!("a round of three values"));
        let ra = r ^ BinExt::from_gf64(self.a);
        let (low, high) = (r * (r ^ ONE), ra * (ra ^ ONE) * self.inv[2]);
        let (high_r, low) = (high * r, low * self.inv[2]);
        // The weights at one and at zero are `high r` and `high (r + 1)`; the claim enters at one.
        m0 * high + claim * high_r + m1 * (low * (ra ^ ONE)) + m2 * (low * ra)
    }

    /// `p(r)` for the degree-two round `[p(0), p(a)]` of `claim`.
    fn quad<V: crate::hidden::Val>(&self, claim: V, msg: Vec<V>, r: BinExt) -> V {
        let [m0, m1]: [V; 2] = msg.try_into().unwrap_or_else(|_| unreachable!("a round of two values"));
        let ra = r ^ BinExt::from_gf64(self.a);
        let r1 = r ^ ONE;
        let (w0, w1) = (r1 * ra * self.inv[0], r * ra * self.inv[1]);
        m0 * (w0 ^ w1) + claim * w1 + m1 * (r * r1 * self.inv[2])
    }
}
