//! The operand rows and the honest slots of an [`ArxProgram`] evaluated on whole 64-bit row
//! words, [`LANES`] groups at a time.
//!
//! A row word of constraint `k` and group `g` holds the instances of the group side by side (two
//! 32-bit halves for `w = 32`, one word for `w = 64`), and every map [`ArxProgram::operands`]
//! applies to a slot is bitwise within a `w`-bit half: XOR, the carry shift `c << 1`, rotations
//! and shifts. So the registers of a whole group are evaluated on row words directly, with the
//! shifts masked per half, and [`LANES`] groups run side by side in arrays the compiler keeps in
//! vector registers. The program is compiled once ([`Rows::new`]) into flat instructions with
//! the shift masks and the committed places of the slot words precomputed. It computes exactly
//! the `A`, `B` and `C` words of [`ArxProgram::operands`] (Lean `linOps`), which stays the reference
//! the tests compare it with. [`Rows::run`] runs the program forward the same way, additions
//! per half included, and writes the honest slots ([`ArxProgram::slot`], Lean `Prog.advice`)
//! straight into the sub-slot segments.

use super::{ArxOp, ArxProgram, Sh, mask};

/// Groups evaluated side by side.
pub(super) const LANES: usize = 8;

type Lane = [u64; LANES];

const ZERO: Lane = [0; LANES];

/// A term of a `lin` op on row words: the source register, the shift and its per-half mask.
#[derive(Clone, Copy)]
enum Term {
    Id(u32),
    Rot(u32, u32, u64),
    Shr(u32, u32, u64),
    Shl(u32, u32, u64),
}

/// An op on row words; constants are replicated into every half.
#[derive(Clone, Copy)]
enum Ins {
    Add(u32, u32),
    AddC(u32, u64),
    Lin(u64, u32, u32),
    AndX(u32, u32, u32),
    /// `mul`, `mulhi`, `copy`: the register is its advice word and its constraint has no `A`, `B`.
    Mul(u32, u32),
    MulHi(u32, u32),
    Copy(u32),
    /// `sub`, `ltu`: the sum `x + !y + 1` with its carries; the register is the difference, or
    /// one less the top carry.
    Sub(u32, u32),
    Ltu(u32, u32),
    /// `r_i & c`, the constant replicated into every half.
    AndC(u32, u64),
    /// Arithmetic shift right by `k` in each half: the kept bits' mask, and the top `k` bits of
    /// one half (the sign fill).
    Sar(u32, u32, u64, u64),
}

/// Where slot word `k` of an instance lies: in sub-slot B or A, and its first bit there.
#[derive(Clone, Copy)]
struct Place {
    in_b: bool,
    bit: usize,
}

/// The program compiled for row words.
pub(super) struct Rows {
    width: usize,
    inputs: usize,
    ins: Vec<Ins>,
    advice_of: Vec<u32>,
    terms: Vec<Term>,
    /// The carry shift's mask: `c << 1` within each half.
    shl1: u64,
    /// The places of the slot words: inputs, advice, outputs.
    places: Vec<Place>,
    advice: usize,
    outputs: Vec<u32>,
    /// The top bit of each half.
    top: u64,
    /// The low bit of each half: the carry into bit 0 of a difference.
    one: u64,
    sa: usize,
    sb: usize,
}

/// Registers and advice words of [`LANES`] groups.
pub(super) struct Scratch {
    regs: Vec<Lane>,
    adv: Vec<Lane>,
}

impl Rows {
    pub(super) fn new(p: &ArxProgram) -> Self {
        let w = p.width;
        let per = 64 / w;
        let rep = |x: u64| (0..per).fold(0u64, |acc, h| acc | (x << (h * w)));
        let m = mask(w);
        let mut terms = Vec::new();
        let ins = p
            .ops
            .iter()
            .map(|op| match op {
                ArxOp::Add(i, j) => Ins::Add(*i as u32, *j as u32),
                ArxOp::AddC(i, c) => Ins::AddC(*i as u32, rep(*c)),
                ArxOp::Lin(c, ts) => {
                    let from = terms.len() as u32;
                    for &(r, s) in ts {
                        let r = r as u32;
                        terms.push(match s {
                            Sh::Id => Term::Id(r),
                            Sh::Rotr(k) if k as usize % w == 0 => Term::Id(r),
                            Sh::Rotr(k) => {
                                let k = k % w as u32;
                                Term::Rot(r, k, rep(m >> k))
                            }
                            Sh::Shr(k) => Term::Shr(r, k, rep(m >> k)),
                            Sh::Shl(k) => Term::Shl(r, k, rep((m << k) & m)),
                        });
                    }
                    Ins::Lin(rep(*c), from, terms.len() as u32)
                }
                ArxOp::AndX(i, j, k) => Ins::AndX(*i as u32, *j as u32, *k as u32),
                ArxOp::Mul(i, j) => Ins::Mul(*i as u32, *j as u32),
                ArxOp::MulHi(i, j) => Ins::MulHi(*i as u32, *j as u32),
                ArxOp::Copy(i) => Ins::Copy(*i as u32),
                ArxOp::Sub(i, j) => Ins::Sub(*i as u32, *j as u32),
                ArxOp::Ltu(i, j) => Ins::Ltu(*i as u32, *j as u32),
                ArxOp::AndC(i, c) => Ins::AndC(*i as u32, rep(*c)),
                ArxOp::Sar(i, k) => Ins::Sar(*i as u32, *k, rep(m >> k), m & !(m >> k)),
            })
            .collect();
        let (sa, sb) = p.sub;
        let places = (0..p.slot_words())
            .map(|k| {
                let bit = p.committed_index(k) * w;
                let (in_b, bit) = match sb {
                    Some(_) if bit >= 1 << sa => (true, bit - (1 << sa)),
                    _ => (false, bit),
                };
                Place { in_b, bit }
            })
            .collect();
        Self {
            width: w,
            inputs: p.inputs,
            ins,
            advice_of: p.advice_of.iter().map(|&a| a as u32).collect(),
            terms,
            shl1: rep((m << 1) & m),
            places,
            advice: p.advice,
            outputs: p.outputs.iter().map(|&o| o as u32).collect(),
            top: rep(1u64 << (w - 1)),
            one: rep(1),
            sa,
            sb: sb.unwrap_or(0),
        }
    }

    /// The register of a `lin` op: the constant XOR the shifted terms.
    #[inline(always)]
    fn lin(&self, k: u64, from: u32, to: u32, done: &[Lane]) -> Lane {
        let back = self.width as u32;
        let mut acc = [k; LANES];
        for t in &self.terms[from as usize..to as usize] {
            match *t {
                Term::Id(src) => {
                    let x = &done[src as usize];
                    for l in 0..LANES {
                        acc[l] ^= x[l];
                    }
                }
                Term::Rot(src, k, m) => {
                    let x = &done[src as usize];
                    for l in 0..LANES {
                        acc[l] ^= ((x[l] >> k) & m) | ((x[l] << (back - k)) & !m);
                    }
                }
                Term::Shr(src, k, m) => {
                    let x = &done[src as usize];
                    for l in 0..LANES {
                        acc[l] ^= (x[l] >> k) & m;
                    }
                }
                Term::Shl(src, k, m) => {
                    let x = &done[src as usize];
                    for l in 0..LANES {
                        acc[l] ^= (x[l] << k) & m;
                    }
                }
            }
        }
        acc
    }

    /// `x` shifted right arithmetically in each half (`Ins::Sar`).
    #[inline(always)]
    fn sar(&self, x: &Lane, k: u32, keep: u64, fill: u64) -> Lane {
        let mut out = ZERO;
        for l in 0..LANES {
            out[l] = ((x[l] >> k) & keep) | (((x[l] & self.top) >> (self.width - 1)) * fill);
        }
        out
    }

    /// The comparison's register from its carries: one less the top carry of each half.
    #[inline(always)]
    fn below(&self, c: u64) -> u64 {
        ((c >> (self.width - 1)) & self.one) ^ self.one
    }

    /// The program as the words `arx_operands.comp` (`dsig-vulkan`) runs for [`Rows::eval`] on
    /// the device, one invocation a group, with its registers allocated to at most `max_slots`
    /// slots (a register's slot is free after its last read; an op's result may take the slot of
    /// an operand it reads last), or `None` when more are live at once. The words: a header
    /// (`width, inputs, advice, ops, slots, kp, sa, sb`, the masks `shl1, top, one` as two words
    /// each, the offsets of the ops and the terms), each input and advice word's place (`in_b << 31
    /// | bit`), each input's slot, each op as ten words (`kind | result slot << 8`, advice index,
    /// the slots `i, j, k` or `k` a shift, two 64-bit constants, one word of padding), each `lin`
    /// term as four (`kind << 24 | source slot, shift`, its mask). `0x00ff_ffff` is no slot.
    #[cfg(feature = "vulkan")]
    pub(super) fn device_program(&self, kp: usize, max_slots: usize) -> Option<Vec<u32>> {
        const HEADER: usize = 16;
        const NONE: u32 = 0x00ff_ffff;
        let lo_hi = |x: u64| [x as u32, (x >> 32) as u32];
        // The registers an op reads (`eval`: a product or copy reads only its advice word).
        let reads = |n: usize| -> Vec<u32> {
            let mut r = match self.ins[n] {
                Ins::Add(i, j) | Ins::Sub(i, j) | Ins::Ltu(i, j) => vec![i, j],
                Ins::AddC(i, _) | Ins::AndC(i, _) | Ins::Sar(i, ..) => vec![i],
                Ins::AndX(i, j, k) => vec![i, j, k],
                Ins::Lin(_, from, to) => self.terms[from as usize..to as usize]
                    .iter()
                    .map(|t| match *t {
                        Term::Id(src) | Term::Rot(src, ..) | Term::Shr(src, ..) | Term::Shl(src, ..) => src,
                    })
                    .collect(),
                Ins::Mul(..) | Ins::MulHi(..) | Ins::Copy(_) => vec![],
            };
            r.sort_unstable();
            r.dedup();
            r
        };
        let (slot, slots) = self.slots_for(reads, max_slots)?;
        let n_places = self.inputs + self.advice;
        let ops_at = HEADER + n_places + self.inputs;
        let terms_at = ops_at + 10 * self.ins.len();
        let mut out = Vec::with_capacity(terms_at + 4 * self.terms.len());
        out.extend([
            self.width as u32,
            self.inputs as u32,
            self.advice as u32,
            self.ins.len() as u32,
            slots,
            kp as u32,
            self.sa as u32,
            self.sb as u32,
        ]);
        for m in [self.shl1, self.top, self.one] {
            out.extend(lo_hi(m));
        }
        out.extend([ops_at as u32, terms_at as u32]);
        for pl in &self.places[..n_places] {
            out.push(((pl.in_b as u32) << 31) | pl.bit as u32);
        }
        out.extend(&slot[..self.inputs]);
        let sl = |r: u32| slot[r as usize];
        for (n, (ins, &at)) in self.ins.iter().zip(&self.advice_of).enumerate() {
            let at = if at == u32::MAX { NONE } else { at };
            let (kind, i, j, k, c, d) = match *ins {
                Ins::Add(i, j) => (0, sl(i), sl(j), 0, 0, 0),
                Ins::AddC(i, c) => (1, sl(i), 0, 0, c, 0),
                Ins::Lin(c, from, to) => (2, from, to, 0, c, 0),
                Ins::AndX(i, j, k) => (3, sl(i), sl(j), sl(k), 0, 0),
                Ins::Mul(..) | Ins::MulHi(..) | Ins::Copy(_) => (4, 0, 0, 0, 0, 0),
                Ins::Sub(i, j) => (5, sl(i), sl(j), 0, 0, 0),
                Ins::Ltu(i, j) => (6, sl(i), sl(j), 0, 0, 0),
                Ins::AndC(i, c) => (7, sl(i), 0, 0, c, 0),
                Ins::Sar(i, k, keep, fill) => (8, sl(i), 0, k, keep, fill),
            };
            out.extend([kind | (slot[self.inputs + n] << 8), at, i, j, k]);
            out.extend(lo_hi(c));
            out.extend(lo_hi(d));
            out.push(0);
        }
        for t in &self.terms {
            let (kind, src, k, m) = match *t {
                Term::Id(src) => (0u32, src, 0, 0),
                Term::Rot(src, k, m) => (1, src, k, m),
                Term::Shr(src, k, m) => (2, src, k, m),
                Term::Shl(src, k, m) => (3, src, k, m),
            };
            out.extend([(kind << 24) | sl(src), k]);
            out.extend(lo_hi(m));
        }
        Some(out)
    }

    /// The program as the words `arx_run.comp` (`dsig-vulkan`) runs for [`Rows::run`] on the
    /// device, one invocation a group, its registers allocated to at most `max_slots` slots as for
    /// [`Rows::device_program`] (here a copy reads its operand); `None` when more are live at
    /// once, for widths other than 32 and 64, for sub-slots smaller than a word, or for a program
    /// with products (`mul`, `mulhi`: the kernel has no 64 x 64-bit product).
    /// The words: a header (`width, inputs, advice, ops, slots, outputs, sa, sb`, the masks `shl1,
    /// top, one` as two words each, the offsets of the ops, the terms and the outputs list, the
    /// passthrough outputs as `first << 8 | count`, two words of padding), every slot word's place
    /// (inputs, advice, outputs: `in_b << 31 | bit`), each input's slot, each op as ten words (`kind
    /// | result slot << 8`, advice index, the slots `i, j, k` or `k` a shift, two 64-bit constants,
    /// its outputs as `first << 8 | count`), each `lin` term as four, then the outputs list (each
    /// op's output indices) and the passthrough entries (`input << 16 | output` for an output that
    /// is an input). Kinds: 0 add, 1 addc, 2 lin, 3 andx, 5 sub, 6 ltu, 7 andc, 8 sar, 10 copy.
    #[cfg(feature = "vulkan")]
    pub(super) fn device_run_program(&self, max_slots: usize) -> Option<Vec<u32>> {
        const HEADER: usize = 20;
        const NONE: u32 = 0x00ff_ffff;
        if !matches!(self.width, 32 | 64)
            || self.sa < 6
            || (self.sb != 0 && self.sb < 6)
            || self.ins.iter().any(|i| matches!(i, Ins::Mul(..) | Ins::MulHi(..)))
        {
            return None;
        }
        let lo_hi = |x: u64| [x as u32, (x >> 32) as u32];
        let reads = |n: usize| -> Vec<u32> {
            let mut r = match self.ins[n] {
                Ins::Add(i, j) | Ins::Sub(i, j) | Ins::Ltu(i, j) | Ins::Mul(i, j) | Ins::MulHi(i, j) => vec![i, j],
                Ins::AddC(i, _) | Ins::AndC(i, _) | Ins::Sar(i, ..) | Ins::Copy(i) => vec![i],
                Ins::AndX(i, j, k) => vec![i, j, k],
                Ins::Lin(_, from, to) => self.terms[from as usize..to as usize]
                    .iter()
                    .map(|t| match *t {
                        Term::Id(src) | Term::Rot(src, ..) | Term::Shr(src, ..) | Term::Shl(src, ..) => src,
                    })
                    .collect(),
            };
            r.sort_unstable();
            r.dedup();
            r
        };
        let (slot, slots) = self.slots_for(reads, max_slots)?;
        let n_out = self.outputs.len();
        let n_places = self.places.len();
        let ops_at = HEADER + n_places + self.inputs;
        let terms_at = ops_at + 10 * self.ins.len();
        let outs_at = terms_at + 4 * self.terms.len();
        // Each op's outputs, then the passthrough entries.
        let mut lists = Vec::with_capacity(n_out);
        let mut per_op = vec![0u32; self.ins.len()];
        for (n, list) in per_op.iter_mut().enumerate() {
            let first = lists.len();
            lists.extend((0..n_out).filter(|&q| self.outputs[q] as usize == self.inputs + n).map(|q| q as u32));
            let count = lists.len() - first;
            if count > 0xff {
                return None;
            }
            *list = ((first as u32) << 8) | count as u32;
        }
        let pass_first = lists.len();
        lists.extend((0..n_out).filter(|&q| (self.outputs[q] as usize) < self.inputs).map(|q| (self.outputs[q] << 16) | q as u32));
        let pass_count = lists.len() - pass_first;
        if pass_count > 0xff || n_out > 0xffff {
            return None;
        }
        let mut out = Vec::with_capacity(outs_at + lists.len());
        out.extend([
            self.width as u32,
            self.inputs as u32,
            self.advice as u32,
            self.ins.len() as u32,
            slots,
            n_out as u32,
            self.sa as u32,
            self.sb as u32,
        ]);
        for m in [self.shl1, self.top, self.one] {
            out.extend(lo_hi(m));
        }
        out.extend([ops_at as u32, terms_at as u32, outs_at as u32, ((pass_first as u32) << 8) | pass_count as u32, 0, 0]);
        for pl in &self.places {
            out.push(((pl.in_b as u32) << 31) | pl.bit as u32);
        }
        out.extend(&slot[..self.inputs]);
        let sl = |r: u32| slot[r as usize];
        for (n, (ins, &at)) in self.ins.iter().zip(&self.advice_of).enumerate() {
            let at = if at == u32::MAX { NONE } else { at };
            let (kind, i, j, k, c, d, adv) = match *ins {
                Ins::Add(i, j) => (0, sl(i), sl(j), 0, 0, 0, at),
                Ins::AddC(i, c) => (1, sl(i), 0, 0, c, 0, at),
                Ins::Lin(c, from, to) => (2, from, to, 0, c, 0, NONE),
                Ins::AndX(i, j, k) => (3, sl(i), sl(j), sl(k), 0, 0, at),
                Ins::Sub(i, j) => (5, sl(i), sl(j), 0, 0, 0, at),
                Ins::Ltu(i, j) => (6, sl(i), sl(j), 0, 0, 0, at),
                Ins::AndC(i, c) => (7, sl(i), 0, 0, c, 0, NONE),
                Ins::Sar(i, k, keep, fill) => (8, sl(i), 0, k, keep, fill, NONE),
                Ins::Mul(..) | Ins::MulHi(..) => unreachable!("a program with products has no device run"),
                Ins::Copy(i) => (10, sl(i), 0, 0, 0, 0, at),
            };
            out.extend([kind | (slot[self.inputs + n] << 8), adv, i, j, k]);
            out.extend(lo_hi(c));
            out.extend(lo_hi(d));
            out.push(per_op[n]);
        }
        for t in &self.terms {
            let (kind, src, k, m) = match *t {
                Term::Id(src) => (0u32, src, 0, 0),
                Term::Rot(src, k, m) => (1, src, k, m),
                Term::Shr(src, k, m) => (2, src, k, m),
                Term::Shl(src, k, m) => (3, src, k, m),
            };
            out.extend([(kind << 24) | sl(src), k]);
            out.extend(lo_hi(m));
        }
        out.extend(lists);
        Some(out)
    }

    /// Each register's slot when a register is free after its last read (`reads(n)`, the
    /// registers op `n` reads), at most `max_slots` of them, and their count.
    #[cfg(feature = "vulkan")]
    fn slots_for(&self, reads: impl Fn(usize) -> Vec<u32>, max_slots: usize) -> Option<(Vec<u32>, u32)> {
        const NONE: u32 = 0x00ff_ffff;
        let regs = self.inputs + self.ins.len();
        let mut last = vec![usize::MAX; regs];
        for n in 0..self.ins.len() {
            for r in reads(n) {
                last[r as usize] = n;
            }
        }
        let mut slot = vec![NONE; regs];
        let (mut free, mut slots) = (Vec::<u32>::new(), 0u32);
        let mut alloc = |free: &mut Vec<u32>| free.pop().unwrap_or_else(|| { slots += 1; slots - 1 });
        for r in 0..self.inputs {
            if last[r] != usize::MAX {
                slot[r] = alloc(&mut free);
            }
        }
        for n in 0..self.ins.len() {
            for r in reads(n) {
                if last[r as usize] == n {
                    free.push(slot[r as usize]);
                }
            }
            let d = self.inputs + n;
            if last[d] != usize::MAX {
                slot[d] = alloc(&mut free);
            }
        }
        (slots as usize <= max_slots).then_some((slot, slots))
    }

    pub(super) fn scratch(&self) -> Scratch {
        Scratch { regs: vec![ZERO; self.inputs + self.ins.len()], adv: vec![ZERO; self.advice] }
    }

    /// The `A`, `B` words of the `n <= LANES` groups `g0..g0 + n` of a part whose sub-slots are
    /// `seg_a`, `seg_b`: constraint `k` of group `g0 + l` at `[l * kp + k]` of `ab`. Words of a side
    /// a constraint does not have (and of padding) are left as they are. (`C` is not written: on an
    /// honest slot it is `A & B`.)
    pub(super) fn eval(&self, seg_a: &[u64], seg_b: &[u64], g0: usize, n: usize, kp: usize, s: &mut Scratch, ab: [&mut [u64]; 2]) {
        let [a, b] = ab;
        debug_assert!(n <= LANES && a.len() >= n * kp && b.len() >= n * kp);
        let w = self.width;
        let per = 64 / w;
        let lo = mask(w);
        // The input and advice words of the groups' slots, as row words (the outputs enter only
        // the `C` side).
        for (k, pl) in self.places.iter().enumerate().take(self.inputs + self.advice) {
            let mut v = ZERO;
            for (l, x) in v.iter_mut().enumerate().take(n) {
                for h in 0..per {
                    let i = (g0 + l) * per + h;
                    let (seg, at) = if pl.in_b { (seg_b, (i << self.sb) + pl.bit) } else { (seg_a, (i << self.sa) + pl.bit) };
                    *x |= ((seg[at / 64] >> (at % 64)) & lo) << (h * w);
                }
            }
            if k < self.inputs {
                s.regs[k] = v;
            } else {
                s.adv[k - self.inputs] = v;
            }
        }
        let shl1 = self.shl1;
        let carry = |c: &Lane| -> Lane {
            let mut out = ZERO;
            for l in 0..LANES {
                out[l] = (c[l] << 1) & shl1;
            }
            out
        };
        let mut put = |at: u32, x: &Lane, y: &Lane| {
            for l in 0..n {
                a[l * kp + at as usize] = x[l];
                b[l * kp + at as usize] = y[l];
            }
        };
        for (op, ins) in self.ins.iter().enumerate() {
            let at = self.advice_of[op];
            let r = self.inputs + op;
            let (done, rest) = s.regs.split_at_mut(r);
            let out = &mut rest[0];
            match *ins {
                Ins::Add(i, _) | Ins::AddC(i, _) | Ins::Sub(i, _) | Ins::Ltu(i, _) => {
                    // `j` is a register, or for `addc` the constant's half stands in its place;
                    // a difference or comparison adds `!y` with a carry of one into bit 0.
                    let adv = &s.adv[at as usize];
                    let (x, l1) = (&done[i as usize], carry(adv));
                    let (y, cin): (Lane, u64) = match *ins {
                        Ins::Add(_, j) => (done[j as usize], 0),
                        Ins::AddC(_, k) => ([k; LANES], 0),
                        Ins::Sub(_, j) | Ins::Ltu(_, j) => (done[j as usize].map(|v| !v), self.one),
                        _ => unreachable!(),
                    };
                    let (mut xa, mut yb) = (ZERO, ZERO);
                    for l in 0..LANES {
                        xa[l] = x[l] ^ l1[l] ^ cin;
                        yb[l] = y[l] ^ l1[l] ^ cin;
                        out[l] = xa[l] ^ y[l];
                    }
                    if matches!(ins, Ins::Ltu(..)) {
                        for l in 0..LANES {
                            out[l] = self.below(adv[l]);
                        }
                    }
                    put(at, &xa, &yb);
                }
                Ins::AndC(i, c) => {
                    let x = &done[i as usize];
                    for l in 0..LANES {
                        out[l] = x[l] & c;
                    }
                }
                Ins::Sar(i, k, keep, fill) => *out = self.sar(&done[i as usize], k, keep, fill),
                Ins::Lin(k, from, to) => *out = self.lin(k, from, to, done),
                Ins::AndX(i, j, k) => {
                    let (z, kk) = (&s.adv[at as usize], &done[k as usize]);
                    for l in 0..LANES {
                        out[l] = z[l] ^ kk[l];
                    }
                    put(at, &done[i as usize], &done[j as usize]);
                }
                Ins::Copy(_) | Ins::Mul(..) | Ins::MulHi(..) => *out = s.adv[at as usize],
            }
        }
    }

    /// Run the program on the inputs of the `n <= LANES` groups `g0..g0 + n` (`inputs[i]` the
    /// input words of instance `i` of the part) and write their honest slots into the sub-slot
    /// segments at `seg_a`, `seg_b` (pointers to the parts' first words; each instance's
    /// sub-slots are its own words, `sa, sb >= 6`).
    ///
    /// # Safety
    /// `seg_a` and `seg_b` address the part's whole sub-slot segments, and no one else touches
    /// the sub-slots of these instances meanwhile.
    pub(super) unsafe fn run(&self, inputs: &[Vec<u64>], g0: usize, n: usize, s: &mut Scratch, seg_a: *mut u64, seg_b: *mut u64) {
        let w = self.width;
        let per = 64 / w;
        let lo = mask(w);
        let (top, rest) = (self.top, !self.top);
        for k in 0..self.inputs {
            let mut v = ZERO;
            for (l, x) in v.iter_mut().enumerate().take(n) {
                for h in 0..per {
                    *x |= (inputs[(g0 + l) * per + h][k] & lo) << (h * w);
                }
            }
            s.regs[k] = v;
        }
        // The sum and the carries (bit `b` the carry out of bit `b`) of `x + y` in each half.
        // With a carry of `cin` (zero, or one into bit 0 of each half): the low bits of a half
        // add to at most `2^w - 1`, so nothing crosses into the next half.
        let add_in = |x: u64, y: u64, cin: u64| -> (u64, u64) {
            let sum = ((x & rest) + (y & rest) + cin) ^ ((x ^ y) & top);
            let into = sum ^ x ^ y;
            let over = ((x & y) | ((x ^ y) & into)) & top;
            (sum, ((into >> 1) & rest) | over)
        };
        let add = |x: u64, y: u64| add_in(x, y, 0);
        let one = self.one;
        for (op, ins) in self.ins.iter().enumerate() {
            let at = self.advice_of[op] as usize;
            let r = self.inputs + op;
            let (done, rest_regs) = s.regs.split_at_mut(r);
            let out = &mut rest_regs[0];
            match *ins {
                Ins::Add(i, j) => {
                    let (x, y) = (&done[i as usize], &done[j as usize]);
                    for l in 0..LANES {
                        (out[l], s.adv[at][l]) = add(x[l], y[l]);
                    }
                }
                Ins::AddC(i, c) => {
                    let x = &done[i as usize];
                    for l in 0..LANES {
                        (out[l], s.adv[at][l]) = add(x[l], c);
                    }
                }
                Ins::Lin(k, from, to) => *out = self.lin(k, from, to, done),
                Ins::AndX(i, j, k) => {
                    let (x, y, z) = (&done[i as usize], &done[j as usize], &done[k as usize]);
                    for l in 0..LANES {
                        s.adv[at][l] = x[l] & y[l];
                        out[l] = s.adv[at][l] ^ z[l];
                    }
                }
                Ins::Mul(i, j) | Ins::MulHi(i, j) => {
                    let (x, y) = (&done[i as usize], &done[j as usize]);
                    let high = matches!(ins, Ins::MulHi(..));
                    for l in 0..LANES {
                        let prod = x[l] as u128 * y[l] as u128;
                        out[l] = if high { (prod >> 64) as u64 } else { prod as u64 };
                        s.adv[at][l] = out[l];
                    }
                }
                Ins::Copy(i) => {
                    *out = done[i as usize];
                    s.adv[at] = *out;
                }
                Ins::Sub(i, j) | Ins::Ltu(i, j) => {
                    let (x, y) = (&done[i as usize], &done[j as usize]);
                    let below = matches!(ins, Ins::Ltu(..));
                    for l in 0..LANES {
                        let (d, c) = add_in(x[l], !y[l], one);
                        s.adv[at][l] = c;
                        out[l] = if below { self.below(c) } else { d };
                    }
                }
                Ins::AndC(i, c) => {
                    let x = &done[i as usize];
                    for l in 0..LANES {
                        out[l] = x[l] & c;
                    }
                }
                Ins::Sar(i, k, keep, fill) => *out = self.sar(&done[i as usize], k, keep, fill),
            }
        }
        for (k, pl) in self.places.iter().enumerate() {
            let v = if k < self.inputs {
                s.regs[k]
            } else if k < self.inputs + self.advice {
                s.adv[k - self.inputs]
            } else {
                s.regs[self.outputs[k - self.inputs - self.advice] as usize]
            };
            for (l, &x) in v.iter().enumerate().take(n) {
                for h in 0..per {
                    let i = (g0 + l) * per + h;
                    let (seg, at) = if pl.in_b { (seg_b, (i << self.sb) + pl.bit) } else { (seg_a, (i << self.sa) + pl.bit) };
                    // SAFETY: inside the instance's own sub-slot, which the caller hands over.
                    unsafe {
                        let word = seg.add(at / 64);
                        *word = (*word & !(lo << (at % 64))) | (((x >> (h * w)) & lo) << (at % 64));
                    }
                }
            }
        }
    }
}
