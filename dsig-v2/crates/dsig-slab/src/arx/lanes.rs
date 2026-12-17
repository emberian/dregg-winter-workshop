//! The operand rows of an [`ArxProgram`] evaluated on whole 64-bit row words, [`LANES`] groups at
//! a time.
//!
//! A row word of constraint `k` and group `g` holds the instances of the group side by side (two
//! 32-bit halves for `w = 32`, one word for `w = 64`), and every map [`ArxProgram::operands`]
//! applies to a slot is bitwise within a `w`-bit half: XOR, the carry shift `c << 1`, rotations
//! and shifts. So the registers of a whole group are evaluated on row words directly, with the
//! shifts masked per half, and [`LANES`] groups run side by side in arrays the compiler keeps in
//! vector registers. The program is compiled once ([`Rows::new`]) into flat instructions with
//! the shift masks and the committed places of the slot words precomputed. It computes exactly
//! the `A` and `B` words of [`ArxProgram::operands`] (Lean `linOps`), which stays the reference
//! the tests compare it with.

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
    Word,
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
    /// The places of the inputs and the advice words (slot words `0..inputs + advice`).
    places: Vec<Place>,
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
                ArxOp::Mul(..) | ArxOp::MulHi(..) | ArxOp::Copy(..) => Ins::Word,
            })
            .collect();
        let (sa, sb) = p.sub;
        let places = (0..p.inputs + p.advice)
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
            sa,
            sb: sb.unwrap_or(0),
        }
    }

    pub(super) fn scratch(&self) -> Scratch {
        Scratch { regs: vec![ZERO; self.inputs + self.ins.len()], adv: vec![ZERO; self.places.len() - self.inputs] }
    }

    /// The `A` and `B` rows of the `n <= LANES` groups `g0..g0 + n` of a part whose sub-slots are
    /// `seg_a`, `seg_b`: row `k` of group `g0 + l` at `a[l * kp + k]`, `b[l * kp + k]`. Rows of a
    /// constraint without `A`, `B` (products, copies, outputs, padding) are left as they are.
    pub(super) fn eval(&self, seg_a: &[u64], seg_b: &[u64], g0: usize, n: usize, kp: usize, s: &mut Scratch, a: &mut [u64], b: &mut [u64]) {
        debug_assert!(n <= LANES && a.len() >= n * kp && b.len() >= n * kp);
        let w = self.width;
        let per = 64 / w;
        let lo = mask(w);
        // The slot words of the groups, as row words.
        for (k, pl) in self.places.iter().enumerate() {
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
                Ins::Add(i, j) => {
                    let (x, y, c) = (&done[i as usize], &done[j as usize], carry(&s.adv[at as usize]));
                    let mut xa = ZERO;
                    let mut yb = ZERO;
                    for l in 0..LANES {
                        xa[l] = x[l] ^ c[l];
                        yb[l] = y[l] ^ c[l];
                        out[l] = xa[l] ^ y[l];
                    }
                    put(at, &xa, &yb);
                }
                Ins::AddC(i, k) => {
                    let (x, c) = (&done[i as usize], carry(&s.adv[at as usize]));
                    let mut xa = ZERO;
                    let mut yb = ZERO;
                    for l in 0..LANES {
                        xa[l] = x[l] ^ c[l];
                        yb[l] = k ^ c[l];
                        out[l] = xa[l] ^ k;
                    }
                    put(at, &xa, &yb);
                }
                Ins::Lin(k, from, to) => {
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
                                let back = w as u32 - k;
                                for l in 0..LANES {
                                    acc[l] ^= ((x[l] >> k) & m) | ((x[l] << back) & !m);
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
                    *out = acc;
                }
                Ins::AndX(i, j, k) => {
                    let (z, kk) = (&s.adv[at as usize], &done[k as usize]);
                    for l in 0..LANES {
                        out[l] = z[l] ^ kk[l];
                    }
                    put(at, &done[i as usize], &done[j as usize]);
                }
                Ins::Word => *out = s.adv[at as usize],
            }
        }
    }
}
