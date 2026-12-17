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
    sa: usize,
    sb: usize,
}

/// Registers and advice words of [`LANES`] groups.
pub(super) struct Scratch {
    regs: Vec<Lane>,
    adv: Vec<Lane>,
    outs: Vec<Lane>,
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

    pub(super) fn scratch(&self) -> Scratch {
        Scratch { regs: vec![ZERO; self.inputs + self.ins.len()], adv: vec![ZERO; self.advice], outs: vec![ZERO; self.outputs.len()] }
    }

    /// The `A`, `B`, `C` words of the `n <= LANES` groups `g0..g0 + n` of a part whose sub-slots
    /// are `seg_a`, `seg_b`: constraint `k` of group `g0 + l` at `[l * kp + k]` of `abc`. Words of a
    /// side a constraint does not have (and of padding) are left as they are.
    pub(super) fn eval(&self, seg_a: &[u64], seg_b: &[u64], g0: usize, n: usize, kp: usize, s: &mut Scratch, abc: [&mut [u64]; 3]) {
        #[cfg(target_arch = "x86_64")]
        match x86::level() {
            // SAFETY: the level's features were detected.
            x86::Level::Avx512 => return unsafe { x86::eval_avx512(self, seg_a, seg_b, g0, n, kp, s, abc) },
            // SAFETY: as above.
            x86::Level::Avx2 => return unsafe { x86::eval_avx2(self, seg_a, seg_b, g0, n, kp, s, abc) },
            x86::Level::Base => {}
        }
        self.eval_body(seg_a, seg_b, g0, n, kp, s, abc)
    }

    #[inline(always)]
    fn eval_body(&self, seg_a: &[u64], seg_b: &[u64], g0: usize, n: usize, kp: usize, s: &mut Scratch, abc: [&mut [u64]; 3]) {
        let [a, b, c] = abc;
        debug_assert!(n <= LANES && a.len() >= n * kp && b.len() >= n * kp && c.len() >= n * kp);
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
            } else if k < self.inputs + self.advice {
                s.adv[k - self.inputs] = v;
            } else {
                s.outs[k - self.inputs - self.advice] = v;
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
        let mut put = |at: u32, x: Option<(&Lane, &Lane)>, z: &Lane| {
            for l in 0..n {
                if let Some((x, y)) = x {
                    a[l * kp + at as usize] = x[l];
                    b[l * kp + at as usize] = y[l];
                }
                c[l * kp + at as usize] = z[l];
            }
        };
        for (op, ins) in self.ins.iter().enumerate() {
            let at = self.advice_of[op];
            let r = self.inputs + op;
            let (done, rest) = s.regs.split_at_mut(r);
            let out = &mut rest[0];
            match *ins {
                Ins::Add(i, _) | Ins::AddC(i, _) => {
                    // `j` is a register, or for `addc` the constant's half stands in its place.
                    let adv = &s.adv[at as usize];
                    let (x, l1) = (&done[i as usize], carry(adv));
                    let y: Lane = match *ins {
                        Ins::Add(_, j) => done[j as usize],
                        Ins::AddC(_, k) => [k; LANES],
                        _ => unreachable!(),
                    };
                    let (mut xa, mut yb, mut zc) = (ZERO, ZERO, ZERO);
                    for l in 0..LANES {
                        xa[l] = x[l] ^ l1[l];
                        yb[l] = y[l] ^ l1[l];
                        zc[l] = adv[l] ^ l1[l];
                        out[l] = xa[l] ^ y[l];
                    }
                    put(at, Some((&xa, &yb)), &zc);
                }
                Ins::Lin(k, from, to) => *out = self.lin(k, from, to, done),
                Ins::AndX(i, j, k) => {
                    let (z, kk) = (&s.adv[at as usize], &done[k as usize]);
                    for l in 0..LANES {
                        out[l] = z[l] ^ kk[l];
                    }
                    put(at, Some((&done[i as usize], &done[j as usize])), z);
                }
                Ins::Copy(i) => {
                    let (z, x) = (&s.adv[at as usize], &done[i as usize]);
                    let mut zc = ZERO;
                    for l in 0..LANES {
                        zc[l] = z[l] ^ x[l];
                    }
                    *out = *z;
                    put(at, None, &zc);
                }
                Ins::Mul(..) | Ins::MulHi(..) => *out = s.adv[at as usize],
            }
        }
        // Output `q`: `C = out_q ^ r_o`.
        for (q, &o) in self.outputs.iter().enumerate() {
            let (z, r) = (&s.outs[q], &s.regs[o as usize]);
            let at = self.advice + q;
            for l in 0..n {
                c[l * kp + at] = z[l] ^ r[l];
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
        #[cfg(target_arch = "x86_64")]
        match x86::level() {
            // SAFETY: the level's features were detected; the caller's contract passes on.
            x86::Level::Avx512 => return unsafe { x86::run_avx512(self, inputs, g0, n, s, seg_a, seg_b) },
            // SAFETY: as above.
            x86::Level::Avx2 => return unsafe { x86::run_avx2(self, inputs, g0, n, s, seg_a, seg_b) },
            x86::Level::Base => {}
        }
        // SAFETY: the caller's contract.
        unsafe { self.run_body(inputs, g0, n, s, seg_a, seg_b) }
    }

    /// [`Rows::run`]'s loop, inlined into each target's copy.
    ///
    /// # Safety
    /// As [`Rows::run`].
    #[inline(always)]
    unsafe fn run_body(&self, inputs: &[Vec<u64>], g0: usize, n: usize, s: &mut Scratch, seg_a: *mut u64, seg_b: *mut u64) {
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
        let add = |x: u64, y: u64| -> (u64, u64) {
            let sum = ((x & rest) + (y & rest)) ^ ((x ^ y) & top);
            let into = sum ^ x ^ y;
            let over = ((x & y) | ((x ^ y) & into)) & top;
            (sum, ((into >> 1) & rest) | over)
        };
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

/// The lane loops compiled for wider vectors: the same code inlined under each target's features,
/// chosen once at run time (the build targets plain x86-64, whose 128-bit vectors would cover two
/// lanes at a time).
#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::{Rows, Scratch};

    #[derive(Clone, Copy)]
    pub(super) enum Level {
        Avx512,
        Avx2,
        Base,
    }

    pub(super) fn level() -> Level {
        static L: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
        match *L.get_or_init(|| {
            if std::arch::is_x86_feature_detected!("avx512f") && std::arch::is_x86_feature_detected!("avx512vl") {
                2
            } else if std::arch::is_x86_feature_detected!("avx2") {
                1
            } else {
                0
            }
        }) {
            2 => Level::Avx512,
            1 => Level::Avx2,
            _ => Level::Base,
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe fn eval_avx512(r: &Rows, seg_a: &[u64], seg_b: &[u64], g0: usize, n: usize, kp: usize, s: &mut Scratch, abc: [&mut [u64]; 3]) {
        r.eval_body(seg_a, seg_b, g0, n, kp, s, abc)
    }

    #[target_feature(enable = "avx2")]
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe fn eval_avx2(r: &Rows, seg_a: &[u64], seg_b: &[u64], g0: usize, n: usize, kp: usize, s: &mut Scratch, abc: [&mut [u64]; 3]) {
        r.eval_body(seg_a, seg_b, g0, n, kp, s, abc)
    }

    #[target_feature(enable = "avx512f,avx512vl,avx2")]
    pub(super) unsafe fn run_avx512(r: &Rows, inputs: &[Vec<u64>], g0: usize, n: usize, s: &mut Scratch, seg_a: *mut u64, seg_b: *mut u64) {
        // SAFETY: the caller's contract of `Rows::run`.
        unsafe { r.run_body(inputs, g0, n, s, seg_a, seg_b) }
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn run_avx2(r: &Rows, inputs: &[Vec<u64>], g0: usize, n: usize, s: &mut Scratch, seg_a: *mut u64, seg_b: *mut u64) {
        // SAFETY: the caller's contract of `Rows::run`.
        unsafe { r.run_body(inputs, g0, n, s, seg_a, seg_b) }
    }
}
