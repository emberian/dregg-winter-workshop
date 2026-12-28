//! The weight and correction of one recursion key at a lifted point, computed by the Lean
//! definition compiled to C (`dsig-v2/lean/Dsig/Sheetpan/KeyWeightC.lean`, linked by `build.rs`).
//!
//! The compiled code works on `u64` handles. This module supplies the operations it calls
//! (`sp_mul`, `sp_add`, constants, coordinate and equality-table reads, words of the encoded
//! key) over an [`Arena`] of `BinExt` values; every call carries the address of the evaluation
//! as its first argument, so the code keeps no global or thread-local state and runs on the
//! host, in wasm and in an SBF program alike. [`Code`] is a registered key in the encoding the
//! Lean module's docstring fixes ([`encode`]), checked once against the bounds the proof needs. `PanZk.Zkvm.KeyWeightCSound` relates the compiled functions to
//! `PanZk.Zkvm.KeyWeight`.
use crate::{structured::LaneRef, unified::UnifiedStepSpec};
use crate::fft_gkr::CodewordOrder;
use crate::transcript_tape::WitnessElemKind;
use dsig_binfield::{BinExt as E, GF2_64};
use dsig_slab::Layout;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

unsafe extern "C" {
    fn sp_small(cx: u64) -> u64;
    fn sp_draws(cx: u64, nq: u64) -> u64;
    fn sp_refusal(cx: u64, zw: u64) -> u64;
    fn sp_weight(cx: u64, nq: u64, zw: u64) -> u64;
    fn sp_correction(cx: u64, nq: u64, zw: u64) -> u64;
    #[allow(clippy::too_many_arguments)]
    fn sp_shifted(cx: u64, rb: u64, rl: u64, rn: u64, hb: u64, hl: u64, hn: u64, base_r: u64, base_rho: u64, count: u64) -> u64;
    fn sp_shift_bilinear(cx: u64, op: u64, jb: u64, jn: u64, hb: u64, hn: u64) -> u64;
    fn sp_tilde_run(cx: u64, f: u64, b: u64, n: u64) -> u64;
}

/// Tables of `eq` up to this many variables; longer reads multiply two.
const EQ_BITS: u64 = 12;
/// Tables of ladder monomials over this many bits; wider reads multiply several.
const MONO_BITS: u64 = 8;
const NONE: u32 = u32::MAX;

/// One step of a recorded evaluation ([`Tape`]): each makes the next register, a table the
/// next `2^n`.
#[derive(Clone, Copy)]
enum Ins {
    /// A constant of the key (`Ops.gf`, `Ops.ext`, the Frobenius constants).
    Const(u32),
    Mul(u32, u32),
    Add(u32, u32),
    /// The table of `eq(x[b .. b + n], ·)`.
    EqTable(u32, u8),
    /// The table of ladder monomials over `x[b .. b + n]`.
    MonoTable(u32, u8),
}

/// The values of one evaluation: the point (handles `0 .. coords`), zero and one, then every
/// value the compiled code makes. In recording, the same handles name the steps of a
/// [`Tape`] instead of values. Reused across evaluations.
#[derive(Default)]
pub(crate) struct Arena {
    vals: Vec<E>,
    coords: usize,
    /// While recording: the steps so far and the constants they read.
    rec: Option<(Vec<Ins>, Vec<E>)>,
    /// While recording: how many handles are made.
    made: usize,
    /// The first handle of the table of `eq(x[b .. b + n], ·)` at `b * (EQ_BITS + 1) + n`.
    eq: Vec<u32>,
    /// How many reads of each `eq` slot were answered without its table.
    eq_reads: Vec<u32>,
    /// The first handle of the monomial table over `x[b .. b + n]` at `b * (MONO_BITS + 1) + n`.
    mono: Vec<u32>,
    /// The handle of `X^(2^t)`, once made in this evaluation.
    xfrob: Vec<u32>,
    /// The handle of `(Y^(2^f))^k` at `5 f + k`, once made in this evaluation.
    ypow: Vec<u32>,
    /// The handle each product and sum already made has, by operation and operands: the
    /// compiled code recomputes shared subterms (a lane weight per term that reads it), and a
    /// step with the same operation and operands is the same value.
    made_by: Shared,
    /// The handle each kernel of the compiled code already computed gave (`Kept` of the Lean module), by
    /// [`Kernel`] and arguments. Every term of a row asks for two, and a key for a few thousand different ones.
    kept: std::collections::HashMap<(Kernel, [u64; 9]), u64, std::hash::BuildHasherDefault<Mix>>,
    /// The handle each constant already made has, by value.
    consts_by: std::collections::HashMap<[u64; 5], u64, std::hash::BuildHasherDefault<Mix>>,
}

/// The kernels whose results an evaluation keeps.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kernel {
    Shifted,
    ShiftBilinear,
    TildeRun,
}

/// An evaluation in progress: the arena and the encoded key it reads. The compiled code is
/// given its address as `cx`.
struct Cx<'a> {
    arena: &'a mut Arena,
    words: &'a [u64],
}

/// The products and the sums made, each by its two operands packed in a word, the smaller first. A handle
/// has 32 bits: a key whose evaluation makes more is refused ([`Tape::new`]).
#[derive(Default)]
struct Shared {
    products: Made,
    sums: Made,
}

type Made = std::collections::HashMap<u64, u32, std::hash::BuildHasherDefault<Mix>>;

/// A hash of handles and constants: they are made in this process from a registered key, so a
/// keyed hash buys nothing. Both halves of each product are used, so that handles that differ
/// in their high bits alone go to different places.
#[derive(Default)]
struct Mix(u64);

impl std::hash::Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        let mut c = bytes.chunks_exact(8);
        for w in &mut c {
            self.write_u64(u64::from_le_bytes(w.try_into().unwrap_or_default()));
        }
        let mut b = [0; 8];
        b[..c.remainder().len()].copy_from_slice(c.remainder());
        self.write_u64(u64::from_le_bytes(b));
    }
    fn write_u64(&mut self, x: u64) {
        let p = u128::from(self.0 ^ x) * 0x9e37_79b9_7f4a_7c15;
        self.0 = p as u64 ^ (p >> 64) as u64;
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

/// The handle of zero; one is the next.
fn zero(a: &Arena) -> u64 {
    a.coords as u64
}

/// `eq(x[b .. b + n], ·)` for the point read by `x` (zero past its coordinates).
fn eq_block(x: impl Fn(u64) -> E, b: u64, n: u64) -> Vec<E> {
    let point: Vec<E> = (b..b + n).map(x).collect();
    dsig_field::poly::eq_table(&point)
}

/// The products of `x[b + u]` over the set bits `u < n` of each index.
fn mono_block(x: impl Fn(u64) -> E, b: u64, n: u64) -> Vec<E> {
    let mut table = vec![E::ONE; 1 << n];
    for u in 0..n as usize {
        let x = x(b + u as u64);
        for j in 0..1usize << u {
            table[j | 1 << u] = table[j] * x;
        }
    }
    table
}

impl Arena {
    /// Reset for one evaluation at `point` (the query coordinates and the ladders), or, with
    /// `point` empty and `coords` given, for recording one.
    fn reset(&mut self, point: &[E], coords: usize, record: bool) {
        self.vals.clear();
        self.vals.extend_from_slice(point);
        self.coords = coords;
        self.vals.extend([E::ZERO, E::ONE]);
        self.made = coords + 2;
        self.rec = record.then(|| (vec![], vec![]));
        self.eq.clear();
        self.eq.resize(coords * (EQ_BITS as usize + 1), NONE);
        self.eq_reads.clear();
        self.eq_reads.resize(coords * (EQ_BITS as usize + 1), 0);
        self.mono.clear();
        self.mono.resize(coords * (MONO_BITS as usize + 1), NONE);
        self.xfrob.clear();
        self.xfrob.resize(64, NONE);
        self.ypow.clear();
        self.ypow.resize(5 * 320, NONE);
        self.made_by.products.clear();
        self.made_by.sums.clear();
        self.consts_by.clear();
        self.kept.clear();
    }
    /// The next handle: a value, or in recording the step `ins` reserving `size` handles.
    fn emit(&mut self, ins: Ins, size: usize) -> u64 {
        let h = self.made;
        self.made += size;
        if let Some((tape, _)) = &mut self.rec {
            tape.push(ins);
        }
        h as u64
    }
    fn push(&mut self, e: E) -> u64 {
        let key = e.0.map(|g| g.0);
        if let Some(&h) = self.consts_by.get(&key) {
            return h;
        }
        let h = self.make(e);
        self.consts_by.insert(key, h);
        h
    }
    /// A new handle for the value `e`.
    fn make(&mut self, e: E) -> u64 {
        match &mut self.rec {
            Some((_, consts)) => {
                consts.push(e);
                let c = consts.len() as u32 - 1;
                self.emit(Ins::Const(c), 1)
            }
            None => {
                self.vals.push(e);
                self.made += 1;
                (self.vals.len() - 1) as u64
            }
        }
    }
    fn coord(&self, i: u64) -> E {
        if (i as usize) < self.coords { self.vals[i as usize] } else { E::ZERO }
    }
    fn get(&self, h: u64) -> E {
        self.vals[h as usize]
    }
    /// The first handle of the table at `slot`, made on first use; tables of points that
    /// reach past the coordinates are not cached.
    fn tables(&mut self, eq: bool) -> &mut Vec<u32> {
        if eq { &mut self.eq } else { &mut self.mono }
    }
    fn table(&mut self, eq: bool, slot: Option<usize>, b: u64, n: u64) -> u64 {
        if let Some(s) = slot {
            let t = self.tables(eq)[s];
            if t != NONE {
                return t as u64;
            }
        }
        let t = if self.rec.is_some() {
            let ins = if eq { Ins::EqTable(b as u32, n as u8) } else { Ins::MonoTable(b as u32, n as u8) };
            self.emit(ins, 1 << n)
        } else {
            let x = |u| self.coord(u);
            let table = if eq { eq_block(x, b, n) } else { mono_block(x, b, n) };
            let t = self.vals.len() as u64;
            self.vals.extend(table);
            self.made += 1 << n;
            t
        };
        if let Some(s) = slot {
            self.tables(eq)[s] = t as u32;
        }
        t
    }
    /// `eq(x[b .. b + n], i)` on the low `n` bits of `i`. A slot answers from its table once
    /// its reads have paid for the table (about `2^n` products); before that, and past the
    /// coordinates, each read is the product of its `n` factors.
    fn eq(&mut self, b: u64, n: u64, i: u64) -> u64 {
        if n > EQ_BITS {
            let lo = self.eq(b, EQ_BITS, i);
            let hi = self.eq(b + EQ_BITS, n - EQ_BITS, i >> EQ_BITS);
            return self.mul(lo, hi);
        }
        let slot = ((b as usize) < self.coords).then(|| b as usize * (EQ_BITS as usize + 1) + n as usize);
        if let Some(s) = slot {
            if self.eq[s] != NONE {
                return self.eq[s] as u64 + (i & ((1 << n) - 1));
            }
            self.eq_reads[s] += 1;
            if (self.eq_reads[s] as u64) * n.max(1) >= 1 << n {
                return self.table(true, slot, b, n) + (i & ((1 << n) - 1));
            }
        }
        let z = zero(self);
        let mut v = z + 1;
        for u in 0..n {
            let x = if ((b + u) as usize) < self.coords { b + u } else { z };
            let f = if (i >> u) & 1 == 1 { x } else { self.add(z + 1, x) };
            v = self.mul(v, f);
        }
        v
    }
    /// The product of `x[b + u]` over the set bits `u < n` of `i`.
    fn mono(&mut self, b: u64, n: u64, i: u64) -> u64 {
        if n > MONO_BITS {
            let lo = self.mono(b, MONO_BITS, i);
            let hi = self.mono(b + MONO_BITS, n - MONO_BITS, i >> MONO_BITS);
            return self.mul(lo, hi);
        }
        let slot = ((b as usize) < self.coords).then(|| b as usize * (MONO_BITS as usize + 1) + n as usize);
        self.table(false, slot, b, n) + (i & ((1 << n) - 1))
    }
    /// The handle of the product or the sum of `a` and `b`, and whether it is new, the next one.
    fn shared(&mut self, product: bool, a: u64, b: u64) -> (u64, bool) {
        let next = if self.rec.is_some() { self.made } else { self.vals.len() } as u32;
        let made = if product { &mut self.made_by.products } else { &mut self.made_by.sums };
        let h = *made.entry(a.min(b) << 32 | a.max(b)).or_insert(next);
        (h as u64, h == next)
    }
    /// The product; a factor that is the handle of zero or one gives a handle already made.
    fn mul(&mut self, a: u64, b: u64) -> u64 {
        let z = zero(self);
        if a == z || b == z {
            z
        } else if a == z + 1 {
            b
        } else if b == z + 1 {
            a
        } else {
            let (h, new) = self.shared(true, a, b);
            if !new {
                return h;
            }
            if self.rec.is_some() {
                self.emit(Ins::Mul(a as u32, b as u32), 1)
            } else {
                let v = self.get(a) * self.get(b);
                self.make(v)
            }
        }
    }
    /// The sum; a term that is the handle of zero gives the other.
    fn add(&mut self, a: u64, b: u64) -> u64 {
        let z = zero(self);
        if a == z {
            b
        } else if b == z {
            a
        } else {
            let (h, new) = self.shared(false, a, b);
            if !new {
                return h;
            }
            if self.rec.is_some() {
                self.emit(Ins::Add(a as u32, b as u32), 1)
            } else {
                let v = self.get(a) ^ self.get(b);
                self.make(v)
            }
        }
    }
    /// The handle at `slot` of `cache`, made from `value` on first use in this evaluation.
    fn constant(&mut self, cache: fn(&mut Self) -> &mut Vec<u32>, slot: usize, value: impl FnOnce() -> E) -> u64 {
        let h = cache(self)[slot];
        if h != NONE {
            return h as u64;
        }
        let h = self.push(value());
        cache(self)[slot] = h as u32;
        h
    }
}

/// The evaluation a compiled call was given.
///
/// # Safety
/// `cx` is the address [`Code::evaluate`] passed for the duration of its calls into the
/// compiled code, and nothing else borrows the evaluation meanwhile.
unsafe fn cx<'a>(cx: u64) -> &'a mut Cx<'a> {
    unsafe { &mut *(cx as usize as *mut Cx<'a>) }
}
unsafe fn arena<'a>(c: u64) -> &'a mut Arena {
    unsafe { cx(c) }.arena
}

/// `X^(2^t)` in `GF(2^64)`, `t < 64`.
fn x_frob(t: usize) -> GF2_64 {
    static TAB: OnceLock<[GF2_64; 64]> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut out = [GF2_64::ZERO; 64];
        let mut x = GF2_64(2);
        for v in &mut out {
            *v = x;
            x = x.square();
        }
        out
    })[t % 64]
}

/// `(Y^(2^f))^k`, `f < 320`, `k < 5`.
fn y_pow(f: usize, k: usize) -> E {
    static TAB: OnceLock<Vec<[E; 5]>> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut y = E::Y;
        (0..320)
            .map(|_| {
                let mut row = [E::ONE; 5];
                for k in 1..5 {
                    row[k] = row[k - 1] * y;
                }
                y = y.square();
                row
            })
            .collect()
    })[f % 320][k % 5]
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sp_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.mul(a, b)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.add(a, b)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_gf(cx: u64, w: u64) -> u64 {
    let r = unsafe { arena(cx) };
    match w {
        0 | 1 => zero(r) + w,
        _ => r.push(E::from_gf64(GF2_64(w))),
    }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_ext(cx: u64, o: u64) -> u64 {
    let c = unsafe { self::cx(cx) };
    let word = |i: u64| usize::try_from(i).ok().and_then(|i| c.words.get(i)).copied().unwrap_or(0);
    let v = E(core::array::from_fn(|j| GF2_64(word(o.wrapping_add(j as u64)))));
    c.arena.push(v)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_xfrob(cx: u64, t: u64) -> u64 {
    let t = t as usize % 64;
    unsafe { arena(cx) }.constant(|a| &mut a.xfrob, t, || E::from_gf64(x_frob(t)))
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_ypow(cx: u64, f: u64, k: u64) -> u64 {
    let (f, k) = (f as usize % 320, k as usize % 5);
    unsafe { arena(cx) }.constant(|a| &mut a.ypow, 5 * f + k, || y_pow(f, k))
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_coord(cx: u64, i: u64) -> u64 {
    let r = unsafe { arena(cx) };
    if i < r.coords as u64 { i } else { zero(r) }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_eq(cx: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.eq(b, n, i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_mono(cx: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.mono(b, n, i)
}
/// The result of `kernel` at `args` in this evaluation: what `compute`, the compiled kernel itself, gave
/// the first time it was asked.
///
/// # Safety
/// As [`cx`]; `compute` may use the evaluation, which is not borrowed while it runs.
unsafe fn kept<const N: usize>(c: u64, kernel: Kernel, args: [u64; N], compute: impl FnOnce() -> u64) -> u64 {
    let mut key = [0; 9];
    key[..N].copy_from_slice(&args);
    if let Some(&h) = unsafe { arena(c) }.kept.get(&(kernel, key)) {
        return h;
    }
    let h = compute();
    unsafe { arena(c) }.kept.insert((kernel, key), h);
    h
}
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
unsafe extern "C" fn sp_kept_shifted(cx: u64, rb: u64, rl: u64, rn: u64, hb: u64, hl: u64, hn: u64, base_r: u64, base_rho: u64, count: u64) -> u64 {
    unsafe {
        kept(cx, Kernel::Shifted, [rb, rl, rn, hb, hl, hn, base_r, base_rho, count], || {
            sp_shifted(cx, rb, rl, rn, hb, hl, hn, base_r, base_rho, count)
        })
    }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_kept_shift_bilinear(cx: u64, op: u64, jb: u64, jn: u64, hb: u64, hn: u64) -> u64 {
    unsafe { kept(cx, Kernel::ShiftBilinear, [op, jb, jn, hb, hn], || sp_shift_bilinear(cx, op, jb, jn, hb, hn)) }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_kept_tilde_run(cx: u64, f: u64, b: u64, n: u64) -> u64 {
    unsafe { kept(cx, Kernel::TildeRun, [f, b, n], || sp_tilde_run(cx, f, b, n)) }
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sp_word(cx: u64, i: u64) -> u64 {
    unsafe { self::cx(cx) }.words.get(usize::try_from(i).unwrap_or(usize::MAX)).copied().unwrap_or(0)
}

/// The ladders after the query coordinates: alpha (8), transcript (the key's width), squeeze
/// (16).
pub(crate) struct Ladders<'a> {
    pub alpha: &'a [E; 8],
    pub zeta: &'a [E],
    pub squeeze: &'a [E; 16],
}

/// The field operations of one evaluation of a key, in the order the compiled code makes
/// them. The compiled code is written over an abstract `Ops H` and never inspects a field
/// element: what it computes, and in which order, depends on the key and never on the point.
/// So the steps it made while recording ([`Arena`] with `rec` set) are the steps it makes at
/// every point, and replaying them at a point gives the values the compiled code computes
/// there. [`Code::new`] checks this at registration against the compiled code run directly.
///
/// Each step writes a register; a register is reused once the value in it has had its last
/// read, so an evaluation touches a few thousand registers instead of one per value made.
struct Tape {
    steps: Vec<Step>,
    consts: Vec<E>,
    /// The coordinates: the query coordinates and the three ladders.
    coords: usize,
    /// Registers: the coordinates, zero, one, then the reused ones and the tables.
    regs: usize,
    /// The registers of the correction and the weight.
    out: [u32; 2],
}

/// A step of a [`Tape`]: its destination register first.
#[derive(Clone, Copy)]
enum Step {
    Const(u32, u32),
    Mul(u32, u32, u32),
    Add(u32, u32, u32),
    /// The `2^n` registers from the first hold the table of `eq(x[b .. b + n], ·)`.
    EqTable(u32, u32, u8),
    /// The `2^n` registers from the first hold the ladder monomials over `x[b .. b + n]`.
    MonoTable(u32, u32, u8),
}

impl Tape {
    /// The recorded steps `ins` (each making the next handles from `coords + 2`, a table `2^n`
    /// of them) with registers assigned: a step's operands are read before its destination is
    /// written, and a value's register is free after its last read; tables keep theirs.
    fn new(ins: Vec<Ins>, consts: Vec<E>, coords: usize, out: [u64; 2]) -> Result<Self, String> {
        let base = coords + 2;
        let size = |i: &Ins| match *i {
            Ins::EqTable(_, n) | Ins::MonoTable(_, n) => 1usize << n,
            _ => 1,
        };
        let mut start = Vec::with_capacity(ins.len());
        let mut owner = vec![];
        for (j, i) in ins.iter().enumerate() {
            start.push(base + owner.len());
            owner.extend(core::iter::repeat_n(j as u32, size(i)));
        }
        if base + owner.len() > u32::MAX as usize {
            return Err("the key's evaluation is too large to record".into());
        }
        let own = |h: u64| (h as usize >= base).then(|| owner[h as usize - base] as usize);
        let operands = |i: &Ins| match *i {
            Ins::Mul(a, b) | Ins::Add(a, b) => [Some(a as u64), Some(b as u64)],
            _ => [None, None],
        };
        // The last step reading each step's value; the outputs are read after every step.
        let mut last: Vec<usize> = (0..ins.len()).collect();
        for (j, i) in ins.iter().enumerate() {
            for o in operands(i).into_iter().flatten().filter_map(own) {
                last[o] = j;
            }
        }
        for o in out.into_iter().filter_map(own) {
            last[o] = usize::MAX;
        }
        // Registers relative to the reused area (singles) or the table area.
        let mut place = vec![(false, 0u32); ins.len()];
        let (mut free, mut singles, mut tables) = (vec![], 0u32, 0u32);
        for (j, i) in ins.iter().enumerate() {
            // A repeated operand releases its register just once.
            let [a, b] = operands(i).map(|h| h.and_then(own));
            for o in a.into_iter().chain(b.filter(|&o| Some(o) != a)) {
                if last[o] == j && !place[o].0 {
                    free.push(place[o].1);
                }
            }
            if size(i) > 1 {
                place[j] = (true, tables);
                tables += size(i) as u32;
            } else {
                place[j] = (false, free.pop().unwrap_or_else(|| {
                    singles += 1;
                    singles - 1
                }));
                if last[j] == j {
                    free.push(place[j].1);
                }
            }
        }
        let reg = |h: u64| -> u32 {
            match own(h) {
                None => h as u32,
                Some(o) => {
                    let (table, at) = place[o];
                    if table { (base as u32 + singles + at) + (h as usize - start[o]) as u32 } else { base as u32 + at }
                }
            }
        };
        let steps = ins
            .iter()
            .enumerate()
            .map(|(j, &i)| {
                let d = reg(start[j] as u64);
                match i {
                    Ins::Const(c) => Step::Const(d, c),
                    Ins::Mul(a, b) => Step::Mul(d, reg(a as u64), reg(b as u64)),
                    Ins::Add(a, b) => Step::Add(d, reg(a as u64), reg(b as u64)),
                    Ins::EqTable(b, n) => Step::EqTable(d, b, n),
                    Ins::MonoTable(b, n) => Step::MonoTable(d, b, n),
                }
            })
            .collect();
        Ok(Self { steps, consts, coords, regs: base + (singles + tables) as usize, out: out.map(reg) })
    }

    /// `[correction, weight]` at `point`, in the registers `regs`.
    fn replay(&self, regs: &mut Vec<E>, point: &[E]) -> [E; 2] {
        regs.resize(self.regs, E::ZERO);
        let coords = self.coords;
        regs[..coords].copy_from_slice(point);
        regs[coords] = E::ZERO;
        regs[coords + 1] = E::ONE;
        for &step in &self.steps {
            match step {
                Step::Const(d, c) => regs[d as usize] = self.consts[c as usize],
                Step::Mul(d, a, b) => regs[d as usize] = regs[a as usize] * regs[b as usize],
                Step::Add(d, a, b) => regs[d as usize] = regs[a as usize] ^ regs[b as usize],
                Step::EqTable(d, b, n) => {
                    let t = eq_block(|u| if (u as usize) < coords { regs[u as usize] } else { E::ZERO }, b as u64, n as u64);
                    regs[d as usize..d as usize + t.len()].copy_from_slice(&t);
                }
                Step::MonoTable(d, b, n) => {
                    let t = mono_block(|u| if (u as usize) < coords { regs[u as usize] } else { E::ZERO }, b as u64, n as u64);
                    regs[d as usize..d as usize + t.len()].copy_from_slice(&t);
                }
            }
        }
        self.out.map(|r| regs[r as usize])
    }
}

#[test]
fn repeated_operand_releases_one_register() {
    // The square reuses the sum's register. The next addition must leave it live.
    let ins = vec![Ins::Add(0, 1), Ins::Mul(4, 4), Ins::Add(0, 0)];
    let tape = Tape::new(ins, Vec::new(), 2, [5, 6]).unwrap();
    assert_eq!(tape.regs, 6);
    assert_eq!(tape.replay(&mut Vec::new(), &[E::ONE, E::ZERO]), [E::ONE, E::ZERO]);
}

/// Why `sp_refusal` refused a key (its code, `Dsig.Sheetpan.KeyWeightC.refusal`).
fn refused(code: u64, spec: &UnifiedStepSpec, zw: usize) -> String {
    let regions = spec.word_regions.len() + spec.binext_regions.len();
    let (r, l, p) = spec.link_dims();
    let why = match code {
        1 => "a table of other than 27 or 28 variables".to_string(),
        2 => format!("{regions} regions, past 128"),
        3 => format!("an outer point of {} variables, past 31", spec.max_outer_vars()),
        4 => format!("link dimensions of {} in all, past 43", r + l + p),
        5 => match &spec.transcript {
            // The ladder's binary powers index the stream words of the key's whole tape,
            // sixteen words a permutation call.
            Some(t) if (16..=18).contains(&zw) => format!(
                "a transcript of {} permutation calls, past the {} that a ladder of {zw} transcript powers indexes",
                t.t_calls,
                1usize << (zw - 4)
            ),
            _ => format!("a transcript ladder of {zw}, outside 16 to 18"),
        },
        6 => "a squeeze wider than its 16 powers".to_string(),
        7 => "an FFT other than 10 final and 13 folded variables".to_string(),
        8 => "a word region whose segment is not 6 + word + lane variables".to_string(),
        9 => "an extension region whose segment is not 9 + slot + lane variables within the table".to_string(),
        10 => "FFT segments of the wrong size".to_string(),
        _ => "more than 8 prior claims".to_string(),
    };
    format!("outside the envelope the line degree is proved in: {why} (links {}, regions {regions})", r + l + p)
}

/// The query coordinates followed by the alpha, transcript and squeeze ladders.
fn point_of(coords: &[E], ladders: &Ladders<'_>) -> Vec<E> {
    let mut p = coords.to_vec();
    p.extend_from_slice(ladders.alpha);
    p.extend_from_slice(ladders.zeta);
    p.extend_from_slice(ladders.squeeze);
    p
}

/// A registered key encoded for the compiled `KeyWeight` ([`encode`]), admitted by `sp_small`
/// and drawing `nq` query coordinates, with a transcript ladder of `zw` coordinates, and the
/// steps of its evaluation.
pub(crate) struct Code {
    tape: Tape,
    evaluations: AtomicUsize,
    nq: usize,
    zw: usize,
}

impl Code {
    /// The encoding of `(layout, spec)`, if `sp_small` admits it, its draws (`Key.draws`)
    /// are `nq` and the transcript ladder `zw` is below 256: `PanZk.Zkvm.KeyWeightCSound.compiled_eq`
    /// makes the two exports `KeyWeight`'s for such keys (`KeyWeightCSound.small_sound`). And
    /// `sp_refusal` must be zero: the key is inside the envelope the cycle's line degree is
    /// proved in (`PanZk.Zkvm.KeyWeightCSound.fits_sound`: `Key.Fits compact`).
    /// Records the steps of `sp_correction` and `sp_weight`, and refuses the key unless
    /// replaying them at a point drawn from the key gives what the compiled code computes there
    /// directly. Neither run needs the other, so they are made side by side. `priors` is how many prior claims the key's unified argument takes
    /// (`UnifiedStepCo::prior_claims`); their scales precede the regions'.
    pub(crate) fn new(
        layout: &Layout,
        spec: &UnifiedStepSpec,
        priors: usize,
        nq: usize,
        zw: usize,
    ) -> Result<Self, String> {
        if zw >= 256 {
            return Err("the transcript ladder is wider than the proof covers".into());
        }
        let words = encode(layout, spec, priors)?;
        let coords = nq + 8 + zw + 16;
        // SAFETY (every call below): the compiled code reaches `c` only through the
        // operations above, each given `at`; `c` is not otherwise used until the calls return.
        let run = |arena: &mut Arena| {
            let mut c = Cx { arena, words: &words };
            let at = &mut c as *mut Cx<'_> as usize as u64;
            unsafe { [sp_correction(at, nq as u64, zw as u64), sp_weight(at, nq as u64, zw as u64)] }
        };
        {
            let mut c = Cx { arena: &mut Arena::default(), words: &words };
            let at = &mut c as *mut Cx<'_> as usize as u64;
            if unsafe { sp_small(at) } != 1 {
                return Err("the key is outside the bounds the compiled weight is proved under".into());
            }
            if unsafe { sp_draws(at, nq as u64) } != 1 {
                return Err("the query draws a different number of coordinates".into());
            }
            let refusal = unsafe { sp_refusal(at, zw as u64) };
            if refusal != 0 {
                return Err(refused(refusal, spec, zw));
            }
        }
        let mut rng = dsig_field::rng::SplitMix64::new(words.iter().fold(0x6b77, |h, &w| (h ^ w).wrapping_mul(0x9e37_79b9_7f4a_7c15)));
        let point: Vec<E> = (0..coords).map(|_| E(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect();
        let (tape, direct) = dsig_field::par::join(
            || {
                let mut arena = Arena::default();
                arena.reset(&[], coords, true);
                let out = run(&mut arena);
                let (ins, consts) = arena.rec.take().ok_or("recording ended early")?;
                Tape::new(ins, consts, coords, out)
            },
            || {
                let mut arena = Arena::default();
                arena.reset(&point, coords, false);
                run(&mut arena).map(|h| arena.get(h))
            },
        );
        let tape = tape?;
        if dsig_slab::slab::trace_enabled() {
            let products = tape.steps.iter().filter(|s| matches!(s, Step::Mul(..))).count();
            eprintln!(
                "[cycle] key weight tape: {} steps ({products} products), {} registers, {coords} coordinates",
                tape.steps.len(),
                tape.regs
            );
        }
        if tape.replay(&mut vec![], &point) != direct {
            return Err("the recorded evaluation differs from the compiled code".into());
        }
        Ok(Self { tape, nq, zw, evaluations: AtomicUsize::new(0) })
    }

    pub(crate) fn work(&self) -> [usize; 4] {
        let products = self.tape.steps.iter().filter(|s| matches!(s, Step::Mul(..))).count();
        [self.tape.steps.len(), products, self.tape.regs, self.evaluations.load(Ordering::Relaxed)]
    }

    /// `[correction, weight]` of the key at the query coordinates `coords` and the ladders:
    /// `KeyWeight.Key.correction` and `Key.weight` at `Key.point`. `regs` is scratch space
    /// reused across calls.
    pub(crate) fn evaluate(&self, regs: &mut Vec<E>, coords: &[E], ladders: Ladders<'_>) -> Result<[E; 2], String> {
        if coords.len() != self.nq || ladders.zeta.len() != self.zw {
            return Err("the query draws a different number of coordinates".into());
        }
        self.evaluations.fetch_add(1, Ordering::Relaxed);
        Ok(self.tape.replay(regs, &point_of(coords, &ladders)))
    }
}

/// A lane reference as tag, sign, magnitude.
fn lane(out: &mut Vec<u64>, l: LaneRef) {
    let signed = |tag: u64, d: i32| [tag, (d < 0) as u64, d.unsigned_abs() as u64];
    out.extend(match l {
        LaneRef::Same => [0, 0, 0],
        LaneRef::Shift(d) => signed(1, d),
        LaneRef::Child(d) => signed(2, d),
        LaneRef::Stride4(d) => signed(3, d),
        LaneRef::Fixed(f) => [4, 0, f as u64],
    });
}

/// Records of fixed size, appended after the header; each returns its own words, and
/// `lists` the variable parts it points to.
struct Enc {
    out: Vec<u64>,
}

impl Enc {
    /// Reserve `n` words and return their offset.
    fn alloc(&mut self, n: usize) -> usize {
        let at = self.out.len();
        self.out.resize(at + n, 0);
        at
    }
    /// Write `count, offset` at `at` for `n` records of `size` words filled by `fill`.
    fn list<T>(&mut self, at: usize, items: &[T], size: usize, mut fill: impl FnMut(&mut Self, usize, &T)) {
        let base = self.alloc(items.len() * size);
        self.out[at] = items.len() as u64;
        self.out[at + 1] = base as u64;
        for (i, item) in items.iter().enumerate() {
            fill(self, base + size * i, item);
        }
    }
    fn set(&mut self, at: usize, ws: &[u64]) {
        self.out[at..at + ws.len()].copy_from_slice(ws);
    }
}

/// The encoding `KeyWeightC` reads of a registered key: the layout and the spec, with the FFT,
/// transcript and squeeze schedules present and no lookup or ring Frobenius schedule, and the
/// count of the key's prior claims (word 43).
fn encode(layout: &Layout, spec: &UnifiedStepSpec, priors: usize) -> Result<Vec<u64>, String> {
    if spec.bshout.is_some() || spec.ring_frob.is_some() {
        return Err("a lifted key has no lookup or ring Frobenius schedule".into());
    }
    let (Some(fft), Some(tr), Some(sq)) = (&spec.fft_gkr, &spec.transcript, &spec.squeeze) else {
        return Err("a lifted key has FFT, transcript and squeeze schedules".into());
    };
    let mut e = Enc { out: vec![0; 44] };
    e.out[0] = layout.bit_vars() as u64;
    e.out[43] = priors as u64;
    e.list(1, layout.segments(), 2, |e, at, s| e.set(at, &[s.vars as u64, s.offset as u64]));
    e.list(3, &spec.word_regions, 6, |e, at, r| {
        e.set(at, &[r.seg.0 as u64, r.lane_vars as u64, r.word_vars as u64, r.min_row_vars as u64]);
        e.list(at + 4, &r.rows, 18, |e, at, row| {
            e.set(at, &[row.active_start as u64, row.active_count as u64]);
            for (k, side) in [&row.a, &row.b, &row.c].into_iter().enumerate() {
                let s = at + 2 + 3 * k;
                e.out[s + 2] = side.constant;
                e.list(s, &side.terms, 5, |e, at, t| {
                    let mut w = vec![t.word_idx as u64, t.op.pack() as u64];
                    lane(&mut w, t.lane_ref);
                    e.set(at, &w);
                });
            }
            if let Some(bc) = row.b_cross {
                e.set(at + 11, &[
                    1,
                    bc.seg.0 as u64,
                    bc.word_idx as u64,
                    bc.word_vars as u64,
                    bc.lane_vars as u64,
                    bc.lane_base as u64,
                    bc.op.pack() as u64,
                ]);
            }
        });
    });
    e.list(5, &spec.binext_regions, 10, |e, at, r| {
        let end = (r.tail_lane_end != usize::MAX) as u64;
        e.set(at, &[
            r.seg.0 as u64,
            r.lane_vars as u64,
            r.slot_vars as u64,
            r.packed_gf64_slots,
            r.min_row_vars as u64,
            r.tail_lane_start as u64,
            end,
            if end == 1 { r.tail_lane_end as u64 } else { 0 },
        ]);
        e.list(at + 8, &r.rows, 23, |e, at, row| {
            e.set(at, &[row.active_start as u64, row.active_count as u64]);
            for (k, side) in [&row.a, &row.b, &row.c].into_iter().enumerate() {
                let s = at + 2 + 7 * k;
                e.set(s + 2, &side.constant.0.map(|g| g.0));
                e.list(s, &side.terms, 7, |e, at, t| {
                    let mut w = vec![t.slot as u64, t.frob as u64];
                    lane(&mut w, t.lane_ref);
                    w.extend([t.gf64_word.is_some() as u64, t.gf64_word.unwrap_or(0) as u64]);
                    e.set(at, &w);
                });
            }
        });
    });
    e.list(7, &spec.link_ranges, 9, |e, at, r| {
        e.set(at, &[
            r.src_seg.0 as u64,
            r.src_word_base as u64,
            r.src_stride_log as u64,
            r.dst_seg.0 as u64,
            r.dst_word_base as u64,
            r.dst_stride_log as u64,
            r.count as u64,
        ]);
        e.list(at + 7, &r.word_pairs, 2, |e, at, &(s, d)| e.set(at, &[s as u64, d as u64]));
    });
    e.list(9, &spec.link_triples, 12, |e, at, r| {
        e.set(at, &[
            r.a_seg.0 as u64,
            r.a_word_base as u64,
            r.a_stride_log as u64,
            r.b_seg.0 as u64,
            r.b_word_base as u64,
            r.b_stride_log as u64,
            r.c_seg.0 as u64,
            r.c_word_base as u64,
            r.c_stride_log as u64,
            r.count as u64,
        ]);
        e.list(at + 10, &r.word_triples, 3, |e, at, &(a, b, c)| e.set(at, &[a as u64, b as u64, c as u64]));
    });
    e.list(11, &spec.dynamic_positions, 1, |e, at, &p| e.out[at] = p as u64);
    e.set(13, &spec.min_link_dims.map(|m| m as u64));
    e.set(16, &[
        (fft.order == CodewordOrder::Tuple) as u64,
        fft.final_vars as u64,
        fft.log_inv_rate as u64,
        fft.batch_vars as u64,
        fft.cw_seg.0 as u64,
        fft.coeffs_seg.0 as u64,
        fft.coeffs_sub as u64,
    ]);
    e.set(23, &[tr.keccak_seg.0 as u64, tr.t_calls as u64]);
    e.list(25, &tr.pad_runs, 4, |e, at, r| {
        e.set(at, &[r.p_start as u64, r.p_stride as u64, r.count as u64, r.k_words as u64]);
    });
    e.list(27, &tr.const_runs, 3, |e, at, (base, ws)| {
        e.out[at] = *base as u64;
        e.list(at + 1, ws, 1, |e, at, &w| e.out[at] = w);
    });
    if let Some(t) = &tr.const_words_table {
        e.set(29, &[1, t.seg.0 as u64, t.base_word as u64]);
        e.list(32, &t.entries, 4, |e, at, en| {
            e.set(at, &[en.word_offset as u64, en.word_len as u64]);
            e.list(at + 2, &en.occurrences, 3, |e, at, &(s, st, c)| e.set(at, &[s as u64, st as u64, c as u64]));
        });
    }
    e.list(34, &tr.witness_spans, 8, |e, at, s| {
        let (slots, elems) = match s.elem_kind {
            WitnessElemKind::RawWords { num_words } => (0, num_words),
            WitnessElemKind::BinExtSlots { num_exts } => (1, num_exts),
        };
        e.set(at, &[
            s.stream_word_offset as u64,
            s.seg.0 as u64,
            s.base_word as u64,
            s.stride_words as u64,
            s.count as u64,
            s.stream_word_stride as u64,
            slots,
            elems as u64,
        ]);
    });
    e.list(36, &tr.restarts, 1, |e, at, &p| e.out[at] = p as u64);
    e.out[38] = sq.keccak_seg.0 as u64;
    e.list(39, &sq.call_runs, 5, |e, at, r| {
        e.set(at, &[
            r.p_start as u64,
            r.p_stride as u64,
            r.count as u64,
            r.used_words as u64,
            r.sqz_word_offset as u64,
        ]);
    });
    e.list(41, &sq.dst_spans, 7, |e, at, d| {
        e.set(at, &[
            d.sqz_word_offset as u64,
            d.sqz_word_stride as u64,
            d.seg.0 as u64,
            d.base_word as u64,
            d.stride_words as u64,
            d.count as u64,
            d.elem_words as u64,
        ]);
    });
    Ok(e.out)
}
