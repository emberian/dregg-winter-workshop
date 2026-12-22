//! `Dsig.Verifier.WiringC.receive` in Rust ([`super`]'s module documentation has the terms).
//!
//! [`Program::new`] reads a wiring statement's words once (`WiringC`'s module documentation fixes
//! their layout) into the sums its weight and target are made of. A record of a copy list, or one
//! port of a family's instance, is `eq(r_{>= 6}, k)` times a run of bits
//! `sum_{b < len} eq(r_{< 6}, b0 + b) eq(rho, p + b)`; a run inside a unit of `2^g` bits is
//! `eq(rho_{>= g}, p >> g)` times a sum over the unit's bits that depends only on the run's *shape*
//! (`g`, its offset in the unit, `b0`, `len`). So a weight is, by block and shape, that sum times a
//! [`super::bands`] group over records and units, and one evaluation serves every touched block:
//! each position lies in one of them, whose own point it is read at.
use std::collections::HashMap;

use dsig_binfield::{BinTranscript, ChallengeField};
use dsig_binfield::poly::{WordBitMap, eq_table};
use dsig_field::par;

use super::bands::{Bands, Builder};
use super::{Eq, clog, eq_at, strided_side};
use crate::hidden::Algebra;
use crate::intmul::MulField;
use crate::intmul_lean::{Arena, ONE_H};

/// The statement's words, zero past their end (as the compiled code reads them).
#[derive(Clone, Copy)]
struct Words<'w>(&'w [u64]);

impl Words<'_> {
    #[inline(always)]
    fn get(&self, i: usize) -> u64 {
        self.0.get(i).copied().unwrap_or(0)
    }
}

/// The statement's header: the nine counts and the offsets of the record lists.
struct Header {
    n: u64,
    cnt: [u64; 9],
    /// The first record of each of the nine lists.
    at: [usize; 9],
    families: u64,
    /// The first family record.
    families_at: usize,
}

/// Words of one record of each of the nine lists.
const RECORD: [u64; 9] = [2, 2, 2, 2, 3, 3, 6, 4, 4];

/// The bound every offset of the words lies under for a statement this module reads: offsets are
/// then exact in `u64` and `usize`, as `WiringCWords.WordsOk` gives the compiled code.
const HALF: u64 = 1 << 63;

impl Header {
    /// `WiringC.wordsOk`: `None` when the compiled code refuses the words.
    fn read(w: Words<'_>) -> Option<Self> {
        let n = w.get(0);
        let cnt: [u64; 9] = core::array::from_fn(|k| w.get(1 + k));
        if n > 64 || cnt[..6].iter().any(|&c| c >= 1 << 32) || cnt[6..].iter().any(|&c| c >= 1 << 16) {
            return None;
        }
        let mut at = [0usize; 9];
        let mut o = 10u64;
        for k in 0..9 {
            at[k] = o as usize;
            o += RECORD[k] * cnt[k];
        }
        let (families, tables) = (w.get(o as usize), w.get(o as usize + 1));
        if families >= 1 << 16 || cnt[6] + cnt[7] + cnt[8] + families >= 1 << 16 || tables >= 1 << 10 {
            return None;
        }
        let h = Header { n, cnt, at, families, families_at: (o + 2 + 2 * tables) as usize };
        let inside = |at: u64, len: u64| at < HALF && len < HALF && at + len < HALF;
        let slices = (0..cnt[8]).all(|k| {
            let s = h.record(w, 8, k);
            inside(s[3], s[2])
        });
        let families = (0..families).all(|k| {
            let f = h.family(w, k);
            f[0] < 1 << 32 && f[6] < 1 << 32 && inside(f[7], 2 * f[6])
        });
        (slices && families).then_some(h)
    }

    /// Record `k` of list `list`, zero past its words.
    #[inline]
    fn record(&self, w: Words<'_>, list: usize, k: u64) -> [u64; 6] {
        let rs = RECORD[list];
        core::array::from_fn(|i| if (i as u64) < rs { w.get(self.at[list] + (rs * k) as usize + i) } else { 0 })
    }

    fn family(&self, w: Words<'_>, k: u64) -> [u64; 8] {
        core::array::from_fn(|i| w.get(self.families_at + 8 * k as usize + i))
    }

    fn legacy(&self) -> bool {
        self.cnt[2..].iter().all(|&c| c == 0) && self.families == 0
    }

    /// The instances and the run width of every item, in item order (`itemCountAt`,
    /// `itemWidthAt`): the six lists, then each strided copy, strided zero, slice and family.
    fn items(&self, w: Words<'_>) -> Vec<(u64, u64)> {
        let mut out: Vec<(u64, u64)> = (0..6).map(|j| (self.cnt[j], if j < 2 { 1 } else { 64 })).collect();
        out.extend((0..self.cnt[6]).map(|k| self.record(w, 6, k)).map(|s| (s[4], s[5])));
        out.extend((0..self.cnt[7]).map(|k| self.record(w, 7, k)).map(|s| (s[2], s[3])));
        out.extend((0..self.cnt[8]).map(|k| (self.record(w, 8, k)[2], 64)));
        out.extend((0..self.families).map(|k| self.family(w, k)).map(|f| {
            let records = if f[6] == 0 { 0 } else { f[0] << clog(f[6]) };
            (records, if f[1] == 0 { 0 } else { 64 })
        }));
        out
    }
}

/// Whether the words are ones a receiver reads (`WiringC.wordsOk`).
pub(crate) fn words_ok(words: &[u64]) -> bool {
    Header::read(Words(words)).is_some()
}

/// Where the items lie in the constraint index space, by item (`WiringSpec.Wiring.plan`): by
/// variables descending and in item order among equals, each at the running cursor; `None` for an
/// item that is not a block. With them the space's variables `mu` (`WiringC.muOf`); `None` when the
/// blocks cannot be placed.
#[allow(clippy::type_complexity)]
fn place(items: &[(u64, u64)]) -> Option<(Vec<Option<(u32, u32, u64)>>, u32)> {
    let mut order: Vec<(u32, usize)> = Vec::new();
    let mut size = 0u64;
    for (j, &(count, width)) in items.iter().enumerate() {
        if count == 0 || width == 0 {
            continue;
        }
        let vars = clog(width) + clog(count);
        if vars > 62 || size + (1 << vars) > HALF {
            return None;
        }
        size += 1 << vars;
        order.push((vars, j));
    }
    order.sort_by_key(|&(vars, _)| core::cmp::Reverse(vars));
    let mut out = vec![None; items.len()];
    let mut cursor = 0u64;
    for (vars, j) in order {
        out[j] = Some((clog(items[j].1), clog(items[j].0), cursor));
        cursor += 1 << vars;
    }
    Some((out, clog(size.max(1))))
}

/// A run's shape in a touched block: units of `2^g` bits, the run's offset in its unit, the first
/// index bit `b0` and the length.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Shape {
    block: u32,
    g: u8,
    off: u8,
    b0: u8,
    len: u8,
}

/// A strided side: `hi(base) sum_{k < count} sum_{b < width} eq(r, k) eq(r, b) eq(rho, start + k
/// stride + b)`, its block of the index space having `bv` bit and `kv` instance variables.
#[derive(Clone, Copy, Debug)]
struct Strided {
    block: u32,
    bv: u32,
    kv: u32,
    base: u64,
    start: u64,
    stride: u64,
    count: u64,
    width: u64,
}

/// A value of the target: the bits of `value` on record `k` (an index of `r_{>= 6}`), read from the
/// statement's word `at`.
#[derive(Clone, Copy, Debug)]
struct Value {
    k: u64,
    value: u64,
    at: usize,
}

/// A wiring statement ready to evaluate at any challenges.
#[derive(Clone, Debug)]
pub(crate) struct Program {
    /// The table's variables.
    n: u32,
    mu: u32,
    /// The touched blocks: offset and variables.
    blocks: Vec<(u64, u32)>,
    bands: Bands,
    /// The group of single bits, by block.
    bits: Vec<Option<u32>>,
    /// The group of each shape.
    shapes: Vec<(Shape, u32)>,
    strided: Vec<Strided>,
    /// The bits of `r`'s index space fixed to one.
    ones: Vec<u64>,
    /// By word.
    values: Vec<Value>,
}

/// The axis of `r`; block `i`'s point is axis `1 + i`.
const R: u32 = 0;

struct Compiler {
    /// The blocks by offset: `(offset, end, index)`.
    sorted: Vec<(u64, u64, u32)>,
    last: usize,
    out: Builder,
    bits: Vec<Option<u32>>,
    shapes: Vec<(Shape, u32)>,
    ids: HashMap<Shape, u32>,
    recent: Option<(Shape, u32)>,
}

impl Compiler {
    /// The touched blocks that meet the bits `lo ..= hi`.
    fn meeting(&mut self, lo: u64, hi: u64) -> core::ops::Range<usize> {
        if let Some(&(start, end, _)) = self.sorted.get(self.last)
            && start <= lo
            && hi < end
        {
            return self.last..self.last + 1;
        }
        let first = self.sorted.partition_point(|&(_, end, _)| end <= lo);
        let past = self.sorted.partition_point(|&(start, _, _)| start <= hi).max(first);
        if past > first {
            self.last = first;
        }
        first..past
    }

    fn group(&mut self, shape: Shape) -> u32 {
        if let Some((s, g)) = self.recent
            && s == shape
        {
            return g;
        }
        let (out, shapes) = (&mut self.out, &mut self.shapes);
        let g = *self.ids.entry(shape).or_insert_with(|| {
            let g = out.group();
            shapes.push((shape, g));
            g
        });
        self.recent = Some((shape, g));
        g
    }

    /// A single bit: index `k` of the whole of `r` against position `p`.
    fn bit(&mut self, k: u64, p: u64) {
        for j in self.meeting(p, p) {
            let block = self.sorted[j].2;
            let out = &mut self.out;
            let g = *self.bits[block as usize].get_or_insert_with(|| out.group());
            self.out.progression(g, (R, 0), 0, k, (1 + block, 0), p, 1, 1);
        }
    }

    /// `sum_{i < count}` of records `k + i 2^(window - 6)` (indices of `r_{>= 6}`), each the run of
    /// `len` bits from position `p + i step`. `step` is a multiple of the unit the run is read in:
    /// 64 bits, or the step itself when it is a smaller power of two that holds the run.
    #[allow(clippy::too_many_arguments)]
    fn runs(&mut self, window: u32, k: u64, p: u64, step: u64, len: u64, count: u64) {
        if count == 0 || len == 0 {
            return;
        }
        let step = if count == 1 { 64 } else { step };
        let g = if step & 63 == 0 { 6 } else { step.trailing_zeros() };
        let off = p & ((1 << g) - 1);
        if off + len > 1 << g {
            // The run leaves its unit: record by record, each cut where its word ends.
            for i in 0..count {
                let (k, p) = (k + (i << (window - 6)), p + i * step);
                let first = len.min(64 - (p & 63));
                self.piece(6, k, p, 0, first);
                self.piece(6, k, p + first, first, len - first);
            }
            return;
        }
        for j in self.meeting(p, p + (count - 1) * step + len - 1) {
            let block = self.sorted[j].2;
            let group = self.group(Shape { block, g: g as u8, off: off as u8, b0: 0, len: len as u8 });
            self.out.progression(group, (R, 6), window, k, (1 + block, g), p >> g, step >> g, count);
        }
    }

    /// One run of `len` bits inside a word, its first index bit `b0`.
    fn piece(&mut self, window: u32, k: u64, p: u64, b0: u64, len: u64) {
        if len == 0 {
            return;
        }
        for j in self.meeting(p, p + len - 1) {
            let block = self.sorted[j].2;
            let group = self.group(Shape { block, g: 6, off: (p & 63) as u8, b0: b0 as u8, len: len as u8 });
            self.out.progression(group, (R, 6), window, k, (1 + block, 6), p >> 6, 1, 1);
        }
    }

    /// One side of a copy list: records `k0 ..`, `at(k)` record `k`'s position and length.
    /// Consecutive records whose positions keep one step of a power of two that holds their
    /// common run are one progression.
    fn side(&mut self, k0: u64, count: u64, at: impl Fn(u64) -> (u64, u64)) {
        let holds = |step: u64, p: u64, len: u64| {
            let g = step.trailing_zeros().min(6);
            step.is_power_of_two() && (p & ((1 << g) - 1)) + len <= 1 << g
        };
        let mut k = 0;
        while k < count {
            let (p, len) = at(k);
            let mut m = 1;
            let mut step = 64;
            if k + 1 < count {
                let (q, l) = at(k + 1);
                if q > p && l == len && holds(q - p, p, len) {
                    (m, step) = (2, q - p);
                    while k + m < count && at(k + m) == (p + m * step, len) {
                        m += 1;
                    }
                }
            }
            self.runs(6, k0 + k, p, step, len, m);
            k += m;
        }
    }

    /// Family `f` with its block at `base`; port `p`'s offset and stride from `port`.
    fn family(&mut self, f: [u64; 8], base: u64, port: impl Fn(u64) -> (u64, u64)) {
        let [n, w, gs, gd, d0, pq, ports, _] = f;
        let window = 6 + clog(ports);
        let k0 = base >> 6;
        for p in 0..ports {
            let (off, stride) = port(p);
            if stride == 0 {
                self.broadcast(window, k0 + p, off << gs, w, n);
            } else {
                self.runs(window, k0 + p, off << gs, stride << gs, w, n);
            }
        }
        for i in 0..n {
            self.runs(6, k0 + (i << (window - 6)), (d0 + (i << pq)) << gd, 1 << gd, w, ports);
        }
    }

    /// `count` records that all name the run of `len` bits from `p`.
    fn broadcast(&mut self, window: u32, k: u64, p: u64, len: u64, count: u64) {
        let first = len.min(64 - (p & 63));
        for (b0, p, len) in [(0, p, first), (first, p + first, len - first)] {
            if len == 0 {
                continue;
            }
            for j in self.meeting(p, p + len - 1) {
                let block = self.sorted[j].2;
                let group = self.group(Shape { block, g: 6, off: (p & 63) as u8, b0: b0 as u8, len: len as u8 });
                self.out.progression(group, (R, 6), window, k, (1 + block, 6), p >> 6, 0, count);
            }
        }
    }
}

impl Program {
    /// The program of the statement `w` whose touched blocks, `nb` pairs of an offset and its
    /// variables, start at word `bw`; `None` when the receiver refuses the words
    /// (`WiringC.wordsOk`, `WiringC.recvOk`) or a position passes the table (which
    /// `Wiring::validate_bounds` refuses before any receiver runs).
    pub(crate) fn new(words: &[u64], bw: u64, nb: u64) -> Option<Self> {
        let w = Words(words);
        let h = Header::read(w)?;
        if h.n >= 64 || nb >= 1 << 32 || nb > words.len() as u64 {
            return None;
        }
        let blocks: Vec<(u64, u32)> = (0..nb as usize).map(|i| (w.get(bw as usize + 2 * i), w.get(bw as usize + 2 * i + 1))).map(|(o, v)| (o, v.min(64) as u32)).collect();
        if blocks.iter().any(|&(_, v)| u64::from(v) > h.n) {
            return None;
        }
        let size = 1u64 << h.n;
        // A block's point holds the bits of `offset >> vars`: it is the aligned block there.
        let mut sorted: Vec<(u64, u64, u32)> = Vec::with_capacity(blocks.len());
        for (i, &(off, vars)) in blocks.iter().enumerate() {
            let start = (off >> vars) << vars;
            if start >= size {
                return None;
            }
            sorted.push((start, start + (1 << vars), i as u32));
        }
        sorted.sort_unstable();
        if sorted.windows(2).any(|p| p[0].1 > p[1].0) {
            return None;
        }
        let mut c = Compiler {
            sorted,
            last: 0,
            out: Builder::default(),
            bits: vec![None; blocks.len()],
            shapes: Vec::new(),
            ids: HashMap::new(),
            recent: None,
        };
        let (mut strided, mut ones, mut values) = (Vec::new(), Vec::new(), Vec::new());
        let inside = |p: u64, len: u64| p < size && len <= size && p + len <= size;
        // Every bit of `count` runs of `width` from `start`, `stride` apart, lies in the table.
        let spans = |start: u64, stride: u64, count: u64, width: u64| {
            count == 0
                || width == 0
                || (count - 1).checked_mul(stride).and_then(|s| s.checked_add(start)).and_then(|s| s.checked_add(width)).is_some_and(|e| e <= size)
        };
        let mu;
        if h.legacy() {
            mu = clog(h.cnt[0] + h.cnt[1]);
            for k in 0..h.cnt[0] {
                let [p, q, ..] = h.record(w, 0, k);
                if !inside(p, 1) || !inside(q, 1) {
                    return None;
                }
                c.bit(k, p);
                c.bit(k, q);
            }
            for k in 0..h.cnt[1] {
                let [p, one, ..] = h.record(w, 1, k);
                if !inside(p, 1) {
                    return None;
                }
                c.bit(h.cnt[0] + k, p);
                if one != 0 {
                    ones.push(h.cnt[0] + k);
                }
            }
        } else {
            let items = h.items(w);
            let (placed, m) = place(&items)?;
            mu = m;
            let base = |j: usize| placed[j].map_or(0, |(_, _, base)| base);
            for k in 0..h.cnt[0] {
                let [p, q, ..] = h.record(w, 0, k);
                if !inside(p, 1) || !inside(q, 1) {
                    return None;
                }
                c.bit(base(0) + k, p);
                c.bit(base(0) + k, q);
            }
            for k in 0..h.cnt[1] {
                let [p, one, ..] = h.record(w, 1, k);
                if !inside(p, 1) {
                    return None;
                }
                c.bit(base(1) + k, p);
                if one != 0 {
                    ones.push(base(1) + k);
                }
            }
            let table = size >> 6;
            // The word lists, then the lists of runs: a side is a word of the record, in words or bits.
            for (list, sides, by_word) in [(2, 2, true), (3, 1, true), (4, 2, false), (5, 1, false)] {
                let (rs, first, count) = (RECORD[list] as usize, h.at[list], h.cnt[list]);
                let ok = (0..count as usize).all(|k| {
                    (0..sides).all(|e| {
                        let x = w.get(first + rs * k + e);
                        if by_word { x < table } else { (1..=64).contains(&w.get(first + rs * k + 2)) && inside(x, w.get(first + rs * k + 2)) }
                    })
                });
                if !ok {
                    return None;
                }
                for e in 0..sides {
                    c.side(base(list) >> 6, count, |k| {
                        let o = first + rs * k as usize;
                        if by_word { (w.get(o + e) << 6, 64) } else { (w.get(o + e), w.get(o + 2)) }
                    });
                }
                if list == 3 || list == 5 {
                    values.extend((0..count).map(|k| {
                        let at = first + rs * k as usize + 1;
                        let mask = if list == 3 { u64::MAX } else { u64::MAX >> (64 - w.get(at + 1)) };
                        Value { k: (base(list) >> 6) + k, value: w.get(at) & mask, at }
                    }));
                }
            }
            let mut j = 6;
            let mut side = |c: &mut Compiler, j: usize, start: u64, stride: u64| -> Option<()> {
                let (count, width) = items[j];
                let Some((bv, kv, base)) = placed[j] else { return Some(()) };
                if !spans(start, stride, count, width) {
                    return None;
                }
                for b in c.meeting(start, start + (count - 1) * stride + width - 1) {
                    strided.push(Strided { block: c.sorted[b].2, bv, kv, base, start, stride, count, width });
                }
                Some(())
            };
            for k in 0..h.cnt[6] {
                let [src, src_step, dst, dst_step, ..] = h.record(w, 6, k);
                side(&mut c, j, src, src_step)?;
                side(&mut c, j, dst, dst_step)?;
                j += 1;
            }
            for k in 0..h.cnt[7] {
                let [start, step, ..] = h.record(w, 7, k);
                side(&mut c, j, start, step)?;
                j += 1;
            }
            for k in 0..h.cnt[8] {
                let [start, step, count, at, ..] = h.record(w, 8, k);
                side(&mut c, j, (start >> 6) << 6, step.wrapping_mul(64))?;
                values.extend((0..count).map(|i| {
                    let at = (at + i) as usize;
                    Value { k: (base(j) >> 6) + i, value: w.get(at), at }
                }));
                j += 1;
            }
            for k in 0..h.families {
                let f @ [n, width, gs, gd, d0, pq, ports, at] = h.family(w, k);
                let port = |p: u64| (w.get((at + 2 * p) as usize), w.get((at + 2 * p + 1) as usize));
                if let Some((.., base)) = placed[j] {
                    // Every run of the family in the table, its shifts exact.
                    let unit = |x: u64, g: u64| if g < 64 && x <= (size - 1) >> g { Some(x << g) } else { None };
                    let ok = width <= 64
                        && (0..ports).all(|p| {
                            let (off, stride) = port(p);
                            let last = (n - 1).checked_mul(stride).and_then(|s| s.checked_add(off));
                            last.and_then(|x| unit(x, gs)).is_some_and(|x| inside(x, width))
                        })
                        && pq < 64
                        && (n - 1) <= u64::MAX >> pq
                        && ((n - 1) << pq).checked_add(d0).and_then(|x| x.checked_add(ports - 1)).and_then(|x| unit(x, gd)).is_some_and(|x| inside(x, width));
                    if !ok {
                        return None;
                    }
                    c.family(f, base, port);
                }
                j += 1;
            }
        }
        if mu >= 64 {
            return None;
        }
        let Compiler { out, bits, shapes, .. } = c;
        Some(Self { n: h.n as u32, mu, bands: out.finish(), bits, shapes, blocks, strided, ones, values })
    }

    /// The challenges `r` drawn before the shares.
    #[cfg(test)]
    pub(crate) fn mu(&self) -> usize {
        self.mu as usize
    }

    /// `W~(r, rho_B ‖ sel_B)` of every touched block at its own `rhos[B]`
    /// (`WiringC.evalAt false`).
    pub(crate) fn weights<E: ChallengeField>(&self, r: &[E], rhos: &[&[E]]) -> Vec<E> {
        let n = self.n as usize;
        let points: Vec<Vec<E>> = self
            .blocks
            .iter()
            .zip(rhos)
            .map(|(&(off, vars), rho)| {
                let sel = off >> vars;
                rho.iter().copied().chain((0..n - vars as usize).map(|u| if sel >> u & 1 == 1 { E::ONE } else { E::ZERO })).collect()
            })
            .collect();
        let axes: Vec<&[E]> = core::iter::once(r).chain(points.iter().map(|p| &p[..])).collect();
        let sums = self.bands.eval(&axes);
        let mut out = vec![E::ZERO; self.blocks.len()];
        for (block, g) in self.bits.iter().enumerate() {
            if let Some(g) = g {
                out[block] ^= sums[*g as usize];
            }
        }
        // A shape's sum over its unit's bits.
        let low = |axis: &[E], len: usize| eq_table(&(0..len).map(|i| axis.get(i).copied().unwrap_or(E::ZERO)).collect::<Vec<_>>());
        let er = low(r, 6);
        let mut tables: HashMap<(u32, u8), Vec<E>> = HashMap::new();
        for &(s, g) in &self.shapes {
            let ep = tables.entry((s.block, s.g)).or_insert_with(|| low(&points[s.block as usize], s.g as usize));
            let (b0, off, len) = (s.b0 as usize, s.off as usize, s.len as usize);
            out[s.block as usize] ^= E::dot(&er[b0..b0 + len], &ep[off..off + len]) * sums[g as usize];
        }
        let strided: Vec<E> = par::map_range(self.strided.len(), 1, |i| {
            let s = &self.strided[i];
            let vars = (s.bv + s.kv) as usize;
            let hi = eq_at(&r[vars..], s.base >> vars);
            hi * strided_side(&r[s.bv as usize..vars], &r[..s.bv as usize], &points[s.block as usize], s.start, s.stride, s.count, s.width)
        });
        for (s, v) in self.strided.iter().zip(strided) {
            out[s.block as usize] ^= v;
        }
        out
    }

    /// The value (an index of [`Self::target`]'s replacements) that the statement's word `at` fixes.
    pub(crate) fn value_at(&self, at: usize) -> Option<usize> {
        self.values.iter().position(|v| v.at == at)
    }

    /// The target at `r` (`WiringC.evalAt true`): the constraints that fix bits, each value `i` of
    /// `replaced` (whole words) in place of the one the program was made with.
    pub(crate) fn target<E: ChallengeField>(&self, replaced: &[(usize, u64)], r: &[E]) -> E {
        const PART: usize = 1 << 10;
        let mut out = E::ZERO;
        if !self.ones.is_empty() {
            let e = Eq::new(r);
            out = self.ones.iter().fold(out, |v, &k| v ^ e.at(k));
        }
        if self.values.is_empty() {
            return out;
        }
        let e = Eq::new(r.get(6..).unwrap_or(&[]));
        let low = eq_table(&(0..6).map(|i| r.get(i).copied().unwrap_or(E::ZERO)).collect::<Vec<_>>());
        let map = WordBitMap::new(low[..].try_into().expect("64 weights"));
        let term = |acc: E, k: u64, x: u64| if x == 0 { acc } else { acc ^ e.at(k) * map.eval(x) };
        let parts = par::map_range(self.values.len().div_ceil(PART), 1, |p| {
            self.values[p * PART..((p + 1) * PART).min(self.values.len())].iter().fold(E::ZERO, |acc, v| term(acc, v.k, v.value))
        });
        out = parts.into_iter().fold(out, |v, x| v ^ x);
        // The sum is linear in each value's bits.
        replaced.iter().fold(out, |acc, &(i, x)| term(acc, self.values[i].k, self.values[i].value ^ x))
    }

    /// The size of the program, for the trace.
    pub(crate) fn describe(&self) -> String {
        let (pieces, bands) = self.bands.size();
        format!("{pieces} pieces in {bands} bands, {} shapes, {} strided sides, {} blocks", self.shapes.len(), self.strided.len(), self.blocks.len())
    }
}

/// The wiring's part of a circuit's key: what its receiver needs of the constraints, whatever the
/// proof.
#[derive(Debug)]
pub(crate) struct WiringKey {
    /// The touched blocks (offset, variables) and the table's variables.
    pub(crate) blocks: Vec<(usize, usize)>,
    pub(crate) bit_vars: usize,
    /// The statement's words before the block list.
    pub(crate) words_before: usize,
    /// The words the header absorbs.
    pub(crate) header: Vec<u64>,
    program: Option<Program>,
}

impl WiringKey {
    /// The key of the statement `words` (`Wiring::receiver_words`).
    pub(crate) fn new(blocks: Vec<(usize, usize)>, bit_vars: usize, words_before: usize, header: Vec<u64>, words: &[u64]) -> Self {
        let program = Program::new(words, words_before as u64, blocks.len() as u64);
        Self { blocks, bit_vars, words_before, header, program }
    }

    /// The receiver's program; `None` when it refuses the statement.
    pub(crate) fn program(&self) -> Option<&Program> {
        self.program.as_ref()
    }
}

/// [`receive`] on a transcript: the point it drew (`r`, then each block's challenges) and each
/// block's value as the mode carries it; `None` when the evaluation failed (a statement or a check
/// refused, a proof of too few or too many values).
pub(crate) fn run<E: MulField, A: Algebra<E>>(
    alg: &mut A,
    tx: &mut BinTranscript,
    program: Option<&Program>,
    sent: &[E],
) -> Option<(Vec<E>, Vec<A::V>)> {
    let blocks = program?.blocks.len();
    let mut arena = Arena::new(alg, tx, crate::wiring_lean::LABELS, sent, &[]);
    let t = receive(program, &[], &mut arena);
    if arena.failed() || !arena.all_received() || t != arena.scratch().len() as u64 || (t as usize) < blocks {
        return None;
    }
    let handles = arena.scratch()[t as usize - blocks..].to_vec();
    let values = handles.into_iter().map(|h| arena.carried(h)).collect();
    let point = arena.point().to_vec();
    (!arena.failed()).then_some((point, values))
}

/// `WiringC.receive` on `arena`, from an empty scratch list and point: the token after it. The
/// draws, messages and checks are the Lean definition's, in its order; the scratch list ends with
/// each block's value.
pub(crate) fn receive<E: MulField, A: Algebra<E>>(program: Option<&Program>, replaced: &[(usize, u64)], arena: &mut Arena<'_, A, E>) -> u64 {
    arena.set_point([]);
    let Some(p) = program else { return arena.assert_zero(0, ONE_H) };
    let (mu, nb) = (p.mu as usize, p.blocks.len() as u64);
    let mut t = (0..mu).fold(0, |t, _| arena.draw(t));
    // The blocks' shares, whose sum is the target.
    let shares = t;
    t = arena.recv(t, 0, nb);
    let target = p.target(replaced, arena.point());
    let mut sum = arena.pubv(target);
    for i in 0..nb {
        let share = arena.entry(t, shares + i);
        sum = arena.add(sum, share);
    }
    t = arena.assert_zero(t, sum);
    // Per block its rounds from its share, then its value.
    let mut ends = Vec::with_capacity(p.blocks.len());
    for (i, &(_, vars)) in p.blocks.iter().enumerate() {
        let mut claim = arena.entry(t, shares + i as u64);
        for _ in 0..vars {
            let m = t;
            t = arena.recv(t, 1, 2);
            t = arena.draw(t);
            let (c0, c2, rho) = (arena.entry(t, m), arena.entry(t, m + 1), arena.entry(t, m + 2));
            claim = round_next(arena, claim, c0, c2, rho);
        }
        t = arena.recv(t, 2, 1);
        ends.push((claim, arena.entry(t, t - 1)));
    }
    if arena.failed() {
        return t;
    }
    // Every block's last claim is its value times the weight at its point.
    let point = arena.point().to_vec();
    let mut at = mu;
    let rhos: Vec<&[E]> = p
        .blocks
        .iter()
        .map(|&(_, vars)| {
            at += vars as usize;
            &point[at - vars as usize..at]
        })
        .collect();
    let weights = p.weights(&point[..mu], &rhos);
    for (&(claim, value), weight) in ends.iter().zip(weights) {
        let weight = arena.pubv(weight);
        t = arena.push(t, weight);
        let x = arena.mul(value, weight);
        let x = arena.add(claim, x);
        t = arena.assert_zero(t, x);
    }
    for &(_, value) in &ends {
        t = arena.push(t, value);
    }
    t
}

/// `p(r)` for the round `p = c0 + (claim + c2) X + c2 X^2` (`WiringC.roundNext`).
pub(crate) fn round_next<E: MulField, A: Algebra<E>>(arena: &mut Arena<'_, A, E>, claim: u64, c0: u64, c2: u64, r: u64) -> u64 {
    let a = arena.add(claim, c2);
    let b = arena.mul(r, c2);
    let ab = arena.add(a, b);
    let x = arena.mul(r, ab);
    arena.add(c0, x)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::layout::Layout;
    use crate::lean_arena::Arena as LeanArena;
    use crate::native::tests::rand;
    use crate::wiring::{CopyFamily, FixedWordSlice, StridedCopy, StridedZero, Wiring};
    use dsig_binfield::BinExt;
    use dsig_field::rng::XofRng;

    /// The program's challenges, weights and target against the compiled Lean evaluator's: at
    /// points of the whole table as one block, and of every touched block at its own.
    pub(crate) fn agrees_with_lean(layout: &Layout, w: &Wiring) {
        let mut rng = XofRng::from_seed([0x77; 32]);
        let n = layout.bit_vars();
        let (blocks, words, bw) = w.receiver_words(layout);
        let mut lean = LeanArena::<BinExt>::for_statement(words.clone());
        let mu = lean.mu().expect("placed");
        let r = rand(&mut rng, mu);
        let program = Program::new(&words, bw as u64, blocks.len() as u64).expect("a program");
        assert_eq!(program.mu(), mu);
        assert_eq!(Some(program.target(&[], &r)), lean.target(mu, &r), "the target");
        let points: Vec<Vec<BinExt>> = blocks.iter().map(|&(_, vars)| rand(&mut rng, vars)).collect();
        let weights = program.weights(&r, &points.iter().map(|p| &p[..]).collect::<Vec<_>>());
        for ((&(off, vars), rho), weight) in blocks.iter().zip(&points).zip(weights) {
            let sel = off >> vars;
            let whole: Vec<BinExt> =
                rho.iter().copied().chain((0..n - vars).map(|u| if sel >> u & 1 == 1 { BinExt::ONE } else { BinExt::ZERO })).collect();
            assert_eq!(Some(weight), lean.weight(mu, &r, &whole), "block {off} of {vars} variables");
        }
        let one = [&words[..bw], &[0, n as u64]].concat();
        let program = Program::new(&one, bw as u64, 1).expect("a program");
        let rho = rand(&mut rng, n);
        assert_eq!(Some(program.weights(&r, &[&rho])[0]), lean.weight(mu, &r, &rho), "the whole table");
        // Each value replaced is the statement with it.
        for i in (0..program.values.len()).take(5) {
            let mut moved = words.clone();
            let at = program.values[i].at;
            assert!(program.value_at(at).is_some());
            if program.values[i].value == moved[at] {
                moved[at] ^= 0x8000_0001;
                let mut lean = LeanArena::<BinExt>::for_statement(moved.clone());
                assert_eq!(Some(program.target(&[(i, moved[at])], &r)), lean.target(mu, &r), "value {i} replaced");
            }
        }
    }

    /// Random wirings of every kind of constraint, on layouts whose cover has blocks from a few bits
    /// up, with families of every unit and stride: what `Wiring::key` accepts evaluates as the
    /// compiled Lean does.
    #[test]
    fn random_wirings_evaluate_as_the_compiled_lean() {
        let mut rng = XofRng::from_seed([0x1d; 32]);
        let mut below = |n: usize| (rng.next_u64() % n.max(1) as u64) as usize;
        let layouts: [&[(&str, usize)]; 4] = [&[("a", 12), ("b", 12), ("c", 13)], &[("a", 9), ("b", 6), ("c", 7)], &[("a", 15)], &[("a", 7), ("b", 14)]];
        let (mut kept, mut families) = (0, 0);
        for case in 0..160 {
            let layout = Layout::new(layouts[case % 4]).unwrap();
            let (size, words) = (1usize << layout.bit_vars(), 1usize << (layout.bit_vars() - 6));
            let mut w = Wiring::default();
            let some = |below: &mut dyn FnMut(usize) -> usize, most: usize| if below(3) == 0 { 0 } else { 1 + below(most) };
            for _ in 0..some(&mut below, 9) {
                w.equal.push((below(size), below(size)));
            }
            for _ in 0..some(&mut below, 9) {
                w.fixed.push((below(size), below(2) == 1));
            }
            // Runs of consecutive words with breaks, as ports are wired.
            for _ in 0..some(&mut below, 12) {
                let (p, q, step) = (below(words), below(words), 1 << below(3));
                for i in 0..1 + below(90) {
                    if p + i * step < words && q + i < words {
                        w.word_copies.push((p + i * step, q + i));
                    }
                }
            }
            for _ in 0..some(&mut below, 5) {
                w.fixed_words.push((below(words), below(usize::MAX) as u64));
            }
            for _ in 0..some(&mut below, 12) {
                let (len, step) = (1 + below(64), [8, 32, 64, 96, 17][below(5)]);
                let (p, q) = (below(size), if below(2) == 0 { below(size) & !63 } else { below(size) });
                for i in 0..1 + below(80) {
                    if p + i * step + len <= size && q + i * 64 + len <= size {
                        w.subword_copies.push((p + i * step, q + i * 64, len as u8));
                    }
                }
            }
            for _ in 0..some(&mut below, 5) {
                let len = 1 + below(64);
                w.subword_fixed.push((below(size - 64), below(usize::MAX) as u64, len as u8));
            }
            for _ in 0..some(&mut below, 3) {
                let (count, bit_width) = (below(40), below(130));
                w.strided_copies.push(StridedCopy {
                    src_bit: below(size / 4),
                    src_stride: below(200),
                    dst_bit: below(size / 4),
                    dst_stride: [0, 64, 128, 192][below(4)],
                    count,
                    bit_width,
                });
                w.strided_zeros.push(StridedZero { start_bit: below(size / 2), stride: below(130), count: below(20), bit_width: below(70) });
                let values = (0..below(12)).map(|_| below(usize::MAX) as u64).collect();
                w.fixed_word_slices.push(FixedWordSlice { start_bit: below(words / 2) << 6, stride_words: below(4), values });
            }
            for _ in 0..some(&mut below, 6) {
                let (gs, gd) = ([5, 6, 6, 5, 3, 7, 0][below(7)], [5, 6, 6, 4, 8][below(5)]);
                let ports = 1 + below(20);
                let most = [90, 9, 9, 9][below(4)];
                let f = CopyFamily {
                    n: 1 + below(most),
                    w: 1 + below([1 << gs, 1 << gd, 64].into_iter().min().unwrap()),
                    gs,
                    gd,
                    ports: (0..ports).map(|_| (below(size >> gs >> 1), [0, 1, 2, 4, 3, 8, 11][below(7)])).collect(),
                    d0: below(size >> gd >> 1),
                    pq: below(6),
                };
                // One family out of the table refuses the wiring: keep the ones inside.
                let alone = Wiring { families: vec![f.clone()], ..Wiring::default() };
                if alone.key(true, &layout).is_ok() {
                    w.families.push(f);
                }
            }
            w.strided_copies.retain(|s| Wiring { strided_copies: vec![s.clone()], ..Wiring::default() }.key(true, &layout).is_ok());
            w.strided_zeros.retain(|s| Wiring { strided_zeros: vec![s.clone()], ..Wiring::default() }.key(true, &layout).is_ok());
            w.fixed_word_slices.retain(|s| Wiring { fixed_word_slices: vec![s.clone()], ..Wiring::default() }.key(true, &layout).is_ok());
            if w.key(true, &layout).is_err() {
                continue;
            }
            kept += 1;
            families += w.families.len();
            agrees_with_lean(&layout, &w);
        }
        assert!(kept > 150 && families > 100, "{kept} wirings, {families} families");
    }

    /// The words refused are those the compiled `wordsOk` refuses: every word of two statements
    /// changed to values around the bounds.
    #[test]
    fn words_are_refused_as_the_compiled_lean_refuses_them() {
        let fam: Vec<u64> = vec![
            12, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 640, 1, 2, 40, 2, 3, 8, 6, 8, 7, 7, 6, 3, 32, 5, 6, 40, 2, 3, 42, 2, 64, 6, 6, 50, 1, 2, 48, 5,
            7, 4, 0, 8, 2, 12, 4, 20, 1, 30, 0,
        ];
        let half = 1u64 << 63;
        for i in 0..fam.len() {
            for v in [0, 1, 64, 65, (1 << 10) - 1, 1 << 10, (1 << 16) - 2, (1 << 16) - 1, (1 << 32) - 1, 1 << 32, half - 7, half - 2, half, u64::MAX] {
                let mut w = fam.clone();
                w[i] = v;
                assert_eq!(words_ok(&w), crate::wiring_lean::words_ok(w.clone()), "word {i} = {v}");
            }
        }
    }
}
