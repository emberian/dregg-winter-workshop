//! `Dsig.Verifier.WordRowsC.receive` in Rust ([`super`]'s module documentation has the terms).
//!
//! [`Program::new`] reads a word system's statement once (`WordRowsC`'s module documentation fixes
//! its words) into the sums its step weight and constant offset are made of. A term of a flat row
//! is `eq(r_i, row) eq(rho_w, word)` times `side · kernel(shift)`, and there are few pairs of a side
//! and a shift: the weight is, by pair, that value times a [`super::bands`] group over rows and
//! words. A block's reference is, over the instances, one progression of words, times its
//! template's coefficient of that reference, which blocks of one template share.
use std::collections::HashMap;

use dsig_binfield::{BinTranscript, ChallengeField};
use dsig_binfield::poly::{WordBitMap, eq_table};
use dsig_field::par;

use super::bands::{Bands, Builder};
use super::wiring::round_next;
use super::{Eq, clog, eq_at, eq_below, stride_sum};
use crate::hidden::Algebra;
use crate::intmul::MulField;
use crate::intmul_lean::{Arena, Labels, ONE_H, ZERO_H};
use crate::word_ops::SplitRows;

/// The axes of the step weight: the rows' point `r_i` and the words' point `rho_w`.
const ROWS: u32 = 0;
const WORDS: u32 = 1;

/// The bound on every count and offset (`WordRowsC.big`).
const BIG: u64 = 1 << 40;

/// A block reference of more instances than this whose step is not a power of two (or of `2^18`
/// and more with any step) is summed by the carry automaton, which costs the same at any count.
const DIRECT: u64 = 1 << 7;

/// The words of one word system, read from word `at` on; zero past the end.
#[derive(Clone, Copy)]
struct Read<'w> {
    words: &'w [u64],
    at: usize,
}

impl Read<'_> {
    #[inline(always)]
    fn get(&self, i: u64) -> u64 {
        usize::try_from(i).ok().and_then(|i| self.at.checked_add(i)).and_then(|i| self.words.get(i)).copied().unwrap_or(0)
    }

    /// `WordRowsC.wordsOk`.
    fn ok(&self) -> bool {
        let rd = |i: u64| self.get(i);
        let (nw, ops, f, nb) = (rd(0), rd(1), rd(2), rd(3));
        if [ops, nb, rd(4), rd(6)].iter().any(|&x| x >= BIG) {
            return false;
        }
        let header = |a: u64, n: u64| a < BIG && n < BIG && (1..4).all(|k| rd(a + k) < BIG);
        let a = rd(5);
        if !header(a, f) {
            return false;
        }
        let (offs, terms) = (rd(a + 2), rd(a + 3));
        let sides = (0..3 * f).all(|s| {
            let (lo, hi) = (rd(offs + s), rd(offs + s + 1));
            lo <= hi && hi < BIG && (lo..hi).all(|k| rd(terms + 2 * k + 1) < ops && rd(terms + 2 * k) < nw)
        });
        sides
            && (0..nb).all(|b| {
                let r = rd(6) + 5 * b;
                let (count, refs, o_refs, a) = (rd(r), rd(r + 2), rd(r + 3), rd(r + 4));
                if count >= BIG || refs >= BIG || o_refs >= BIG || a >= BIG {
                    return false;
                }
                let n = rd(a);
                if !header(a, n) {
                    return false;
                }
                let (codes, entries) = (rd(a + 2), rd(a + 3));
                (0..refs).all(|c| {
                    let (lo, hi) = (rd(codes + c), rd(codes + c + 1));
                    let kind = rd(o_refs + 3 * c);
                    let (off, stride) = (rd(o_refs + 3 * c + 1), rd(o_refs + 3 * c + 2));
                    lo <= hi
                        && hi < BIG
                        && (lo..hi).all(|e| rd(entries + 3 * e) < n && rd(entries + 3 * e + 1) < 3 && rd(entries + 3 * e + 2) < ops)
                        && kind <= 1
                        && (kind == 1 || count == 0 || (off < nw && (count <= 1 || stride <= (nw - 1 - off) / (count - 1))))
                        && (refs <= c + 1 || rd(o_refs + 3 * c + 3) <= kind)
                })
            })
    }
}

/// `ShiftOp::src_bit` of the packed shift `op` (`WordRowsC.srcBit`): the source bit of `dst`.
fn src_bit(op: u64, dst: u64) -> Option<u64> {
    let (tag, s, hi) = (op % 256, op / 256 % 256, op / 65536);
    let lane = dst / 32 * 32;
    match tag {
        0 => (op == 0).then_some(dst),
        1 => (hi == 0 && dst >= s).then(|| dst - s),
        2 => (hi == 0 && dst + s < 64).then_some(dst + s),
        3 => (hi == 0).then(|| (dst + s.min(63)).min(63)),
        4 => (hi == 0).then(|| lane + (dst % 32 + s % 32) % 32),
        5 => (hi == 0).then(|| (dst + s % 64) % 64),
        6 => (hi == 0 && dst % 32 >= s).then(|| lane + dst % 32 - s),
        7 => (hi == 0 && dst % 32 + s < 32).then(|| lane + dst % 32 + s),
        8 => {
            if hi >= 8 || (dst >= 32) != (hi >> 1 & 1 == 1) {
                return None;
            }
            let (sll1, l) = (hi >> 2 & 1, dst % 32);
            (l >= sll1).then(|| (l - sll1 + s % 32) % 32 + 32 * (hi & 1))
        }
        128..=134 if op < 1 << 32 => {
            let period = 1 << (tag - 128);
            ((dst + 64 - op / 1048576 % 64) % period <= op / 67108864 % 64)
                .then(|| ((dst + op / 16384 % 64).min(63) + op / 256 % 64) % 64)
        }
        _ => None,
    }
}

/// An entry of a template's reference: its row, and its side and shift as `3 shift + side`.
type Entry = (u32, u32);

/// A block's template: its rows' constants and each reference's entries, shared by the blocks that
/// have them equal.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Template {
    /// Row variables.
    vars: u32,
    /// `(row, side, value)` of the constants that are not zero.
    consts: Vec<(u32, u32, u64)>,
    /// Per affine reference its entries.
    affine: Vec<Vec<Entry>>,
    /// The entries of the `.index` references.
    index: Vec<Entry>,
}

/// A block: its template, instances and row placement (`base` its first row).
#[derive(Clone, Copy, Debug)]
struct Block {
    template: u32,
    base: u64,
    count: u64,
    index_base: u64,
}

/// A block reference summed by the automaton, times the coefficient of its group.
#[derive(Clone, Copy, Debug)]
struct Wide {
    group: u32,
    template: u32,
    base: u64,
    off: u64,
    stride: u64,
    count: u64,
}

/// One word system ready to evaluate at any point.
#[derive(Clone, Debug)]
struct System {
    row_vars: u32,
    word_vars: u32,
    ops: Vec<u64>,
    bands: Bands,
    /// The group of each `3 shift + side` of the flat rows.
    flat: Vec<Option<u32>>,
    /// Constants of the flat rows: their row's index, side and value.
    consts: Vec<(u64, u32, u64)>,
    templates: Vec<Template>,
    /// Per template and affine reference, its group.
    groups: Vec<Vec<u32>>,
    blocks: Vec<Block>,
    wide: Vec<Wide>,
}

impl System {
    fn new(rd: Read<'_>) -> Option<Self> {
        if !rd.ok() {
            return None;
        }
        let (nw, nops, f, nb) = (rd.get(0), rd.get(1), rd.get(2), rd.get(3));
        // The placement (`WordRowsSpec.WordSys.placed`): the flat rows, then each block; by variables
        // descending and in order among equals.
        let mut order: Vec<(u32, u64)> = Vec::new();
        if f > 0 {
            order.push((clog(f), 0));
        }
        for b in 0..nb {
            let r = rd.get(6) + 5 * b;
            let (count, n) = (rd.get(r), rd.get(rd.get(r + 4)));
            if count != 0 && n != 0 {
                order.push((clog(n) + clog(count), 1 + b));
            }
        }
        let mut size = 0u64;
        for &(vars, _) in &order {
            if vars > 56 || size + (1 << vars) > 1 << 56 {
                return None;
            }
            size += 1 << vars;
        }
        order.sort_by_key(|&(vars, _)| core::cmp::Reverse(vars));
        let mut s = System {
            row_vars: clog(size),
            word_vars: clog(nw),
            ops: (0..nops).map(|o| rd.get(rd.get(4) + o)).collect(),
            bands: Bands::default(),
            flat: vec![None; 3 * nops as usize],
            consts: Vec::new(),
            templates: Vec::new(),
            groups: Vec::new(),
            blocks: Vec::new(),
            wide: Vec::new(),
        };
        let mut out = Builder::default();
        let mut known: HashMap<Template, u32> = HashMap::new();
        // Blocks that name one table of the words have one template.
        let mut by_table: HashMap<(u64, u64, u64), u32> = HashMap::new();
        let mut cursor = 0;
        for (vars, item) in order {
            let base = cursor;
            cursor += 1 << vars;
            if item == 0 {
                s.flat_rows(rd, f, base, &mut out);
                continue;
            }
            let r = rd.get(6) + 5 * (item - 1);
            let [count, index_base, refs, o_refs, a] = core::array::from_fn(|k| rd.get(r + k as u64));
            let id = match by_table.get(&(a, refs, o_refs)) {
                Some(&id) => id,
                None => {
                    let next = s.templates.len() as u32;
                    let id = *known.entry(Template::read(rd, a, refs, o_refs)).or_insert_with_key(|t| {
                        s.templates.push(t.clone());
                        s.groups.push(t.affine.iter().map(|_| out.group()).collect());
                        next
                    });
                    by_table.insert((a, refs, o_refs), id);
                    id
                }
            };
            s.blocks.push(Block { template: id, base, count, index_base });
            let tv = s.templates[id as usize].vars;
            let affine = (0..refs).filter(|c| rd.get(o_refs + 3 * c) == 0);
            for (c, k) in affine.enumerate() {
                let (off, stride) = (rd.get(o_refs + 3 * k + 1), rd.get(o_refs + 3 * k + 2));
                let group = s.groups[id as usize][c];
                let steps = stride == 0 || (stride.is_power_of_two() && count <= 1 << 18);
                if s.templates[id as usize].affine[c].is_empty() {
                    continue;
                }
                if count <= DIRECT || steps {
                    out.progression(group, (ROWS, tv), tv, base >> tv, (WORDS, 0), off, stride, count);
                } else {
                    s.wide.push(Wide { group, template: id, base, off, stride, count });
                }
            }
        }
        s.bands = out.finish();
        Some(s)
    }

    /// The flat rows, their first row at `base`. Terms of one side and shift that step by one row
    /// and one word are one progression: a table keeps, for each pair of side and shift, the runs
    /// that the next rows may continue, by their diagonal `word - row`.
    fn flat_rows(&mut self, rd: Read<'_>, f: u64, base: u64, out: &mut Builder) {
        let a = rd.get(5);
        let (consts, offs, terms) = (rd.get(a + 1), rd.get(a + 2), rd.get(a + 3));
        #[derive(Clone, Copy)]
        struct Run {
            key: u32,
            row: u64,
            word: u64,
            len: u64,
        }
        const SLOTS: usize = 1 << 12;
        let mut open = vec![Run { key: 0, row: 0, word: 0, len: 0 }; SLOTS];
        let flat = &mut self.flat;
        let mut close = |r: Run, out: &mut Builder| {
            if r.len > 0 {
                let g = *flat[r.key as usize].get_or_insert_with(|| out.group());
                out.progression(g, (ROWS, 0), 0, base + r.row, (WORDS, 0), r.word, 1, r.len);
            }
        };
        let mut lo = rd.get(offs);
        for row in 0..f {
            for side in 0..3 {
                let c = rd.get(consts + 3 * row + side);
                if c != 0 {
                    self.consts.push((base + row, side as u32, c));
                }
                let hi = rd.get(offs + 3 * row + side + 1);
                for k in lo..hi {
                    let (word, op) = (rd.get(terms + 2 * k), rd.get(terms + 2 * k + 1));
                    let key = (3 * op + side) as u32;
                    let diagonal = word.wrapping_sub(row).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ u64::from(key).wrapping_mul(0xC2B2_AE3D_27D4_EB4F);
                    let slot = &mut open[(diagonal >> 52) as usize];
                    if slot.len > 0 && slot.key == key && slot.row + slot.len == row && slot.word + slot.len == word {
                        slot.len += 1;
                    } else {
                        close(core::mem::replace(slot, Run { key, row, word, len: 1 }), out);
                    }
                }
                lo = hi;
            }
        }
        for r in open {
            close(r, out);
        }
    }

    /// The step weight `sum_s sides[s] W_s(r_j, r_i, rho_j, rho_w)` (`WordRowsC.weightAt`).
    fn weight<E: ChallengeField>(&self, r_j: &[E], r_i: &[E], rho_j: &[E], rho_w: &[E], sides: [E; 3]) -> E {
        let (ej, eh) = (eq_table(r_j), eq_table(rho_j));
        // `side · kernel(shift)` by `3 shift + side`.
        let scaled: Vec<E> = self
            .ops
            .iter()
            .flat_map(|&op| {
                let mut from = [E::ZERO; 64];
                let mut at = [E::ZERO; 64];
                for dst in 0..64u64 {
                    if let Some(src) = src_bit(op, dst) {
                        (from[dst as usize], at[dst as usize]) = (ej[dst as usize], eh[src as usize]);
                    }
                }
                let kernel = E::dot(&from, &at);
                sides.map(|s| s * kernel)
            })
            .collect();
        let sums = self.bands.eval(&[r_i, rho_w]);
        let mut total = E::ZERO;
        for (key, g) in self.flat.iter().enumerate() {
            if let Some(g) = g {
                total ^= scaled[key] * sums[*g as usize];
            }
        }
        let rows: Vec<Vec<E>> = self.rows(r_i);
        let coefficients: Vec<Vec<E>> = par::map_range(self.templates.len(), 1, |t| {
            let (t, e) = (&self.templates[t], &rows[self.templates[t].vars as usize]);
            t.affine.iter().map(|entries| entry_sum(entries, e, &scaled)).collect()
        });
        for (groups, cs) in self.groups.iter().zip(&coefficients) {
            for (&g, &c) in groups.iter().zip(cs) {
                total ^= c * sums[g as usize];
            }
        }
        let wide: Vec<E> = par::map_range(self.wide.len(), 1, |i| {
            let w = &self.wide[i];
            let c = self.groups[w.template as usize].iter().position(|&g| g == w.group).expect("a template's group");
            let tv = self.templates[w.template as usize].vars as usize;
            let iv = clog(w.count) as usize;
            let hi = eq_at(&r_i[tv + iv..], w.base >> (tv + iv));
            hi * coefficients[w.template as usize][c] * stride_sum(&r_i[tv..tv + iv], rho_w, w.off, w.stride, w.count)
        });
        wide.into_iter().fold(total, |v, x| v ^ x)
    }

    /// `eq` of the low coordinates of `r_i`, by the number of them a template reads.
    fn rows<E: ChallengeField>(&self, r_i: &[E]) -> Vec<Vec<E>> {
        let most = self.templates.iter().map(|t| t.vars as usize).max();
        let mut used = vec![false; most.map_or(0, |m| m + 1)];
        self.templates.iter().for_each(|t| used[t.vars as usize] = true);
        used.iter().enumerate().map(|(v, &u)| if u { eq_table(&r_i[..v]) } else { Vec::new() }).collect()
    }

    /// The constant offset `sum_s sides[s] C_s(r_j, r_i)` (`WordRowsC.constAt`).
    fn constant<E: ChallengeField>(&self, r_j: &[E], r_i: &[E], sides: [E; 3]) -> E {
        const PART: usize = 1 << 11;
        let ej = eq_table(r_j);
        let map = WordBitMap::new(ej[..].try_into().expect("64 weights"));
        let mut total = E::ZERO;
        if !self.consts.is_empty() {
            let e = Eq::new(r_i);
            let by_side = par::map_range(self.consts.len().div_ceil(PART), 1, |p| {
                let mut acc = [E::ZERO; 3];
                for &(row, side, c) in &self.consts[p * PART..((p + 1) * PART).min(self.consts.len())] {
                    acc[side as usize] ^= e.at(row) * map.eval(c);
                }
                acc
            });
            for acc in by_side {
                (0..3).for_each(|s| total ^= sides[s] * acc[s]);
            }
        }
        if self.blocks.is_empty() {
            return total;
        }
        let rows = self.rows(r_i);
        // `side · sum_{src_bit op dst = src} eq(r_j, dst)` by `3 shift + side`, for the templates with
        // `.index` references.
        let profiles: Vec<[E; 64]> = if self.templates.iter().all(|t| t.index.is_empty()) {
            Vec::new()
        } else {
            let profile = |op: u64| {
                let mut p = [E::ZERO; 64];
                (0..64).for_each(|dst| {
                    if let Some(src) = src_bit(op, dst) {
                        p[src as usize] ^= ej[dst as usize];
                    }
                });
                p
            };
            self.ops.iter().flat_map(|&op| sides.map(|s| profile(op).map(|x| s * x))).collect()
        };
        let templates: Vec<(E, Option<[E; 64]>)> = par::map_range(self.templates.len(), 1, |t| {
            let t = &self.templates[t];
            let e = &rows[t.vars as usize];
            let own = t.consts.iter().fold(E::ZERO, |v, &(row, side, c)| v ^ e[row as usize] * sides[side as usize] * map.eval(c));
            let index = (!t.index.is_empty()).then(|| {
                let mut bits = [E::ZERO; 64];
                for &(row, key) in &t.index {
                    let r = e[row as usize];
                    bits.iter_mut().zip(&profiles[key as usize]).for_each(|(b, &p)| *b ^= r * p);
                }
                bits
            });
            (own, index)
        });
        let blocks: Vec<E> = par::map_range(self.blocks.len(), 1 << 4, |b| {
            let b = &self.blocks[b];
            let (own, index) = &templates[b.template as usize];
            if *own == E::ZERO && index.is_none() {
                return E::ZERO;
            }
            let (tv, iv) = (self.templates[b.template as usize].vars as usize, clog(b.count) as usize);
            let z = &r_i[tv..tv + iv];
            let mut v = *own * eq_below(z, b.count);
            if let Some(bits) = index {
                v ^= index_sum(z, b.index_base, b.count, bits);
            }
            v * eq_at(&r_i[tv + iv..], b.base >> (tv + iv))
        });
        blocks.into_iter().fold(total, |v, x| v ^ x)
    }

    fn describe(&self) -> String {
        let (pieces, bands) = self.bands.size();
        format!(
            "{pieces} pieces in {bands} bands, {} constants, {} blocks of {} templates, {} wide references",
            self.consts.len(),
            self.blocks.len(),
            self.templates.len(),
            self.wide.len()
        )
    }
}

/// `sum eq(row) scaled[key]` over the entries.
fn entry_sum<E: ChallengeField>(entries: &[Entry], rows: &[E], scaled: &[E]) -> E {
    const N: usize = 64;
    let (mut a, mut b) = ([E::ZERO; N], [E::ZERO; N]);
    entries.chunks(N).fold(E::ZERO, |v, part| {
        for (i, &(row, key)) in part.iter().enumerate() {
            (a[i], b[i]) = (rows[row as usize], scaled[key as usize]);
        }
        v ^ E::dot(&a[..part.len()], &b[..part.len()])
    })
}

/// `sum_{x < count} eq(z, x) sum_{j < 64} bit_j(base + x) bits[j]` (`WordRowsC.indexAuto`): term by
/// term for few instances, else by the automaton over the 64 bits of `base + x`.
fn index_sum<E: ChallengeField>(z: &[E], base: u64, count: u64, bits: &[E; 64]) -> E {
    if count <= 16 {
        return (0..count).fold(E::ZERO, |v, x| {
            let i = base.wrapping_add(x);
            v ^ eq_at(z, x) * (0..64).filter(|j| i >> j & 1 == 1).fold(E::ZERO, |v, j| v ^ bits[j])
        });
    }
    let full = z.len() < 64 && count == 1 << z.len();
    // By comparison of the prefix with the count's (at or past it, or below) and carry: the prefixes'
    // weight and their weighted bits.
    let mut weight = [[E::ZERO; 2]; 2];
    let mut sum = [[E::ZERO; 2]; 2];
    weight[if full { 1 } else { 0 }][0] = E::ONE;
    for (j, &bw) in bits.iter().enumerate() {
        let (mut nw, mut ns) = ([[E::ZERO; 2]; 2], [[E::ZERO; 2]; 2]);
        let (bk, cb) = ((base >> j & 1) as usize, (count >> j & 1) as usize);
        let ru: [E; 2] = if let Some(&x) = z.get(j) { [E::ONE ^ x, x] } else { [E::ONE, E::ZERO] };
        for below in 0..2 {
            for c in 0..2 {
                if weight[below][c] == E::ZERO && sum[below][c] == E::ZERO {
                    continue;
                }
                for (u, &ru) in ru.iter().enumerate().take(if j < z.len() { 2 } else { 1 }) {
                    let s = bk + c + u;
                    let to = if full || j >= z.len() || u == cb { below } else { usize::from(u < cb) };
                    let w = ru * weight[below][c];
                    nw[to][s >> 1] ^= w;
                    ns[to][s >> 1] ^= ru * sum[below][c];
                    if s & 1 == 1 {
                        ns[to][s >> 1] ^= w * bw;
                    }
                }
            }
        }
        (weight, sum) = (nw, ns);
    }
    sum[1][0] ^ sum[1][1]
}

impl Template {
    fn read(rd: Read<'_>, a: u64, refs: u64, o_refs: u64) -> Self {
        let (n, consts, codes, entries) = (rd.get(a), rd.get(a + 1), rd.get(a + 2), rd.get(a + 3));
        let of = |c: u64| -> Vec<Entry> {
            (rd.get(codes + c)..rd.get(codes + c + 1))
                .map(|e| (rd.get(entries + 3 * e) as u32, (3 * rd.get(entries + 3 * e + 2) + rd.get(entries + 3 * e + 1)) as u32))
                .collect()
        };
        let kinds: Vec<bool> = (0..refs).map(|c| rd.get(o_refs + 3 * c) == 1).collect();
        Self {
            vars: clog(n),
            consts: (0..3 * n).map(|i| ((i / 3) as u32, (i % 3) as u32, rd.get(consts + i))).filter(|&(_, _, c)| c != 0).collect(),
            affine: (0..refs).filter(|&c| !kinds[c as usize]).map(of).collect(),
            index: (0..refs).filter(|&c| kinds[c as usize]).flat_map(of).collect(),
        }
    }
}

/// The statement of a word receiver: the product rows, and the linear rows when there are any.
#[derive(Clone, Debug)]
pub(crate) struct Program {
    prod: System,
    lin: Option<System>,
}

impl Program {
    /// The program of the statement `words` (`crate::word_rows_lean::words_lin`); `None` when the
    /// receiver refuses it (`WordRowsC.recvOk`), or it counts `2^32` rows or shifts, more than a
    /// word system's `u32` offsets name.
    pub(crate) fn new(words: &[u64]) -> Option<Self> {
        let word = |i: usize| words.get(i).copied().unwrap_or(0);
        let system = |at: usize| {
            let rd = Read { words, at };
            if rd.get(1) >= 1 << 30 || rd.get(2) >= 1 << 32 {
                return None;
            }
            System::new(rd).filter(|s| s.row_vars < 64)
        };
        let prod = system(0)?;
        let lin = word(8);
        let lin = if lin == 0 { None } else { Some(system(usize::try_from(lin).ok()?).filter(|s| s.word_vars == prod.word_vars)?) };
        Some(Self { prod, lin })
    }

    /// The size of the program, for the trace.
    pub(crate) fn describe(&self) -> String {
        match &self.lin {
            Some(lin) => format!("products: {}; linear: {}", self.prod.describe(), lin.describe()),
            None => self.prod.describe(),
        }
    }

    /// The step weight and the constant offset of the product rows (tests).
    #[cfg(test)]
    pub(crate) fn weight_and_constant<E: ChallengeField>(&self, r_j: &[E], r_i: &[E], rho_j: &[E], rho_w: &[E], sides: [E; 3]) -> (E, E) {
        (self.prod.weight(r_j, r_i, rho_j, rho_w, sides), self.prod.constant(r_j, r_i, sides))
    }
}

/// [`receive`] on a transcript under `labels`: the segment's point `rho ‖ r_lane` and its value as
/// the mode carries it; `None` when the evaluation failed (rows or a check refused, a proof of too
/// few or too many values).
pub(crate) fn run<E: MulField, A: Algebra<E>>(
    alg: &mut A,
    tx: &mut BinTranscript,
    rows: &SplitRows,
    lanes: usize,
    labels: Labels,
    sent: &[E],
) -> Option<(Vec<E>, A::V)> {
    let program = rows.program()?;
    let mut arena = Arena::new(alg, tx, labels, sent, &[]);
    let t = receive(Some(program), lanes, &mut arena);
    if arena.failed() || !arena.all_received() || t == 0 || t != arena.scratch().len() as u64 {
        return None;
    }
    let n = 6 + program.prod.row_vars as usize;
    let inner = 6 + program.prod.word_vars as usize;
    // `tau`, `r`, the linear rows' point, `gamma`, then `rho`.
    let point = arena.point();
    let mut rho = point[point.len() - inner..].to_vec();
    rho.extend_from_slice(&point[2 * n + lanes..2 * (n + lanes)]);
    let h = arena.scratch()[t as usize - 1];
    let value = arena.carried(h);
    (!arena.failed()).then_some((rho, value))
}

/// `WordRowsC.receive` for `2^lanes` lanes on `arena`, from an empty scratch list and point: the token after it. The
/// draws, messages and checks are the Lean definition's, in its order; the scratch list ends with
/// the segment's value.
pub(crate) fn receive<E: MulField, A: Algebra<E>>(program: Option<&Program>, lanes: usize, arena: &mut Arena<'_, A, E>) -> u64 {
    arena.set_point([]);
    let Some(p) = program.filter(|_| lanes <= 64) else { return arena.assert_zero(0, ONE_H) };
    let (rv, wv) = (p.prod.row_vars as usize, p.prod.word_vars as usize);
    let n = 6 + rv;
    let outer = n + lanes;
    let lin_vars = p.lin.as_ref().map_or(0, |l| 6 + l.row_vars as usize);
    // The outer zero-check from the claim zero.
    let mut t = (0..outer).fold(0, |t, _| arena.draw(t));
    let node = E::domain_node(2);
    let inv = arena.pubv((node * node ^ node).inverse());
    let mut claim = ZERO_H;
    for _ in 0..outer {
        let m = t;
        t = arena.recv(t, 0, 3);
        t = arena.draw(t);
        let [m0, m1, m2, r] = [0, 1, 2, 3].map(|i| arena.entry(t, m + i));
        claim = cubic_next(arena, inv, node, claim, [m0, m1, m2], r);
    }
    let finals = t;
    t = arena.recv(t, 1, 3);
    let [fa, fb, fc] = [0, 1, 2].map(|i| arena.entry(t, finals + i));
    t = (0..lin_vars).fold(t, |t, _| arena.draw(t));
    t = arena.draw(t);
    if arena.failed() {
        return t;
    }
    let point = arena.point().to_vec();
    let (tau, r) = (&point[..outer], &point[outer..2 * outer]);
    let tau_lin = &point[2 * outer..2 * outer + lin_vars];
    let gamma = point[2 * outer + lin_vars];
    let (gamma2, gamma3) = (gamma * gamma, gamma * gamma * gamma);
    let sides = [E::ONE, gamma, gamma2];
    // `f_outer + (A B + C) eq(tau, r) = 0`.
    let eq = tau.iter().zip(r).fold(E::ONE, |v, (&x, &y)| v * (E::ONE ^ x ^ y));
    let eq = arena.pubv(eq);
    let ab = arena.mul(fa, fb);
    let abc = arena.add(ab, fc);
    let x = arena.mul(abc, eq);
    let x = arena.add(claim, x);
    t = arena.assert_zero(t, x);
    // The inner sum-check from `A + gamma B + gamma^2 C` and the constant offsets.
    let (r_j, r_i) = (&r[..6], &r[6..n]);
    let constant = p.prod.constant(r_j, r_i, sides);
    let lin_constant = p.lin.as_ref().map_or(E::ZERO, |l| gamma3 * l.constant(&tau_lin[..6], &tau_lin[6..], sides));
    let [g1, g2, c0, c1] = [gamma, gamma2, constant, lin_constant].map(|x| arena.pubv(x));
    let b = arena.mul(g1, fb);
    let c = arena.mul(g2, fc);
    claim = arena.add(fa, b);
    claim = arena.add(claim, c);
    claim = arena.add(claim, c0);
    claim = arena.add(claim, c1);
    for _ in 0..6 + wv {
        let m = t;
        t = arena.recv(t, 2, 2);
        t = arena.draw(t);
        let [c0, c2, r] = [0, 1, 2].map(|i| arena.entry(t, m + i));
        claim = round_next(arena, claim, c0, c2, r);
    }
    t = arena.recv(t, 3, 1);
    if arena.failed() {
        return t;
    }
    let value = arena.entry(t, t - 1);
    let rho = arena.point()[2 * outer + lin_vars + 1..].to_vec();
    let mut weight = p.prod.weight(r_j, r_i, &rho[..6], &rho[6..], sides);
    if let Some(l) = &p.lin {
        weight ^= gamma3 * l.weight(&tau_lin[..6], &tau_lin[6..], &rho[..6], &rho[6..], sides);
    }
    // The scratch list ends as the Lean definition's does, with the weight before the value: an entry
    // from the end names the same thing in both.
    let weight = arena.pubv(weight);
    t = arena.push(t, weight);
    let x = arena.mul(value, weight);
    let x = arena.add(claim, x);
    t = arena.assert_zero(t, x);
    arena.push(t, value)
}

/// `p(r)` for the round of degree three whose values at the nodes `0, 1, a, a + 1` are `m0`,
/// `claim + m0`, `m1`, `m2` (`WordRowsC.cubicNext`), `inv` the inverse of `a (a + 1)`.
fn cubic_next<E: MulField, A: Algebra<E>>(arena: &mut Arena<'_, A, E>, inv: u64, a: E, claim: u64, [m0, m1, m2]: [u64; 3], r: u64) -> u64 {
    let r = arena.public(r);
    let r1 = r ^ E::ONE;
    let ra = r ^ a;
    let ra1 = ra ^ E::ONE;
    let weights = [r1 * (ra * ra1), r * (ra * ra1), r * (r1 * ra1), r * (r1 * ra)];
    let at_one = arena.add(claim, m0);
    let mut sum = ZERO_H;
    for (i, (m, w)) in [m0, at_one, m1, m2].into_iter().zip(weights).enumerate() {
        let w = arena.pubv(w);
        let x = arena.mul(m, w);
        sum = if i == 0 { x } else { arena.add(sum, x) };
    }
    arena.mul(inv, sum)
}
