//! Wiring: public copy and constant constraints between positions of the table.
//!
//! The statement is a list of pairs `(p, q)` ("bit `p` equals bit `q`") and a list `(p, c)`
//! ("bit `p` is `c`"). Number the constraints `i = 0 .. M`, pairs first, and let
//! `d_i = m(p_i) + m(q_i)` for a pair and `d_i = m(p_i) + c_i` for a constant. All constraints
//! hold iff `d = 0`.
//!
//! With `r` drawn after the commitment and `e_i = eq(r, i)`, the verifier checks
//! `sum_i e_i d_i = 0`, which for `d != 0` holds with probability at most `ceil(log2 M) / |E|`
//! (the left side is the multilinear extension of `d` at `r`). That is the error of the weighting
//! alone; the sumcheck below adds at most `2 n / |E|` for its `n` degree-2 rounds, and the
//! returned claim is only as good as the table's opening. Moving the constants to the right,
//!
//! ```text
//! sum_x W(x) m(x) = sum_{constants with c_i = 1} e_i,    W(x) = sum_i e_i ([x = p_i] + [x = q_i])
//! ```
//!
//! **Blocks.** `W` is zero away from the constrained positions, so the sum splits over any
//! partition of the table. The partition is the *cover* of the layout ([`cover`]): its segments,
//! and the largest aligned blocks that fill the gaps between them, so every position lies in
//! exactly one block. The verifier derives from the public constraint list which blocks hold a
//! constrained position ([`Wiring::touched_blocks`], from the compact descriptors, without
//! expanding them). The prover sends one partial sum `s_B` per touched block, the verifier checks
//! `sum_B s_B = target`, and one degree-2 sumcheck per block over that block's own variables
//! reduces `sum_{x in B} W(x) m(x) = s_B` to a claim `m~(rho_B || sel_B)`, `sel_B` the block's
//! offset bits. The verifier computes `W~` there from the public lists: at a point whose high
//! coordinates are a block's selector bits, `W~` sums only that block's weights. If the
//! constraints fail, the true block sums add up to something other than `target` (except with the
//! weighting's error), so some sent `s_B` is false and its sumcheck accepts with error at most
//! `2 v_B / |E|`. Proving costs the touched blocks' sizes, not the table's.
//!
//! Round messages are `[c0, c2]` of `g(X) = c0 + c1 X + c2 X^2`; in characteristic 2,
//! `g(0) + g(1) = c1 + c2`, so `c1 = claim + c2`.
//!
//! **One linear claim.** [`LinearWiring`] hands the claim batch the sum `sum_x W(x) m(x) = target`
//! as it stands, with no block sums and no block sum-checks (`Dsig.Spine.WiringLinear`). No plan
//! selects it: on a `2^24`-bit table with 82K strided copies it proves in 52 ms against 51 ms for
//! the block sum-checks, with 5.4 KB less proof (persvati bench core, one thread), and it will be
//! selected by a receiver that evaluates the batch's families itself, which no compiled receiver
//! does yet.

use dsig_binfield::ext::{dot, pair_products_c02};
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, ChallengeField};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::intmul::MulField;
use crate::layout::Layout;
use crate::lean_arena::Arena;
use crate::slab::{Bits, Claim, CoProver, CoVerifier, LinCheck, LinClaim, LinCoProver, LinCoVerifier};
use crate::wiring_lean::words;

const LABEL: &[u8] = b"dsig-spine/wiring";
const LABEL_COMPACT: &[u8] = b"dsig-spine/wiring/compact/v1";
pub(crate) const LABEL_ROUND: &[u8] = b"dsig-spine/wiring/round";
pub(crate) const LABEL_PARTS: &[u8] = b"dsig-spine/wiring/parts/v2";
pub(crate) const LABEL_VALUE: &[u8] = b"dsig-spine/wiring/value";

/// Contiguous or strided block of bit-equality constraints:
/// for `k in 0..count`, `b in 0..bit_width`:
/// `table.bit(src_bit + k * src_stride + b) == table.bit(dst_bit + k * dst_stride + b)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StridedCopy {
    pub src_bit: usize,
    pub src_stride: usize,
    pub dst_bit: usize,
    pub dst_stride: usize,
    pub count: usize,
    pub bit_width: usize,
}

/// Contiguous or strided block of all-zero fixed-bit constraints:
/// for `k in 0..count`, `b in 0..bit_width`:
/// `table.bit(start_bit + k * stride + b) == false`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StridedZero {
    pub start_bit: usize,
    pub stride: usize,
    pub count: usize,
    pub bit_width: usize,
}

/// Contiguous or strided slice of 64-bit word constants (64-bit aligned `start_bit`):
/// for `k in 0..values.len()`, `b in 0..64`:
/// `table.bit(start_bit + k * (stride_words << 6) + b) == ((values[k] >> b) & 1 == 1)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedWordSlice {
    pub start_bit: usize,
    pub stride_words: usize,
    pub values: Vec<u64>,
}

/// A family of port copies (Lean `Dsig.Verifier.StructSum.Fam`): for every instance `i < n` and
/// port `p < ports.len()`, the `w` bits from [`Self::src`]`(i, p) = (off_p + i stride_p) 2^gs`
/// equal the `w` bits from [`Self::dst`]`(i, p) = (d0 + i 2^pq + p) 2^gd`: a coprocessor's ports,
/// read off its witness words at `ports[p] = (off_p, stride_p)` (in units of `2^gs` bits) and
/// placed at consecutive units of its instances' slots (`2^pq` units of `2^gd` bits a slot).
/// Its constraints are numbered by `(instance, port)`: port `p` of instance `i` is record
/// `p + 2^pv i` of the family's block (`pv = ceil log2 ports.len()`), its bits the record's six
/// low index variables (`StructSum.fam_after`), so the receiver sums a family in closed form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CopyFamily {
    pub n: usize,
    pub w: usize,
    pub gs: usize,
    pub gd: usize,
    pub ports: Vec<(usize, usize)>,
    pub d0: usize,
    pub pq: usize,
}

impl CopyFamily {
    /// The first bit instance `i`'s port `p` copies from.
    pub fn src(&self, i: usize, p: usize) -> usize {
        let (off, stride) = self.ports[p];
        (off + i * stride) << self.gs
    }

    /// The first bit it copies to.
    pub fn dst(&self, i: usize, p: usize) -> usize {
        (self.d0 + (i << self.pq) + p) << self.gd
    }

    /// `pv`: the record index's port variables.
    pub fn port_vars(&self) -> usize {
        ceil_log2(self.ports.len())
    }

    /// One past the last record index used (`(n - 1) 2^pv + ports.len()`; records of absent
    /// ports, `p >= ports.len()`, hold no constraint).
    fn records(&self) -> usize {
        if self.n == 0 || self.ports.is_empty() { 0 } else { ((self.n - 1) << self.port_vars()) + self.ports.len() }
    }

    /// Whether the family's runs are inside the table (`size` bits) and its arithmetic does not
    /// overflow: at least one instance, port and bit, at most 64 bits a run.
    fn in_bounds(&self, size: usize) -> bool {
        if self.n == 0 || self.ports.is_empty() || self.w == 0 || self.w > 64 || self.gs >= 64 || self.gd >= 64 || self.pq >= 64 {
            return false;
        }
        let last = self.n - 1;
        let end = |unit: Option<usize>, g: usize| unit.and_then(|u| u.checked_mul(1usize.checked_shl(g as u32)?)).and_then(|b| b.checked_add(self.w));
        let src_ok = self.ports.iter().all(|&(off, stride)| {
            end(last.checked_mul(stride).and_then(|x| x.checked_add(off)), self.gs).is_some_and(|e| e <= size)
        });
        let dst_unit = last.checked_mul(1usize.checked_shl(self.pq as u32).unwrap_or(0)).and_then(|x| x.checked_add(self.d0)).and_then(|x| x.checked_add(self.ports.len() - 1));
        src_ok && end(dst_unit, self.gd).is_some_and(|e| e <= size)
    }
}

/// A family's words in [`Wiring::bind_explicit`]'s and [`Wiring::transparent_shape`]'s order:
/// `n w gs gd d0 pq P`, then each port's `off stride`.
fn family_words(f: &CopyFamily) -> Vec<u64> {
    let mut out = [f.n, f.w, f.gs, f.gd, f.d0, f.pq, f.ports.len()].map(|v| v as u64).to_vec();
    out.extend(f.ports.iter().flat_map(|&(off, stride)| [off as u64, stride as u64]));
    out
}

/// Copy and constant constraints on table positions.
///
/// Individual bit constraints live in `equal` and `fixed`; 64-bit word copies/constants, short bit
/// runs, and strided word/bit slices stay compact in the word- and block-level fields so both plan
/// RAM and verifier weight evaluation avoid bit-by-bit expansion.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Wiring {
    pub equal: Vec<(usize, usize)>,
    pub fixed: Vec<(usize, bool)>,
    /// Aligned 64-bit word equality pairs `(src_word, dst_word)` (`bit = word << 6`).
    pub word_copies: Vec<(usize, usize)>,
    /// Aligned 64-bit word constants `(word_idx, value)` (`bit = word_idx << 6`).
    pub fixed_words: Vec<(usize, u64)>,
    /// Short or unaligned bit-run equalities `(src_bit, dst_bit, bit_width)` (`1 <= bit_width <= 64`).
    pub subword_copies: Vec<(usize, usize, u8)>,
    /// Short or unaligned fixed bit-runs `(start_bit, value, bit_width)` (`1 <= bit_width <= 64`).
    pub subword_fixed: Vec<(usize, u64, u8)>,
    /// Compact strided bit/word copy blocks (`count` instances × `bit_width` bits).
    pub strided_copies: Vec<StridedCopy>,
    /// Compact strided all-zero fixed blocks (`count` instances × `bit_width` bits).
    pub strided_zeros: Vec<StridedZero>,
    /// Compact strided 64-bit constant word slices.
    pub fixed_word_slices: Vec<FixedWordSlice>,
    /// Port-copy families, each summed by the receiver in closed form.
    pub families: Vec<CopyFamily>,
}

/// One touched block's share of the wiring sum and its sumcheck.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringPart<E: ChallengeField = BinExt> {
    /// `s_B = sum_{x in B} W(x) m(x)`.
    pub sum: E,
    pub rounds: Vec<[E; 2]>,
    /// `m~(rho_B || sel_B)`.
    pub value: E,
}

/// One [`WiringPart`] per touched block of the cover, in cover order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringProof<E: ChallengeField = BinExt> {
    pub parts: Vec<WiringPart<E>>,
}

impl<E: ChallengeField> WiringProof<E> {
    /// Field elements of the proof, in bytes.
    pub fn byte_len(&self) -> usize {
        self.parts.iter().map(|p| E::BYTES * (2 * p.rounds.len() + 2)).sum()
    }

    /// Length of [`Self::to_bytes`]: [`Self::byte_len`] plus the word counts.
    pub fn wire_len(&self) -> usize {
        COUNT_BYTES + COUNT_BYTES * self.parts.len() + self.byte_len()
    }

    /// `count(parts)`, then per part `count(rounds)`, `sum`, each round's `c0, c2`, `value`,
    /// every element as [`ChallengeField::to_bytes`] (`E::BYTES` bytes, little-endian limbs).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.wire_len());
        w.count(self.parts.len());
        for p in &self.parts {
            w.count(p.rounds.len());
            w.ext(p.sum);
            for r in &p.rounds {
                w.exts(r);
            }
            w.ext(p.value);
        }
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`]. Every `E::BYTES`-byte string is a field element, so
    /// the encoding is canonical once the length is exact; a short or long input is refused.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let parts = r.count_within(usize::MAX, COUNT_BYTES + 2 * E::BYTES)?;
        let mut out = Vec::with_capacity(parts);
        for _ in 0..parts {
            let rounds = r.count_within(usize::MAX, 2 * E::BYTES)?;
            let sum = r.field()?;
            let flat = r.fields(rounds.checked_mul(2)?)?;
            let rounds = flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
            let value = r.field()?;
            out.push(WiringPart { sum, rounds, value });
        }
        r.finish()?;
        Some(Self { parts: out })
    }
}

impl WiringProof {
    /// [`WiringProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WiringError {
    /// A constraint names a position outside the table.
    Position,
    Shape,
    /// The sumcheck's final claim is not `W~(rho) m~(rho)`.
    Final,
}

/// The table cut into aligned blocks `(offset, vars)`, sorted by offset: every segment of the
/// layout, and the largest aligned blocks filling the gaps between segments. Every position of
/// the table lies in exactly one block.
pub fn cover(layout: &Layout) -> Vec<(usize, usize)> {
    let size = 1usize << layout.bit_vars();
    let mut segs: Vec<(usize, usize)> = layout.segments().iter().map(|s| (s.offset, s.vars)).collect();
    segs.sort_unstable();
    let mut out = Vec::with_capacity(2 * segs.len() + 1);
    let mut pos = 0usize;
    let mut next = segs.iter().peekable();
    while pos < size {
        if let Some(&&(off, vars)) = next.peek()
            && off == pos
        {
            out.push((off, vars));
            pos += 1 << vars;
            next.next();
            continue;
        }
        let gap_end = next.peek().map_or(size, |&&(off, _)| off);
        let align = if pos == 0 { size } else { 1usize << pos.trailing_zeros() };
        let room = 1usize << (usize::BITS - 1 - (gap_end - pos).leading_zeros());
        let len = align.min(room);
        out.push((pos, len.trailing_zeros() as usize));
        pos += len;
    }
    out
}

/// Index of the block of `cover` that holds `pos`.
#[inline]
fn block_of(cover: &[(usize, usize)], pos: usize) -> usize {
    cover.partition_point(|&(off, _)| off <= pos) - 1
}

/// Mark every block that meets `[start, start + len)`.
fn mark_range(cover: &[(usize, usize)], touched: &mut [bool], start: usize, len: usize) {
    if len == 0 {
        return;
    }
    let mut i = block_of(cover, start);
    while i < cover.len() && cover[i].0 < start + len {
        touched[i] = true;
        i += 1;
    }
}

/// Mark every block that meets one of the runs `[start + k stride, start + k stride + width)`,
/// `k < count`, without visiting the runs: the blocks from the one holding `start` to the one
/// holding the last run's last position, the only ones a run can meet (`cover` is sorted and has
/// no gaps), each by one test. A key's families name the same few blocks tens of thousands of
/// times; testing every block of the cover for each was most of a verifier's plan.
fn mark_progression(cover: &[(usize, usize)], touched: &mut [bool], start: usize, stride: usize, count: usize, width: usize) {
    if count == 0 || width == 0 {
        return;
    }
    if count == 1 || stride == 0 {
        mark_range(cover, touched, start, width);
        return;
    }
    let last = start.saturating_add((count - 1).saturating_mul(stride)).saturating_add(width - 1);
    let from = cover.partition_point(|&(off, _)| off <= start).saturating_sub(1);
    let to = cover.partition_point(|&(off, _)| off <= last);
    for i in from..to {
        let (o, vars) = cover[i];
        let e = o + (1usize << vars);
        if touched[i] || start >= e {
            continue;
        }
        let k_hi = ((e - 1 - start) / stride).min(count - 1);
        let k_lo = if start + width > o { 0 } else { (o - start - width) / stride + 1 };
        if k_lo <= k_hi {
            touched[i] = true;
        }
    }
}

/// Where [`Wiring::for_each_weight_split`] sends the public weights: `bit(pos, c)` adds `c.e` at
/// table bit `pos`; `run(pos, len, c, weights)` adds `c.e weights[b]` at bit `pos + b` for every
/// `b < len`, a run inside one word (`pos % 64 + len <= 64`). `weights` is always
/// `eq(r[..k], .)` for the walk's one point `r`, so runs with the same offset in their word,
/// length and `weights.len()` have the same bit weights.
trait WeightTarget<E: ChallengeField> {
    fn bit(&mut self, pos: usize, c: Coef<E>);
    fn run(&mut self, pos: usize, len: usize, c: Coef<E>, weights: &[E]);
}

/// A coefficient of the walk: its value `e`, and `src = (b << 32) | k` when `e` is constraint
/// `k`'s own weight in compact block `b`, `e = Sources::e(src)`, which a packed record keeps in
/// place of the value ([`COEF_EXPLICIT`] for a value with another factor).
#[derive(Clone, Copy)]
struct Coef<E: ChallengeField = BinExt> {
    e: E,
    src: u64,
}

impl<E: ChallengeField> Coef<E> {
    fn explicit(e: E) -> Self {
        Self { e, src: COEF_EXPLICIT }
    }
}

/// Per compact block `b` of the walk's numbering, constraint `k`'s weight
/// `hi_scale_b eq(r_k, k) = lo[b][k mod 2^lo_vars[b]] hi[b][k >> lo_vars[b]]`, the block's
/// `hi_scale` multiplied into its high table.
#[derive(Default)]
struct Sources<E: ChallengeField = BinExt> {
    lo: Vec<Vec<E>>,
    hi: Vec<Vec<E>>,
    lo_vars: Vec<u32>,
}

impl<E: ChallengeField> Sources<E> {
    fn new(r: &[E], blocks: &[PlacedBlock<E>]) -> Self {
        let mut out = Self::default();
        for blk in blocks {
            let r_k = &r[blk.b_vars..blk.vars];
            let lo_vars = r_k.len() / 2;
            out.lo.push(eq_table(&r_k[..lo_vars]));
            out.hi.push(eq_table(&r_k[lo_vars..]).into_iter().map(|x| blk.hi_scale * x).collect());
            out.lo_vars.push(lo_vars as u32);
        }
        out
    }

    #[inline(always)]
    fn split(&self, src: u64) -> (usize, usize, usize) {
        let (b, k) = ((src >> 32) as usize, (src & 0xFFFF_FFFF) as usize);
        let lv = self.lo_vars[b];
        (b, k & ((1 << lv) - 1), k >> lv)
    }
}

/// [`Coef::src`] of a value with another factor than a constraint's own weight.
const COEF_EXPLICIT: u64 = u64::MAX;

/// The bit pattern of a run: its offset in its word, its length and its weight table's size.
type RunShape = (usize, usize, usize);

/// A run, or each of its bits when it crosses a word.
fn send_run<E: ChallengeField>(target: &mut impl WeightTarget<E>, pos: usize, len: usize, c: Coef<E>, weights: &[E]) {
    if pos % 64 + len <= 64 {
        target.run(pos, len, c, weights);
    } else {
        for (b, &x) in weights[..len].iter().enumerate() {
            target.bit(pos + b, Coef::explicit(c.e * x));
        }
    }
}

/// A packed block's public weights before its six bit variables are bound, recorded by the walk
/// that sorts them into blocks, group by group (a group is a bit `0..64`, or `64 +` a run shape):
/// each entry is a word of the block and its coefficient, kept as its source `(b, k)` ([`Coef`],
/// 8 bytes, multiplied out from [`Sources`] where it is used) or, for a value with another factor,
/// as an index `EXPLICIT_INDEX | i` into `values`. At the point of the six rounds a bit `b` weighs
/// `eq[b]` and a run `sum_b weights[b] eq[o + b]`.
#[derive(Default)]
struct PackedRecord<E: ChallengeField = BinExt> {
    /// Per group, its entries' words and sources, in one part per task of the walk that found any.
    by_group: Vec<Vec<(Vec<u32>, Vec<u64>)>>,
    values: Vec<E>,
    shapes: Vec<(RunShape, Vec<E>)>,
    /// The shape index of each run `(o, len, 64)` at `65 o + len` (`u32::MAX` before its first).
    eq6_shapes: Vec<u32>,
}

/// The flag of a [`PackedRecord`] source that indexes the record's explicit values.
const EXPLICIT_INDEX: u64 = 1 << 63;

/// The factors of a record's entries, each entry the product of two of them: every block's low
/// table, then high tables (one per block, or one per group and block), then one, then the
/// explicit values.
struct Factors<E: ChallengeField = BinExt> {
    table: Vec<E>,
    lo_at: Vec<u32>,
    one_at: u32,
    explicit_at: u32,
}

impl<E: ChallengeField> Factors<E> {
    fn new(sources: &Sources<E>) -> Self {
        let mut table = Vec::new();
        let lo_at = sources
            .lo
            .iter()
            .map(|lo| {
                table.extend_from_slice(lo);
                (table.len() - lo.len()) as u32
            })
            .collect();
        Self { table, lo_at, one_at: 0, explicit_at: 0 }
    }

    /// One and then the explicit values close the table.
    fn close(mut self, explicit: Vec<E>) -> Self {
        self.one_at = self.table.len() as u32;
        self.explicit_at = self.one_at + 1;
        self.table.push(E::ONE);
        self.table.extend(explicit);
        assert!(self.table.len() <= u32::MAX as usize, "factor tables indexed by u32");
        self
    }
}

impl<E: ChallengeField> PackedRecord<E> {
    fn bit(&mut self, word: usize, bit: usize, c: Coef<E>) {
        self.push(word, bit, c);
    }

    fn run(&mut self, word: usize, shape: RunShape, c: Coef<E>, weights: &[E]) {
        let slot = (shape.2 == 64).then(|| 65 * shape.0 + shape.1);
        if let Some(i) = slot {
            if self.eq6_shapes.is_empty() {
                self.eq6_shapes = vec![u32::MAX; 64 * 65];
            }
            if self.eq6_shapes[i] != u32::MAX {
                return self.push(word, 64 + self.eq6_shapes[i] as usize, c);
            }
        }
        let at = match self.shapes.iter().position(|(k, _)| *k == shape) {
            Some(at) => at,
            None => {
                self.shapes.push((shape, weights[..shape.1].to_vec()));
                self.shapes.len() - 1
            }
        };
        if let Some(i) = slot {
            self.eq6_shapes[i] = at as u32;
        }
        self.push(word, 64 + at, c);
    }

    fn push(&mut self, word: usize, group: usize, c: Coef<E>) {
        if c.e == E::ZERO {
            return;
        }
        if self.by_group.len() <= group {
            self.by_group.resize_with(group + 1, Default::default);
        }
        let src = if c.src == COEF_EXPLICIT {
            self.values.push(c.e);
            EXPLICIT_INDEX | (self.values.len() - 1) as u64
        } else {
            c.src
        };
        let parts = &mut self.by_group[group];
        if parts.is_empty() {
            parts.push(Default::default());
        }
        let (words, srcs) = &mut parts[0];
        words.push(word as u32);
        srcs.push(src);
    }

    fn len(&self) -> usize {
        self.by_group.iter().flatten().map(|(w, _)| w.len()).sum()
    }

    /// The entries as `(group, words, sources)`, at most [`PIECE`] at a time, in order of group.
    fn pieces(&self) -> Vec<(usize, &[u32], &[u64])> {
        let mut out = Vec::new();
        for (g, parts) in self.by_group.iter().enumerate() {
            for (words, srcs) in parts {
                out.extend(words.chunks(PIECE).zip(srcs.chunks(PIECE)).map(|(w, s)| (g, w, s)));
            }
        }
        out
    }

    /// The records of `parts` (one block's, from tasks of the walk) as one: groups in order of
    /// group, run shapes merged by shape. The entries stay where the tasks wrote them.
    fn merged(parts: Vec<PackedRecord<E>>) -> Self {
        let mut out = Self::default();
        for part in parts {
            let remap: Vec<usize> = part
                .shapes
                .into_iter()
                .map(|(shape, weights)| {
                    64 + out.shapes.iter().position(|(k, _)| *k == shape).unwrap_or_else(|| {
                        out.shapes.push((shape, weights));
                        out.shapes.len() - 1
                    })
                })
                .collect();
            out.by_group.resize_with(64 + out.shapes.len(), Vec::new);
            let shift = out.values.len() as u64;
            for (g, lists) in part.by_group.into_iter().enumerate() {
                for (words, mut srcs) in lists {
                    if shift != 0 && !part.values.is_empty() {
                        srcs.iter_mut().filter(|x| **x & EXPLICIT_INDEX != 0).for_each(|x| *x += shift);
                    }
                    out.by_group[if g < 64 { g } else { remap[g - 64] }].push((words, srcs));
                }
            }
            out.values.extend(part.values);
        }
        out
    }

    /// The host's entries for the device ([`crate::gpu::BlockPlan`]): each group's `(word, a, b)`
    /// triples under its raw group ([`Self::raw_groups`]), in increasing raw order; `ab(src)`
    /// gives an entry's two factors.
    #[cfg(feature = "vulkan")]
    fn host_groups(&self, ab: impl Fn(u64) -> (u32, u32) + Sync) -> Vec<(u32, Vec<u32>)> {
        let raw = self.raw_groups();
        let mut out: Vec<(u32, Vec<u32>)> = dsig_field::par::map_range(self.by_group.len(), 1, |g| {
            let parts = &self.by_group[g];
            let mut t = Vec::with_capacity(3 * parts.iter().map(|(w, _)| w.len()).sum::<usize>());
            for (&word, &src) in parts.iter().flat_map(|(words, srcs)| words.iter().zip(srcs)) {
                let (a, b) = ab(src);
                t.extend([word, a, b]);
            }
            (raw[g], t)
        });
        out.retain(|(_, t)| !t.is_empty());
        out.sort_unstable_by_key(|&(r, _)| r);
        out
    }

    /// Each group's raw group on the device ([`dsig_vulkan::wiring`]): a bit is its own, a run
    /// shape `(o, len, 64)` (weighed by `eq(r[..6], .)`) is `64 + 65 o + len`, and the other
    /// shapes follow [`crate::gpu::RAW_OTHER`] in order.
    #[cfg(feature = "vulkan")]
    fn raw_groups(&self) -> Vec<u32> {
        let mut other = crate::gpu::RAW_OTHER;
        (0..self.by_group.len())
            .map(|g| {
                if g < 64 {
                    return g as u32;
                }
                match self.shapes[g - 64].0 {
                    (o, len, 64) => (64 + 65 * o + len) as u32,
                    _ => {
                        other += 1;
                        other - 1
                    }
                }
            })
            .collect()
    }

    /// The run shapes of the device's groups `raw` (bits first, then raw groups from 64 on):
    /// `(o, len, 64)` weighs `eq6[..len]`, a raw group from [`crate::gpu::RAW_OTHER`] on is this
    /// record's shape.
    #[cfg(feature = "vulkan")]
    fn raw_shapes(&self, raw: &[u32], eq6: &[E]) -> Vec<(RunShape, Vec<E>)> {
        let other: Vec<&(RunShape, Vec<E>)> = self.shapes.iter().filter(|(shape, _)| shape.2 != 64).collect();
        raw[64..]
            .iter()
            .map(|&r| {
                if r < crate::gpu::RAW_OTHER {
                    let key = (r - 64) as usize;
                    let (o, len) = (key / 65, key % 65);
                    ((o, len, 64), eq6[..len].to_vec())
                } else {
                    other[(r - crate::gpu::RAW_OTHER) as usize].clone()
                }
            })
            .collect()
    }

    /// The block's `64 x 64` matrix `T[b][j] = sum W(64 word + b) bit_j(words[word])` over the
    /// entries, across the pool ([`matrix`]).
    fn cross(&self, words: &[u64], sources: &Sources<E>) -> Vec<E> {
        matrix(&self.cross_sums(words, sources), &self.shapes)
    }

    /// Each group's 64 cross sums across the pool.
    fn cross_sums(&self, words: &[u64], sources: &Sources<E>) -> Vec<E> {
        let pieces = self.pieces();
        let parts = dsig_field::par::map_range(pieces.len(), 1, |p| {
            let (_, at, srcs) = pieces[p];
            dsig_binfield::poly::bit_column_sums(
                at.len(),
                |k, out: &mut [E]| {
                    products(out, |i| {
                        let src = srcs[k + i];
                        if src & EXPLICIT_INDEX != 0 {
                            (self.values[(src & !EXPLICIT_INDEX) as usize], E::ONE)
                        } else {
                            let (b, lo, hi) = sources.split(src);
                            (sources.lo[b][lo], sources.hi[b][hi])
                        }
                    })
                },
                |k| words[at[k] as usize],
            )
        });
        let mut sums = vec![E::ZERO; 64 * self.by_group.len()];
        for (&(g, ..), part) in pieces.iter().zip(parts) {
            sums[64 * g..64 * (g + 1)].iter_mut().zip(part).for_each(|(x, y)| *x ^= y);
        }
        sums
    }

    /// Each group's weight at `eq = eq(point, .)` of the six bit variables ([`group_scales`]).
    fn scales(&self, eq: &[E; 64]) -> Vec<E> {
        let mut scales = group_scales(eq, &self.shapes);
        scales.truncate(self.by_group.len());
        scales
    }

    /// One weight per word of a block of `n_words` words at `eq = eq(point, .)` of the six bit
    /// variables: each entry's coefficient times its group's weight `scale_g` ([`Self::scales`]).
    /// An entry with a source `(b, k)` weighs `(scale_g hi[b][k >> lo_vars]) lo[b][k mod
    /// 2^lo_vars]`, with a table `scale_g hi[b]` for each group and block that occur; an explicit
    /// value `v` weighs `scale_g v`. The device holding the block computes the same weights as
    /// `(hi[b][..] lo[b][..]) scale_g` from the entries of its cross sums.
    fn bind(&self, eq: &[E; 64], n_words: usize, sources: &Sources<E>) -> Vec<E> {
        let scales = self.scales(eq);
        let n_blocks = sources.lo.len();
        let pieces = self.pieces();
        // Per group, the blocks its sources come from; and the explicit values, scaled.
        let used_by_piece: Vec<(Vec<u64>, Vec<(usize, E)>)> = dsig_field::par::map_range(pieces.len(), 1, |p| {
            let (g, _, srcs) = pieces[p];
            let (mut used, mut explicit) = (vec![0u64; n_blocks.div_ceil(64)], Vec::new());
            for &src in srcs {
                if src & EXPLICIT_INDEX != 0 {
                    let i = (src & !EXPLICIT_INDEX) as usize;
                    explicit.push((i, scales[g] * self.values[i]));
                } else {
                    let b = (src >> 32) as usize;
                    used[b / 64] |= 1 << (b % 64);
                }
            }
            (used, explicit)
        });
        let mut used = vec![vec![0u64; n_blocks.div_ceil(64)]; self.by_group.len()];
        let mut explicit = vec![E::ZERO; self.values.len()];
        for (&(g, ..), (u, x)) in pieces.iter().zip(used_by_piece) {
            used[g].iter_mut().zip(u).for_each(|(p, q)| *p |= q);
            x.into_iter().for_each(|(i, v)| explicit[i] = v);
        }
        let mut factors = Factors::new(sources);
        let mut hi_at = vec![u32::MAX; used.len() * n_blocks];
        let mut pairs = Vec::new();
        let mut next = factors.table.len();
        for (g, used) in used.iter().enumerate() {
            for b in 0..n_blocks {
                if used[b / 64] >> (b % 64) & 1 == 1 {
                    hi_at[g * n_blocks + b] = next as u32;
                    next += sources.hi[b].len();
                    pairs.push((g, b));
                }
            }
        }
        let scaled: Vec<Vec<E>> = dsig_field::par::map_range(pairs.len(), 1, |p| {
            let (g, b) = pairs[p];
            sources.hi[b].iter().map(|&x| scales[g] * x).collect()
        });
        scaled.iter().for_each(|t| factors.table.extend_from_slice(t));
        let factors = factors.close(explicit);
        // The entries are written by ranges of words, one task a range: each piece's entries are
        // first sorted by range (`order`, the entries of range `r` at `starts[r] .. starts[r + 1]`).
        const RANGES: usize = 64;
        let range = n_words.div_ceil(RANGES).max(1);
        let sorted: Vec<(Vec<u16>, [u16; RANGES + 1])> = dsig_field::par::map_range(pieces.len(), 1, |p| {
            let words = pieces[p].1;
            let mut at = [0u16; RANGES + 1];
            words.iter().for_each(|&w| at[w as usize / range + 1] += 1);
            (0..RANGES).for_each(|r| at[r + 1] += at[r]);
            let (starts, mut order) = (at, vec![0u16; words.len()]);
            for (k, &w) in words.iter().enumerate() {
                let slot = &mut at[w as usize / range];
                order[*slot as usize] = k as u16;
                *slot += 1;
            }
            (order, starts)
        });
        dsig_field::par::fill_vec_aligned(n_words, E::ZERO, range, 1, |off, part| {
            let mut values = [E::ZERO; 64];
            for (r, part) in part.chunks_mut(range).enumerate() {
                let (r, off) = (off / range + r, off + r * range);
                for (&(g, words, srcs), (order, starts)) in pieces.iter().zip(&sorted) {
                    for ks in order[starts[r] as usize..starts[r + 1] as usize].chunks(64) {
                        let values = &mut values[..ks.len()];
                        products(values, |i| {
                            let src = srcs[ks[i] as usize];
                            let (a, b) = if src & EXPLICIT_INDEX != 0 {
                                (factors.explicit_at + (src & !EXPLICIT_INDEX) as u32, factors.one_at)
                            } else {
                                let (b, lo, hi) = sources.split(src);
                                (hi_at[g * n_blocks + b] + hi as u32, factors.lo_at[b] + lo as u32)
                            };
                            (factors.table[a as usize], factors.table[b as usize])
                        });
                        for (&k, &v) in ks.iter().zip(&*values) {
                            part[words[k as usize] as usize - off] ^= v;
                        }
                    }
                }
            }
        })
    }
}

/// Entries of a [`PackedRecord`] a task takes at a time (its order within a piece fits `u16`).
const PIECE: usize = 1 << 12;

/// `out[i] = a b` for `(a, b) = factors(i)`, at most 64 products in one slice kernel.
fn products<E: ChallengeField>(out: &mut [E], factors: impl Fn(usize) -> (E, E)) {
    let (mut a, mut b) = ([E::ZERO; 64], [E::ZERO; 64]);
    let n = out.len();
    for i in 0..n {
        (a[i], b[i]) = factors(i);
    }
    dsig_binfield::ext::mul_slice(&a[..n], &b[..n], out);
}

/// Each group's weight at `eq = eq(point, .)` of the six bit variables: a bit `b` weighs
/// `eq[b]`, a run shape `sum_b weights[b] eq[o + b]` (bits first, then `shapes` in order).
fn group_scales<E: ChallengeField>(eq: &[E; 64], shapes: &[(RunShape, Vec<E>)]) -> Vec<E> {
    eq.iter().copied().chain(shapes.iter().map(|&((o, len, _), ref w)| dot(w, &eq[o..o + len]))).collect()
}

/// A packed block's `64 x 64` matrix from its groups' 64 cross sums each (bits first, then
/// `shapes` in order): a bit's sums are its row, and a run shape's bit weights spread its sums
/// over its rows.
fn matrix<E: ChallengeField>(sums: &[E], shapes: &[(RunShape, Vec<E>)]) -> Vec<E> {
    let mut t = vec![E::ZERO; 64 * 64];
    for (row, col) in t.chunks_exact_mut(64).zip(sums.chunks_exact(64)) {
        row.copy_from_slice(col);
    }
    for (s, ((o, _, _), weights)) in shapes.iter().enumerate() {
        let Some(col) = sums.get(64 * (64 + s)..64 * (65 + s)) else { continue };
        for (b, &x) in weights.iter().enumerate() {
            if x != E::ZERO {
                let row = &mut t[(o + b) * 64..][..64];
                for (j, &sum) in col.iter().enumerate() {
                    row[j] ^= x * sum;
                }
            }
        }
    }
    t
}

/// The factor table of a proof's packed blocks on the device: every compact block's low table,
/// then every high table, then one, then each packed block's explicit values.
#[cfg(feature = "vulkan")]
struct SharedFactors<E: ChallengeField> {
    table: Vec<E>,
    lo_at: Vec<u32>,
    hi_at: Vec<u32>,
    one_at: u32,
    explicit_at: Vec<u32>,
}

#[cfg(feature = "vulkan")]
impl<E: ChallengeField> SharedFactors<E> {
    fn new<'a>(sources: &Sources<E>, explicit: impl Iterator<Item = &'a [E]>) -> Self {
        let (lo_at, hi_at) = Self::layout(sources);
        let mut table = Vec::new();
        sources.lo.iter().for_each(|t| table.extend_from_slice(t));
        sources.hi.iter().for_each(|t| table.extend_from_slice(t));
        let one_at = table.len() as u32;
        table.push(E::ONE);
        let explicit_at = explicit
            .map(|v| {
                table.extend_from_slice(v);
                (table.len() - v.len()) as u32
            })
            .collect();
        assert!(table.len() <= u32::MAX as usize, "factor tables indexed by u32");
        Self { table, lo_at, hi_at, one_at, explicit_at }
    }

    /// Where each compact block's low and high tables start.
    fn layout(sources: &Sources<E>) -> (Vec<u32>, Vec<u32>) {
        let mut at = 0usize;
        let mut starts = |tables: &[Vec<E>]| -> Vec<u32> {
            tables
                .iter()
                .map(|t| {
                    at += t.len();
                    (at - t.len()) as u32
                })
                .collect()
        };
        let lo_at = starts(&sources.lo);
        let hi_at = starts(&sources.hi);
        (lo_at, hi_at)
    }

    /// The two factors of an entry of packed block `slot` with source `src`.
    #[inline(always)]
    fn ab(&self, slot: usize, src: u64, sources: &Sources<E>) -> (u32, u32) {
        if src & EXPLICIT_INDEX != 0 {
            (self.explicit_at[slot] + (src & !EXPLICIT_INDEX) as u32, self.one_at)
        } else {
            let (b, lo, hi) = sources.split(src);
            (self.hi_at[b] + hi as u32, self.lo_at[b] + lo as u32)
        }
    }
}

/// A packed block the device holds: the proof's blocks there, its slot among them and its run
/// shapes in the device's group order.
#[cfg(feature = "vulkan")]
struct OnDevice<'a, E: ChallengeField> {
    gpu: &'a crate::gpu::WiringGpu,
    slot: usize,
    shapes: Vec<(RunShape, Vec<E>)>,
}

#[cfg(not(feature = "vulkan"))]
type OnDevice<'a, E> = (core::convert::Infallible, core::marker::PhantomData<(&'a (), E)>);

/// The weights `e_i = eq(r, i)` of [`Wiring`], as the product of two half tables
/// (`O(2^(mu/2))` field elements instead of `2^mu`).
struct EqWeights<E: ChallengeField = BinExt> {
    lo: Vec<E>,
    hi: Vec<E>,
    lo_vars: usize,
}

impl<E: ChallengeField> EqWeights<E> {
    fn new(r: &[E]) -> Self {
        let lo_vars = r.len() / 2;
        Self { lo: eq_table(&r[..lo_vars]), hi: eq_table(&r[lo_vars..]), lo_vars }
    }

    #[inline(always)]
    fn at(&self, i: usize) -> E {
        self.lo[i & ((1 << self.lo_vars) - 1)] * self.hi[i >> self.lo_vars]
    }
}

#[inline]
fn ceil_log2(n: usize) -> usize {
    n.max(1).next_power_of_two().trailing_zeros() as usize
}

/// Safe `eq_at_index`: returns `ZERO` if `idx >= 2^{r.len()}`.
#[inline]
fn eq_at_index_safe<E: ChallengeField>(r: &[E], idx: usize) -> E {
    let n = r.len();
    if n < usize::BITS as usize && idx >= (1usize << n) {
        return E::ZERO;
    }
    eq_at_index(r, idx)
}

/// Sub-cube kind inside compact [`Wiring`] constraint indexing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum BlockKind {
    LegacyEqual,
    LegacyFixed,
    WordCopies,
    FixedWords,
    SubwordCopies,
    SubwordFixed,
    StridedCopy(usize),
    StridedZero(usize),
    FixedWordSlice(usize),
    Family(usize),
}

#[derive(Clone, Copy, Debug)]
struct PlacedBlock<E: ChallengeField = BinExt> {
    kind: BlockKind,
    b_vars: usize,
    vars: usize,
    hi_scale: E,
}

/// The prover's weights ([`Wiring::weights_for`]): the flat bit-level numbering when only
/// `equal`/`fixed` are populated, else aligned power-of-2 sub-cubes for the compact descriptors.
struct WiringChallenges<E: ChallengeField = BinExt> {
    r: Vec<E>,
    legacy_e: Option<EqWeights<E>>,
    blocks: Vec<PlacedBlock<E>>,
    sources: Sources<E>,
}

#[inline]
fn mask_u64_bits(len: u8) -> u64 {
    if len >= 64 { u64::MAX } else { (1u64 << len) - 1 }
}

impl Wiring {
    /// True when only the flat bit-level `equal`/`fixed` lists are populated.
    /// Whether, inside a GPU scope, this wiring's packed blocks go to the device (where it reads
    /// their words from a resident table): not for a flat legacy wiring, nor a table of more than
    /// `2^32` bits. A segment is one block of the cover ([`cover`]); the prover reads a touched
    /// block's words on the host when it is not packed or its blocks stay on the host.
    #[cfg(feature = "vulkan")]
    pub(crate) fn blocks_on_device(&self, layout: &Layout) -> bool {
        !self.is_legacy_flat() && layout.bit_vars() <= 32
    }

    fn is_legacy_flat(&self) -> bool {
        self.word_copies.is_empty()
            && self.fixed_words.is_empty()
            && self.subword_copies.is_empty()
            && self.subword_fixed.is_empty()
            && self.strided_copies.is_empty()
            && self.strided_zeros.is_empty()
            && self.fixed_word_slices.is_empty()
            && self.families.is_empty()
    }

    /// Build aligned power-of-2 sub-cube placements (largest-first) for compact mode. Prover code:
    /// [`Self::for_each_weight_split`] numbers the constraints by it. The receiver's placement is
    /// the compiled `WiringC.muOf` / `walk`; [`Self::weights_for`] refuses a disagreeing count.
    fn place_compact_blocks(&self) -> Result<(Vec<(BlockKind, usize, usize, usize, usize)>, usize), WiringError> {
        let mut items: Vec<(BlockKind, usize, usize, usize)> = Vec::new();
        if !self.equal.is_empty() {
            let kv = ceil_log2(self.equal.len());
            items.push((BlockKind::LegacyEqual, 0, kv, kv));
        }
        if !self.fixed.is_empty() {
            let kv = ceil_log2(self.fixed.len());
            items.push((BlockKind::LegacyFixed, 0, kv, kv));
        }
        if !self.word_copies.is_empty() {
            let kv = ceil_log2(self.word_copies.len());
            items.push((BlockKind::WordCopies, 6, kv, 6 + kv));
        }
        if !self.fixed_words.is_empty() {
            let kv = ceil_log2(self.fixed_words.len());
            items.push((BlockKind::FixedWords, 6, kv, 6 + kv));
        }
        if !self.subword_copies.is_empty() {
            let kv = ceil_log2(self.subword_copies.len());
            items.push((BlockKind::SubwordCopies, 6, kv, 6 + kv));
        }
        if !self.subword_fixed.is_empty() {
            let kv = ceil_log2(self.subword_fixed.len());
            items.push((BlockKind::SubwordFixed, 6, kv, 6 + kv));
        }
        for (idx, sc) in self.strided_copies.iter().enumerate() {
            if sc.count > 0 && sc.bit_width > 0 {
                let bv = ceil_log2(sc.bit_width);
                let kv = ceil_log2(sc.count);
                let vars = bv.checked_add(kv).ok_or(WiringError::Position)?;
                items.push((BlockKind::StridedCopy(idx), bv, kv, vars));
            }
        }
        for (idx, sz) in self.strided_zeros.iter().enumerate() {
            if sz.count > 0 && sz.bit_width > 0 {
                let bv = ceil_log2(sz.bit_width);
                let kv = ceil_log2(sz.count);
                let vars = bv.checked_add(kv).ok_or(WiringError::Position)?;
                items.push((BlockKind::StridedZero(idx), bv, kv, vars));
            }
        }
        for (idx, fs) in self.fixed_word_slices.iter().enumerate() {
            if !fs.values.is_empty() {
                let kv = ceil_log2(fs.values.len());
                let vars = 6usize.checked_add(kv).ok_or(WiringError::Position)?;
                items.push((BlockKind::FixedWordSlice(idx), 6, kv, vars));
            }
        }
        for (idx, f) in self.families.iter().enumerate() {
            if f.records() > 0 && f.w > 0 {
                let kv = f.port_vars().checked_add(ceil_log2(f.n)).ok_or(WiringError::Position)?;
                let vars = 6usize.checked_add(kv).ok_or(WiringError::Position)?;
                items.push((BlockKind::Family(idx), 6, kv, vars));
            }
        }
        // Largest-first guarantees `cursor` is aligned to `1 << vars`.
        items.sort_by(|a, b| b.3.cmp(&a.3).then_with(|| a.0.cmp(&b.0)));
        let max_bits = (usize::BITS as usize) - 2;
        let mut cursor = 0usize;
        let mut placed = Vec::with_capacity(items.len());
        for (kind, bv, kv, vars) in items {
            if vars > max_bits {
                return Err(WiringError::Position);
            }
            let size = 1usize << vars;
            debug_assert_eq!(cursor & (size - 1), 0);
            placed.push((kind, cursor, bv, kv, vars));
            cursor = cursor.checked_add(size).ok_or(WiringError::Position)?;
        }
        let mu = cursor.max(1).checked_next_power_of_two().ok_or(WiringError::Position)?.trailing_zeros() as usize;
        Ok((placed, mu))
    }

    pub fn equal(&mut self, p: usize, q: usize) {
        self.equal.push((p, q));
    }

    pub fn fix(&mut self, p: usize, bit: bool) {
        self.fixed.push((p, bit));
    }

    /// `p + i` equals `q + i` for `i < len`, stored compactly without bit-by-bit expansion.
    pub fn equal_run(&mut self, p: usize, q: usize, len: usize) {
        if len == 0 {
            return;
        }
        if len == 64 && (p & 63) == 0 && (q & 63) == 0 {
            self.word_copies.push((p >> 6, q >> 6));
        } else if len <= 64 {
            self.subword_copies.push((p, q, len as u8));
        } else {
            self.strided_copies.push(StridedCopy {
                src_bit: p,
                src_stride: 0,
                dst_bit: q,
                dst_stride: 0,
                count: 1,
                bit_width: len,
            });
        }
    }

    /// Bits `p + i` hold the low `len` bits of `value` (`len <= 64`), least significant first.
    pub fn fix_word(&mut self, p: usize, value: u64, len: usize) {
        assert!(len <= 64, "fix_word length must be <= 64");
        if len == 0 {
            return;
        }
        if len == 64 && (p & 63) == 0 {
            self.fixed_words.push((p >> 6, value));
        } else {
            let masked = value & mask_u64_bits(len as u8);
            self.subword_fixed.push((p, masked, len as u8));
        }
    }

    /// Contiguous aligned 64-bit word slice copy: `word_count` words from `src_bit` to `dst_bit`.
    pub fn equal_word_slice(&mut self, src_bit: usize, dst_bit: usize, word_count: usize) {
        assert!((src_bit & 63) == 0 && (dst_bit & 63) == 0, "word slice endpoints must be 64-bit aligned");
        if word_count == 0 {
            return;
        }
        if word_count == 1 {
            self.word_copies.push((src_bit >> 6, dst_bit >> 6));
        } else {
            self.strided_copies.push(StridedCopy {
                src_bit,
                src_stride: 64,
                dst_bit,
                dst_stride: 64,
                count: word_count,
                bit_width: 64,
            });
        }
    }

    /// Strided bit/word copy block: `count` instances of `bit_width` contiguous bits.
    pub fn equal_strided(
        &mut self,
        src_bit: usize,
        src_stride: usize,
        dst_bit: usize,
        dst_stride: usize,
        count: usize,
        bit_width: usize,
    ) {
        if count == 0 || bit_width == 0 {
            return;
        }
        if count == 1 {
            self.equal_run(src_bit, dst_bit, bit_width);
        } else {
            self.strided_copies.push(StridedCopy { src_bit, src_stride, dst_bit, dst_stride, count, bit_width });
        }
    }

    /// Strided all-zero fixed bit-run block: `count` instances of `bit_width` zero bits.
    pub fn fix_zero_strided(&mut self, start_bit: usize, stride: usize, count: usize, bit_width: usize) {
        if count == 0 || bit_width == 0 {
            return;
        }
        if count == 1 && bit_width <= 64 {
            self.fix_word(start_bit, 0, bit_width);
        } else {
            self.strided_zeros.push(StridedZero { start_bit, stride, count, bit_width });
        }
    }

    /// Strided 64-bit aligned constant word slice: `values[k]` pinned at `start_bit + k * (stride_words << 6)`.
    pub fn fix_word_slice(&mut self, start_bit: usize, stride_words: usize, values: Vec<u64>) {
        assert!((start_bit & 63) == 0, "fixed word slice start must be 64-bit aligned");
        if values.is_empty() {
            return;
        }
        if values.len() == 1 {
            self.fixed_words.push((start_bit >> 6, values[0]));
        } else {
            self.fixed_word_slices.push(FixedWordSlice { start_bit, stride_words, values });
        }
    }

    /// Whether `table` satisfies every constraint.
    pub fn holds(&self, table: &Bits<'_>) -> bool {
        let size = 1usize << table.layout.bit_vars();
        let num_words = table.layout.words();
        if !self.equal.iter().all(|&(p, q)| p < size && q < size && table.bit(p) == table.bit(q)) {
            return false;
        }
        if !self.fixed.iter().all(|&(p, c)| p < size && table.bit(p) == c) {
            return false;
        }
        if !self.word_copies.iter().all(|&(wp, wq)| wp < num_words && wq < num_words && table.words[wp] == table.words[wq])
        {
            return false;
        }
        if !self.fixed_words.iter().all(|&(wp, v)| wp < num_words && table.words[wp] == v) {
            return false;
        }
        for &(p, q, len) in &self.subword_copies {
            let l = len as usize;
            if l == 0 || l > 64 || p + l > size || q + l > size {
                return false;
            }
            for b in 0..l {
                if table.bit(p + b) != table.bit(q + b) {
                    return false;
                }
            }
        }
        for &(p, val, len) in &self.subword_fixed {
            let l = len as usize;
            if l == 0 || l > 64 || p + l > size {
                return false;
            }
            for b in 0..l {
                if table.bit(p + b) != (((val >> b) & 1) == 1) {
                    return false;
                }
            }
        }
        for sc in &self.strided_copies {
            if sc.count == 0 || sc.bit_width == 0 {
                continue;
            }
            if sc.bit_width == 64
                && (sc.src_bit & 63) == 0
                && (sc.dst_bit & 63) == 0
                && (sc.src_stride & 63) == 0
                && (sc.dst_stride & 63) == 0
            {
                let (sw0, ss) = (sc.src_bit >> 6, sc.src_stride >> 6);
                let (dw0, ds) = (sc.dst_bit >> 6, sc.dst_stride >> 6);
                for k in 0..sc.count {
                    let sw = sw0 + k * ss;
                    let dw = dw0 + k * ds;
                    if sw >= num_words || dw >= num_words || table.words[sw] != table.words[dw] {
                        return false;
                    }
                }
            } else {
                for k in 0..sc.count {
                    let sp = sc.src_bit + k * sc.src_stride;
                    let dp = sc.dst_bit + k * sc.dst_stride;
                    if sp + sc.bit_width > size || dp + sc.bit_width > size {
                        return false;
                    }
                    for b in 0..sc.bit_width {
                        if table.bit(sp + b) != table.bit(dp + b) {
                            return false;
                        }
                    }
                }
            }
        }
        for sz in &self.strided_zeros {
            if sz.count == 0 || sz.bit_width == 0 {
                continue;
            }
            for k in 0..sz.count {
                let sp = sz.start_bit + k * sz.stride;
                if sp + sz.bit_width > size {
                    return false;
                }
                for b in 0..sz.bit_width {
                    if table.bit(sp + b) {
                        return false;
                    }
                }
            }
        }
        for fs in &self.fixed_word_slices {
            if (fs.start_bit & 63) != 0 {
                return false;
            }
            let w0 = fs.start_bit >> 6;
            for (k, &val) in fs.values.iter().enumerate() {
                let w = w0 + k * fs.stride_words;
                if w >= num_words || table.words[w] != val {
                    return false;
                }
            }
        }
        for f in &self.families {
            if !f.in_bounds(size) {
                return false;
            }
            for i in 0..f.n {
                for p in 0..f.ports.len() {
                    let (sp, dp) = (f.src(i, p), f.dst(i, p));
                    if (0..f.w).any(|b| table.bit(sp + b) != table.bit(dp + b)) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Which blocks of `cover` hold a constrained position, read off the public lists without
    /// expanding the compact descriptors. Call after [`Self::validate_bounds`].
    pub fn touched_blocks(&self, cover: &[(usize, usize)]) -> Vec<bool> {
        self.touched_blocks_in(cover, true)
    }

    /// [`Self::touched_blocks`], leaving out the word and subword copies unless `copies`.
    fn touched_blocks_in(&self, cover: &[(usize, usize)], copies: bool) -> Vec<bool> {
        let mut t = vec![false; cover.len()];
        for &(p, q) in &self.equal {
            mark_range(cover, &mut t, p, 1);
            mark_range(cover, &mut t, q, 1);
        }
        for &(p, _) in &self.fixed {
            mark_range(cover, &mut t, p, 1);
        }
        if copies {
            for &(wp, wq) in &self.word_copies {
                mark_range(cover, &mut t, wp << 6, 64);
                mark_range(cover, &mut t, wq << 6, 64);
            }
            for &(p, q, len) in &self.subword_copies {
                mark_range(cover, &mut t, p, len as usize);
                mark_range(cover, &mut t, q, len as usize);
            }
        }
        for &(wp, _) in &self.fixed_words {
            mark_range(cover, &mut t, wp << 6, 64);
        }
        for &(p, _, len) in &self.subword_fixed {
            mark_range(cover, &mut t, p, len as usize);
        }
        for sc in &self.strided_copies {
            mark_progression(cover, &mut t, sc.src_bit, sc.src_stride, sc.count, sc.bit_width);
            mark_progression(cover, &mut t, sc.dst_bit, sc.dst_stride, sc.count, sc.bit_width);
        }
        for sz in &self.strided_zeros {
            mark_progression(cover, &mut t, sz.start_bit, sz.stride, sz.count, sz.bit_width);
        }
        for fs in &self.fixed_word_slices {
            mark_progression(cover, &mut t, fs.start_bit, fs.stride_words << 6, fs.values.len(), 64);
        }
        for f in &self.families {
            for p in 0..f.ports.len() {
                mark_progression(cover, &mut t, f.src(0, p), f.ports[p].1 << f.gs, f.n, f.w);
                mark_progression(cover, &mut t, f.dst(0, p), 1usize << (f.pq + f.gd), f.n, f.w);
            }
        }
        t
    }

    fn validate_bounds(&self, layout: &Layout) -> Result<(), WiringError> {
        let size = 1usize << layout.bit_vars();
        let num_words = layout.words();
        if self.equal.iter().any(|&(p, q)| p >= size || q >= size)
            || self.fixed.iter().any(|&(p, _)| p >= size)
            || self.word_copies.iter().any(|&(wp, wq)| wp >= num_words || wq >= num_words)
            || self.fixed_words.iter().any(|&(wp, _)| wp >= num_words)
        {
            return Err(WiringError::Position);
        }
        for &(p, q, len) in &self.subword_copies {
            let l = len as usize;
            if l == 0 || l > 64 || p.checked_add(l).is_none_or(|e| e > size) || q.checked_add(l).is_none_or(|e| e > size) {
                return Err(WiringError::Position);
            }
        }
        for &(p, _, len) in &self.subword_fixed {
            let l = len as usize;
            if l == 0 || l > 64 || p.checked_add(l).is_none_or(|e| e > size) {
                return Err(WiringError::Position);
            }
        }
        for sc in &self.strided_copies {
            if sc.count == 0 || sc.bit_width == 0 {
                continue;
            }
            let last_src = (sc.count - 1)
                .checked_mul(sc.src_stride)
                .and_then(|s| s.checked_add(sc.src_bit))
                .and_then(|s| s.checked_add(sc.bit_width));
            let last_dst = (sc.count - 1)
                .checked_mul(sc.dst_stride)
                .and_then(|s| s.checked_add(sc.dst_bit))
                .and_then(|s| s.checked_add(sc.bit_width));
            if last_src.is_none_or(|e| e > size) || last_dst.is_none_or(|e| e > size) {
                return Err(WiringError::Position);
            }
        }
        for sz in &self.strided_zeros {
            if sz.count == 0 || sz.bit_width == 0 {
                continue;
            }
            let last = (sz.count - 1)
                .checked_mul(sz.stride)
                .and_then(|s| s.checked_add(sz.start_bit))
                .and_then(|s| s.checked_add(sz.bit_width));
            if last.is_none_or(|e| e > size) {
                return Err(WiringError::Position);
            }
        }
        if self.families.iter().any(|f| !f.in_bounds(size)) {
            return Err(WiringError::Position);
        }
        for fs in &self.fixed_word_slices {
            if (fs.start_bit & 63) != 0 {
                return Err(WiringError::Position);
            }
            if !fs.values.is_empty() {
                let last_w = (fs.values.len() - 1)
                    .checked_mul(fs.stride_words)
                    .and_then(|s| s.checked_add(fs.start_bit >> 6));
                if last_w.is_none_or(|w| w >= num_words) {
                    return Err(WiringError::Position);
                }
            }
        }
        Ok(())
    }

    /// Absorb the constraints, draw the challenges and expand the prover's weights (tests).
    #[cfg(test)]
    fn weights(&self, layout: &Layout, t: &mut BinTranscript) -> Result<WiringChallenges, WiringError> {
        let (r, _) = self.challenges_in(layout, &mut PublicHeader::new(t), false)?;
        self.weights_for(r)
    }

    /// What the compiled evaluator's theorems assume of the statement and `validate_bounds` does
    /// not check: at least 6 table variables (the first conjunct of `WiringSpec.Wiring.ok`) and
    /// `WiringCWords.WordsOk` of its words, which `WiringC.wordsOk` decides
    /// (`WiringCWordsOk.wordsOk_iff`, [`crate::native::wiring::words_ok`]): at most 64 table
    /// variables, each of the six lists below `2^32` entries, the strided copies, strided zeros,
    /// slices and families together below `2^16`, fewer than `2^10` family tables, each family's
    /// instances and ports below `2^32`, every slice's values and every family's ports inside the
    /// first `2^63` words. The placement conjunct of `ok` is the evaluator's own refusal (`muOf` =
    /// 255).
    fn check_evaluable(&self, bit_vars: usize) -> Result<(), WiringError> {
        if bit_vars < 6 || !crate::native::wiring::words_ok(&words(self, bit_vars)) {
            return Err(WiringError::Shape);
        }
        Ok(())
    }

    /// Absorb the constraints into `h` and draw the `mu` challenges `r` (shared by prover and
    /// verifier, transparent and hiding runs). `mu` is the compiled evaluator's
    /// (`Dsig.Verifier.WiringC.muOf`); the returned arena evaluates this statement's target and
    /// `W~` at `r`.
    fn challenges_in<E: ChallengeField>(
        &self, layout: &Layout, h: &mut PublicHeader<'_>, generated: bool,
    ) -> Result<(Vec<E>, Arena), WiringError> {
        let mut arena = Arena::for_statement(words(self, layout.bit_vars()));
        // `None`: a block of more than 62 variables, or more than `2^63` constraint indices.
        let mu = arena.mu().ok_or(WiringError::Position)?;
        self.header_in(layout, h, generated)?;
        Ok((h.draw_fields(mu), arena))
    }

    /// The prover's [`Self::challenges_in`]: the same header, and as many challenges as the
    /// placement its weights number the constraints by ([`Self::place_compact_blocks`]), without
    /// the statement's words that the receiver's compiled `WiringC.muOf` reads (a vector the size
    /// of every list). A placement that disagrees with `muOf` draws a different number of
    /// challenges than the receiver, which then refuses the proof.
    fn prover_challenges<E: ChallengeField>(&self, layout: &Layout, h: &mut PublicHeader<'_>, generated: bool) -> Result<Vec<E>, WiringError> {
        if self.is_legacy_flat() {
            return self.challenges_in(layout, h, generated).map(|(r, _)| r);
        }
        let (_, mu) = self.place_compact_blocks()?;
        self.header_in(layout, h, generated)?;
        Ok(h.draw_fields(mu))
    }

    /// Check the statement against the layout and absorb it into `h` (shared by prover and
    /// verifier, transparent and hiding runs): what the transcript holds before the `mu`
    /// challenges are drawn. A generated wiring ([`Self::generated`]) absorbs the one word
    /// [`WIREGEN2`] in place of its lists.
    fn header_in(&self, layout: &Layout, h: &mut PublicHeader<'_>, generated: bool) -> Result<(), WiringError> {
        self.validate_bounds(layout)?;
        self.check_evaluable(layout.bit_vars())?;
        self.absorb_in(h, generated);
        Ok(())
    }

    /// What [`Self::header_in`] absorbs of a statement it checked.
    fn absorb_in(&self, h: &mut PublicHeader<'_>, generated: bool) {
        if generated {
            h.absorb_word(LABEL_COMPACT, WIREGEN2);
        } else if self.is_legacy_flat() {
            let mut bytes = Vec::with_capacity(16 + 16 * self.equal.len() + 9 * self.fixed.len());
            bytes.extend_from_slice(&(self.equal.len() as u64).to_le_bytes());
            bytes.extend_from_slice(&(self.fixed.len() as u64).to_le_bytes());
            for &(p, q) in &self.equal {
                bytes.extend_from_slice(&(p as u64).to_le_bytes());
                bytes.extend_from_slice(&(q as u64).to_le_bytes());
            }
            for &(p, c) in &self.fixed {
                bytes.extend_from_slice(&(p as u64).to_le_bytes());
                bytes.push(c as u8);
            }
            h.absorb_header(LABEL, &bytes);
        } else {
            self.bind_explicit(h);
        }
    }

    /// The prover's weights at the challenges `r`: the constraint numbering of
    /// [`Self::place_compact_blocks`] (or the flat one), which must take the `r.len()` variables
    /// the evaluator's placement takes.
    fn weights_for<E: ChallengeField>(&self, r: Vec<E>) -> Result<WiringChallenges<E>, WiringError> {
        if self.is_legacy_flat() {
            let e = EqWeights::new(&r);
            return Ok(WiringChallenges { r, legacy_e: Some(e), blocks: Vec::new(), sources: Sources::default() });
        }
        let (placed_raw, mu) = self.place_compact_blocks()?;
        if mu != r.len() {
            return Err(WiringError::Shape);
        }
        let blocks = placed_raw
            .into_iter()
            .map(|(kind, base, b_vars, _k_vars, vars)| PlacedBlock {
                kind,
                b_vars,
                vars,
                hi_scale: eq_at_index_safe(&r[vars..], base >> vars),
            })
            .collect::<Vec<_>>();
        let sources = Sources::new(&r, &blocks);
        Ok(WiringChallenges { r, legacy_e: None, blocks, sources })
    }

    fn bind_explicit(&self, h: &mut PublicHeader<'_>) {
        let mut bytes = Vec::with_capacity(
            72 + 16 * (self.equal.len() + self.word_copies.len() + self.fixed_words.len())
                + 9 * self.fixed.len()
                + 17 * (self.subword_copies.len() + self.subword_fixed.len())
                + 48 * self.strided_copies.len()
                + 32 * self.strided_zeros.len()
                + 24 * self.fixed_word_slices.len()
                + 8 * self.fixed_word_slices.iter().map(|s| s.values.len()).sum::<usize>(),
        );
        for len in [
            self.equal.len(),
            self.fixed.len(),
            self.word_copies.len(),
            self.fixed_words.len(),
            self.subword_copies.len(),
            self.subword_fixed.len(),
            self.strided_copies.len(),
            self.strided_zeros.len(),
            self.fixed_word_slices.len(),
        ] {
            bytes.extend_from_slice(&(len as u64).to_le_bytes());
        }
        for &(p, q) in &self.equal {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.extend_from_slice(&(q as u64).to_le_bytes());
        }
        for &(p, c) in &self.fixed {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.push(c as u8);
        }
        for &(wp, wq) in &self.word_copies {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&(wq as u64).to_le_bytes());
        }
        for &(wp, v) in &self.fixed_words {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        for &(p, q, len) in &self.subword_copies {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.extend_from_slice(&(q as u64).to_le_bytes());
            bytes.push(len);
        }
        for &(p, v, len) in &self.subword_fixed {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.extend_from_slice(&(v & mask_u64_bits(len)).to_le_bytes());
            bytes.push(len);
        }
        for sc in &self.strided_copies {
            for v in [sc.src_bit, sc.src_stride, sc.dst_bit, sc.dst_stride, sc.count, sc.bit_width] {
                bytes.extend_from_slice(&(v as u64).to_le_bytes());
            }
        }
        for sz in &self.strided_zeros {
            for v in [sz.start_bit, sz.stride, sz.count, sz.bit_width] {
                bytes.extend_from_slice(&(v as u64).to_le_bytes());
            }
        }
        for fs in &self.fixed_word_slices {
            bytes.extend_from_slice(&(fs.start_bit as u64).to_le_bytes());
            bytes.extend_from_slice(&(fs.stride_words as u64).to_le_bytes());
            bytes.extend_from_slice(&(fs.values.len() as u64).to_le_bytes());
            for &v in &fs.values {
                bytes.extend_from_slice(&v.to_le_bytes());
            }
        }
        // The families after the nine lists, led by their nonzero count, so a wiring without
        // families binds the bytes it bound before they existed.
        if !self.families.is_empty() {
            bytes.extend_from_slice(&(self.families.len() as u64).to_le_bytes());
            for f in &self.families {
                for v in family_words(f) {
                    bytes.extend_from_slice(&v.to_le_bytes());
                }
            }
        }
        h.absorb_header(LABEL_COMPACT, &bytes);
    }

    /// Hand every nonzero contribution `(x, e)` to `W(x)` to `emit` (a position may be handed
    /// several contributions, which add).
    /// Every public weight, one table bit at a time: `emit(pos, e)`, with repeats (equal
    /// positions add). The literal expansion of [`Self::for_each_weight_split`], which the tests
    /// read the weights from.
    #[cfg(test)]
    fn for_each_weight(&self, ch: &WiringChallenges, emit: impl FnMut(usize, BinExt)) {
        struct Bits<F>(F);
        impl<F: FnMut(usize, BinExt)> WeightTarget<BinExt> for Bits<F> {
            fn bit(&mut self, pos: usize, c: Coef) {
                (self.0)(pos, c.e);
            }
            fn run(&mut self, pos: usize, len: usize, c: Coef, weights: &[BinExt]) {
                for (b, &x) in weights[..len].iter().enumerate() {
                    (self.0)(pos + b, c.e * x);
                }
            }
        }
        self.for_each_weight_split(ch, &mut Bits(emit));
    }

    /// Every public weight, a run of bits inside one word at a time where the weight of its bit
    /// `b` is `e eq(r[..k], b)` (word and subword copies and constants, word slices, strided rules
    /// whose runs stay inside a word), else one bit at a time.
    fn for_each_weight_split<E: ChallengeField>(&self, ch: &WiringChallenges<E>, target: &mut impl WeightTarget<E>) {
        if let Some(e) = &ch.legacy_e {
            for (i, &(p, q)) in self.equal.iter().enumerate() {
                target.bit(p, Coef::explicit(e.at(i)));
                target.bit(q, Coef::explicit(e.at(i)));
            }
            for (k, &(p, _)) in self.fixed.iter().enumerate() {
                target.bit(p, Coef::explicit(e.at(self.equal.len() + k)));
            }
            return;
        }
        let eq_r6 = (ch.r.len() >= 6).then(|| eq_table(&ch.r[..6]));
        for b in 0..ch.blocks.len() {
            self.for_each_weight_in(ch, b, 0..self.block_len(ch.blocks[b].kind), eq_r6.as_deref(), target);
        }
    }

    /// The constraints of a block of `kind`.
    fn block_len(&self, kind: BlockKind) -> usize {
        match kind {
            BlockKind::LegacyEqual => self.equal.len(),
            BlockKind::LegacyFixed => self.fixed.len(),
            BlockKind::WordCopies => self.word_copies.len(),
            BlockKind::FixedWords => self.fixed_words.len(),
            BlockKind::SubwordCopies => self.subword_copies.len(),
            BlockKind::SubwordFixed => self.subword_fixed.len(),
            BlockKind::StridedCopy(idx) => self.strided_copies[idx].count,
            BlockKind::StridedZero(idx) => self.strided_zeros[idx].count,
            BlockKind::FixedWordSlice(idx) => self.fixed_word_slices[idx].values.len(),
            BlockKind::Family(idx) => self.families[idx].records(),
        }
    }

    /// Constraint `k`'s weight `hi_scale eq(r_k, k)` in compact block `b`, with its source for a
    /// packed record.
    #[inline(always)]
    fn coef<E: ChallengeField>(ch: &WiringChallenges<E>, b: usize, k: usize) -> Coef<E> {
        let lv = ch.sources.lo_vars[b];
        let e = ch.sources.lo[b][k & ((1 << lv) - 1)] * ch.sources.hi[b][k >> lv];
        if k as u64 >> 32 == 0 && b >> 31 == 0 { Coef { e, src: ((b as u64) << 32) | k as u64 } } else { Coef::explicit(e) }
    }

    /// The word copies and subword copies for the device ([`crate::gpu::CopyLists`]), each with
    /// its compact block's factors in [`SharedFactors`]; a list whose block weighs nothing is
    /// empty. Positions fit 32 bits in a table of at most `2^32` bits.
    #[cfg(feature = "vulkan")]
    fn copy_lists<E: ChallengeField>(&self, ch: &WiringChallenges<E>) -> (Vec<u32>, Vec<u32>, [(u32, u32, u32); 2]) {
        let (lo_at, hi_at) = SharedFactors::layout(&ch.sources);
        let block = |kind: BlockKind| ch.blocks.iter().position(|b| b.kind == kind && b.hi_scale != E::ZERO);
        let factors = |b: Option<usize>| b.map_or((0, 0, 0), |b| (lo_at[b], hi_at[b], ch.sources.lo_vars[b]));
        let (bw, bs) = (block(BlockKind::WordCopies), block(BlockKind::SubwordCopies));
        let mut words = vec![0u32; if bw.is_some() { 2 * self.word_copies.len() } else { 0 }];
        let mut subwords = vec![0u32; if bs.is_some() { 3 * self.subword_copies.len() } else { 0 }];
        par::for_each_chunk_mut(&mut words, 2 << 14, |off, part| {
            for (i, x) in part.iter_mut().enumerate() {
                let (p, q) = self.word_copies[(off + i) / 2];
                *x = if (off + i) % 2 == 0 { p as u32 } else { q as u32 };
            }
        });
        par::for_each_chunk_mut(&mut subwords, 3 << 14, |off, part| {
            for (i, x) in part.iter_mut().enumerate() {
                let (p, q, len) = self.subword_copies[(off + i) / 3];
                *x = match (off + i) % 3 {
                    0 => p as u32,
                    1 => q as u32,
                    _ => len as u32,
                };
            }
        });
        (words, subwords, [factors(bw), factors(bs)])
    }

    /// One run of a copy the device left to the host: list `0` (word copies) or `1` (subword
    /// copies), side `0` (the first position) or `1`, constraint `k`, as
    /// [`Self::for_each_weight_in`] sends it.
    fn copy_run<E: ChallengeField>(&self, ch: &WiringChallenges<E>, list: u8, side: u8, k: usize, eq_r6: Option<&[E]>, target: &mut impl WeightTarget<E>) {
        let eq6 = eq_r6.expect("six challenges");
        let kind = if list == 0 { BlockKind::WordCopies } else { BlockKind::SubwordCopies };
        let b = ch.blocks.iter().position(|b| b.kind == kind).expect("a copy list's compact block");
        let e = Self::coef(ch, b, k);
        if list == 0 {
            let (wp, wq) = self.word_copies[k];
            target.run((if side == 0 { wp } else { wq }) << 6, 64, e, eq6);
        } else {
            let (p, q, len) = self.subword_copies[k];
            send_run(target, if side == 0 { p } else { q }, len as usize, e, eq6);
        }
    }

    /// [`Self::for_each_weight_split`] on constraints `ks` of block `b` of `ch` (compact
    /// numbering); `eq_r6` is `eq(r[..6], .)`.
    fn for_each_weight_in<E: ChallengeField>(
        &self,
        ch: &WiringChallenges<E>,
        b: usize,
        ks: core::ops::Range<usize>,
        eq_r6: Option<&[E]>,
        target: &mut impl WeightTarget<E>,
    ) {
        let blk = &ch.blocks[b];
        if blk.hi_scale == E::ZERO || ks.is_empty() {
            return;
        }
        let r_b = &ch.r[..blk.b_vars];
        let coef = |k: usize| Self::coef(ch, b, k);
        match blk.kind {
            BlockKind::LegacyEqual => {
                for (k, &(p, q)) in self.equal.iter().enumerate().take(ks.end).skip(ks.start) {
                    let e = coef(k);
                    target.bit(p, e);
                    target.bit(q, e);
                }
            }
            BlockKind::LegacyFixed => {
                for (k, &(p, _)) in self.fixed.iter().enumerate().take(ks.end).skip(ks.start) {
                    target.bit(p, coef(k));
                }
            }
            BlockKind::WordCopies => {
                let eq6 = eq_r6.expect("six challenges");
                for (k, &(wp, wq)) in self.word_copies.iter().enumerate().take(ks.end).skip(ks.start) {
                    let e = coef(k);
                    target.run(wp << 6, 64, e, eq6);
                    target.run(wq << 6, 64, e, eq6);
                }
            }
            BlockKind::FixedWords => {
                let eq6 = eq_r6.expect("six challenges");
                for (k, &(wp, _)) in self.fixed_words.iter().enumerate().take(ks.end).skip(ks.start) {
                    target.run(wp << 6, 64, coef(k), eq6);
                }
            }
            BlockKind::SubwordCopies => {
                let eq6 = eq_r6.expect("six challenges");
                for (k, &(p, q, len)) in self.subword_copies.iter().enumerate().take(ks.end).skip(ks.start) {
                    let e = coef(k);
                    send_run(target, p, len as usize, e, eq6);
                    send_run(target, q, len as usize, e, eq6);
                }
            }
            BlockKind::SubwordFixed => {
                let eq6 = eq_r6.expect("six challenges");
                for (k, &(p, _, len)) in self.subword_fixed.iter().enumerate().take(ks.end).skip(ks.start) {
                    send_run(target, p, len as usize, coef(k), eq6);
                }
            }
            BlockKind::StridedCopy(idx) => {
                let sc = &self.strided_copies[idx];
                let eq_b = eq_table(r_b);
                for k in ks.start..ks.end.min(sc.count) {
                    let e = coef(k);
                    send_run(target, sc.src_bit + k * sc.src_stride, sc.bit_width, e, &eq_b);
                    send_run(target, sc.dst_bit + k * sc.dst_stride, sc.bit_width, e, &eq_b);
                }
            }
            BlockKind::StridedZero(idx) => {
                let sz = &self.strided_zeros[idx];
                let eq_b = eq_table(r_b);
                for k in ks.start..ks.end.min(sz.count) {
                    send_run(target, sz.start_bit + k * sz.stride, sz.bit_width, coef(k), &eq_b);
                }
            }
            BlockKind::FixedWordSlice(idx) => {
                let fs = &self.fixed_word_slices[idx];
                let eq6 = eq_r6.expect("six challenges");
                let w0 = fs.start_bit >> 6;
                for k in ks.start..ks.end.min(fs.values.len()) {
                    target.run((w0 + k * fs.stride_words) << 6, 64, coef(k), eq6);
                }
            }
            BlockKind::Family(idx) => {
                let f = &self.families[idx];
                let eq6 = eq_r6.expect("six challenges");
                let pv = f.port_vars();
                for k in ks.start..ks.end.min(f.records()) {
                    let (i, p) = (k >> pv, k & ((1 << pv) - 1));
                    if p >= f.ports.len() {
                        continue;
                    }
                    let e = coef(k);
                    send_run(target, f.src(i, p), f.w, e, eq6);
                    send_run(target, f.dst(i, p), f.w, e, eq6);
                }
            }
        }
    }

    // T[i,j] = sum_word W(word,i) m(word,j). The diagonal is the claim.
    // Folding the same variable on both axes gives another such matrix.
    // This answers the first six rounds without expanding either bit table.
    // The block's weights then come from `record`, bound at the six rounds' point: equal
    // positions add, including cancellations.
    fn packed_sumcheck_in<E: ChallengeField>(
        words: &[u64], mut cross: Vec<E>, device: Option<OnDevice<'_, E>>, record: PackedRecord<E>, sources: &Sources<E>, tx: &mut Tx<'_, E>,
    ) -> (Vec<[E; 2]>, Vec<E>, E) {
        assert!(words.len().is_power_of_two());
        let n = words.len().trailing_zeros() as usize + 6;
        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);
        for k in 0..6 {
            let width = 64 >> k;
            let at = |i: usize, j: usize| cross[i * width + j];
            let (mut c0, mut c2) = (E::ZERO, E::ZERO);
            for i in (0..width).step_by(2) {
                c0 ^= at(i, i);
                c2 ^= at(i, i) ^ at(i, i + 1) ^ at(i + 1, i) ^ at(i + 1, i + 1);
            }
            rounds.push(tx.send_pair(LABEL_ROUND, [c0, c2]));
            let r = tx.draw_challenge();
            point.push(r);
            let half = width / 2;
            for i in 0..half {
                for j in 0..half {
                    let p = 2 * (i * width + j);
                    let a = cross[p];
                    let b = cross[p + 1] ^ cross[p + width];
                    let d = cross[p + width + 1];
                    cross[i * half + j] = a ^ r * (b ^ r * (a ^ b ^ d));
                }
            }
        }
        let eq: [E; 64] = eq_table(&point).try_into().unwrap();
        let mut phase = crate::slab::PhaseTimer::start();
        if let Some(device) = device {
            #[cfg(feature = "vulkan")]
            if let Some(value) = crate::quad::prove_c02_rounds_on_wiring_block(
                device.gpu,
                device.slot,
                &group_scales(&eq, &device.shapes),
                words,
                &eq,
                || record.bind(&eq, words.len(), sources),
                LABEL_ROUND,
                tx,
                &mut rounds,
                &mut point,
            ) {
                phase.lap("wiring block: device rounds");
                return (rounds, point, value);
            }
            #[cfg(not(feature = "vulkan"))]
            match device.0 {}
        }
        let w = record.bind(&eq, words.len(), sources);
        phase.lap("wiring block: bound weights");
        let value = crate::quad::prove_c02_rounds_on_words(w, words, &eq, LABEL_ROUND, tx, &mut rounds, &mut point);
        phase.lap("wiring block: word rounds");
        (rounds, point, value)
    }

    fn block_sumcheck_in<E: ChallengeField>(
        words: &[u64], w: Vec<E>, tx: &mut Tx<'_, E>,
    ) -> (Vec<[E; 2]>, Vec<E>, E) {
        let n = w.len().trailing_zeros() as usize;
        // Round 0 reads the block as bits.
        let (mut c0, mut c2) = (E::ZERO, E::ZERO);
        for (j, pair) in w.chunks_exact(2).enumerate() {
            let bits = (words[j / 32] >> (2 * (j % 32))) & 3;
            if bits & 1 == 1 {
                c0 ^= pair[0];
            }
            if bits == 1 || bits == 2 {
                c2 ^= pair[0] ^ pair[1];
            }
        }
        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);
        rounds.push(tx.send_pair(LABEL_ROUND, [c0, c2]));
        let r = tx.draw_challenge();
        point.push(r);
        // `lo + r (lo + hi)` for the bit pair `lo | hi << 1`.
        let folded = [E::ZERO, E::ONE ^ r, r, E::ONE];
        let m: Vec<E> =
            (0..1usize << (n - 1)).map(|j| folded[((words[j / 32] >> (2 * (j % 32))) & 3) as usize]).collect();
        Self::finish_block(fold(&w, r), m, rounds, point, tx)
    }

    fn finish_block<E: ChallengeField>(
        w: Vec<E>, m: Vec<E>, mut rounds: Vec<[E; 2]>, mut point: Vec<E>, tx: &mut Tx<'_, E>,
    ) -> (Vec<[E; 2]>, Vec<E>, E) {
        let (sent, bound, value) = crate::quad::prove_c02_rounds(w, m, LABEL_ROUND, tx);
        rounds.extend(sent);
        point.extend(bound);
        (rounds, point, value)
    }
}

/// `point || sel`, the table point of a block point: `sel` the block's offset bits.
fn block_table_point<E: ChallengeField>(point: &[E], off: usize, vars: usize, n: usize) -> Vec<E> {
    let sel = off >> vars;
    point.iter().copied().chain((0..n - vars).map(|i| if (sel >> i) & 1 == 1 { E::ONE } else { E::ZERO })).collect()
}

/// Variables of the smallest block the prover keeps packed ([`packed_blocks`]).
pub(crate) const PACKED_MIN_VARS: usize = 16;

/// The touched blocks the prover keeps packed: every one of at least `2^16` bits. A packed block's
/// weights are a record of its bits and runs, filled in the same single walk of the constraints as
/// every other block's, and its matrix and sum-check cost what its words and records hold; a dense
/// block's weights are a table of a `BinExt` for each of its bits (a `2^25`-bit block is 1.3 GB).
/// The receiver does not see the choice: both forms send the same rounds.
fn packed_blocks(cover: &[(usize, usize)], blocks: &[usize]) -> Vec<bool> {
    let mut selected = vec![false; cover.len()];
    for &i in blocks {
        selected[i] = cover[i].1 >= PACKED_MIN_VARS;
    }
    selected
}

/// The hiding run at `GF(2^320)`: [`ExplicitWiring`].
impl Coprocessor for Wiring {
    type Proof = WiringProof;
    type Error = WiringError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        self.explicit().hidden_shape(layout)
    }

    fn prove_in(&self, table: &Bits<'_>, rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(WiringProof, Vec<Claim>), WiringError> {
        self.explicit().prove_in(table, rng, tx)
    }

    fn verify_in<A: Algebra>(
        &self, layout: &Layout, proof: &WiringProof, a: &mut A, t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, WiringError> {
        self.explicit().verify_in(layout, proof, a, t)
    }
}

/// The wiring with its lists bound in the transcript (the header [`Wiring::bind_explicit`]
/// writes), over the challenge field `E`: the hiding run of a slab circuit. [`Wiring::explicit`]
/// makes it over `GF(2^320)`; [`Self::over`] changes the field.
pub struct ExplicitWiring<'a, E: MulField = BinExt> {
    wiring: &'a Wiring,
    /// The challenge field the proof runs over ([`Self::over`]).
    field: core::marker::PhantomData<E>,
}

impl<'a, E: MulField> ExplicitWiring<'a, E> {
    /// The same wiring over the challenge field `F`.
    pub fn over<F: MulField>(self) -> ExplicitWiring<'a, F> {
        ExplicitWiring { wiring: self.wiring, field: core::marker::PhantomData }
    }
}

impl<E: MulField> Coprocessor<E> for ExplicitWiring<'_, E> {
    type Proof = WiringProof<E>;
    type Error = WiringError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        let cover = cover(layout);
        let touched = self.wiring.touched_blocks(&cover);
        let sends: usize = (0..cover.len()).filter(|&i| touched[i]).map(|i| 1 + 2 * cover[i].1 + 1).sum();
        HiddenShape { sends, products: 0 }
    }

    fn prove_in(&self, table: &Bits<'_>, rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(WiringProof<E>, Vec<Claim<E>>), WiringError> {
        self.wiring.prove_bound(false, table, rng, tx)
    }

    fn verify_in<A: Algebra<E>>(
        &self, layout: &Layout, proof: &WiringProof<E>, a: &mut A, t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, WiringError> {
        self.wiring.verify_bound(false, layout, proof, a, t)
    }
}

impl<E: MulField> CoProver<E> for ExplicitWiring<'_, E> {
    type Proof = WiringProof<E>;
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WiringProof<E>, Vec<Claim<E>>), WiringError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: MulField> CoVerifier<E> for ExplicitWiring<'_, E> {
    type Proof = WiringProof<E>;
    type Error = WiringError;

    fn verify(&self, layout: &Layout, proof: &WiringProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, WiringError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// The header word of a generated wiring ([`Wiring::generated`]): `"WIREGEN2"` read as a
/// little-endian word.
pub const WIREGEN2: u64 = u64::from_le_bytes(*b"WIREGEN2");

/// Transparent compact wiring derived from a public, versioned statement.
/// See [`Wiring::generated`] for the required binding invariant.
pub struct GeneratedWiring<'a, E: MulField = BinExt> {
    wiring: &'a Wiring,
    /// The challenge field the proof runs over ([`Self::over`]).
    field: core::marker::PhantomData<E>,
}

impl<'a, E: MulField> GeneratedWiring<'a, E> {
    /// The same generated wiring over the challenge field `F` ([`Wiring::generated`] makes it
    /// over `GF(2^320)`): the constraints and the header are the field's alone.
    pub fn over<F: MulField>(self) -> GeneratedWiring<'a, F> {
        GeneratedWiring { wiring: self.wiring, field: core::marker::PhantomData }
    }
}

impl<E: MulField> CoProver<E> for GeneratedWiring<'_, E> {
    type Proof = WiringProof<E>;
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WiringProof<E>, Vec<Claim<E>>), WiringError> {
        self.wiring.prove_bound(true, table, rng, &mut Tx::plain(t))
    }
}

impl<E: MulField> CoVerifier<E> for GeneratedWiring<'_, E> {
    type Proof = WiringProof<E>;
    type Error = WiringError;

    fn verify(&self, layout: &Layout, proof: &WiringProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, WiringError> {
        self.wiring.verify_bound(true, layout, proof, &mut Plain, t)
    }
}

impl Wiring {
    /// The public wiring with the header word [`WIREGEN2`] in place of its lists: for a wiring
    /// the verifier derives deterministically from what the transcript already bound (a
    /// transparent slab proof's statement, absorbed with the commitment, determines its plan).
    /// Never take a constraint list on trust from a prover. This changes only transcript
    /// framing: bounds, challenge placement, weights, constants and every arithmetic check still
    /// use the full lists.
    pub fn generated(&self) -> GeneratedWiring<'_> {
        GeneratedWiring { wiring: self, field: core::marker::PhantomData }
    }

    /// The wiring with its lists bound in the transcript, over `GF(2^320)`: its hiding run
    /// ([`ExplicitWiring`], moved to another field by [`ExplicitWiring::over`]).
    pub fn explicit(&self) -> ExplicitWiring<'_> {
        ExplicitWiring { wiring: self, field: core::marker::PhantomData }
    }

    /// The parameters of the Lean verifier family `wiring` (`PanZk.Zkvm.TransparentWiring`) for
    /// [`Coprocessor::verify_in`] on `layout`: `bit_vars`, the number of segments and each one's
    /// `offset vars` (what [`cover`] reads), then the numbers [`Self::bind_explicit`] writes, in
    /// its order: the nine list lengths, then every list's entries (a `fixed` bit as 0 or 1, a
    /// subword constant unmasked, a word slice as `start_bit stride_words count values..`).
    pub fn transparent_shape(&self, layout: &Layout) -> Vec<u64> {
        let mut out = vec![layout.bit_vars() as u64, layout.segments().len() as u64];
        for s in layout.segments() {
            out.extend([s.offset as u64, s.vars as u64]);
        }
        out.extend(
            [
                self.equal.len(),
                self.fixed.len(),
                self.word_copies.len(),
                self.fixed_words.len(),
                self.subword_copies.len(),
                self.subword_fixed.len(),
                self.strided_copies.len(),
                self.strided_zeros.len(),
                self.fixed_word_slices.len(),
            ]
            .map(|n| n as u64),
        );
        for &(p, q) in &self.equal {
            out.extend([p as u64, q as u64]);
        }
        for &(p, c) in &self.fixed {
            out.extend([p as u64, u64::from(c)]);
        }
        for &(wp, wq) in &self.word_copies {
            out.extend([wp as u64, wq as u64]);
        }
        for &(wp, v) in &self.fixed_words {
            out.extend([wp as u64, v]);
        }
        for &(p, q, len) in &self.subword_copies {
            out.extend([p as u64, q as u64, u64::from(len)]);
        }
        for &(p, v, len) in &self.subword_fixed {
            out.extend([p as u64, v, u64::from(len)]);
        }
        for sc in &self.strided_copies {
            out.extend([sc.src_bit, sc.src_stride, sc.dst_bit, sc.dst_stride, sc.count, sc.bit_width].map(|v| v as u64));
        }
        for sz in &self.strided_zeros {
            out.extend([sz.start_bit, sz.stride, sz.count, sz.bit_width].map(|v| v as u64));
        }
        for fs in &self.fixed_word_slices {
            out.extend([fs.start_bit as u64, fs.stride_words as u64, fs.values.len() as u64]);
            out.extend(&fs.values);
        }
        if !self.families.is_empty() {
            out.push(self.families.len() as u64);
            out.extend(self.families.iter().flat_map(family_words));
        }
        out
    }

    fn prove_bound<E: MulField>(&self, generated: bool, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(WiringProof<E>, Vec<Claim<E>>), WiringError> {
        let n = table.layout.bit_vars();
        let mut phase = crate::slab::PhaseTimer::start();
        let r = tx.bind_public_header(|h| self.prover_challenges(table.layout, h, generated))?;
        phase.lap("wiring: header and challenges");
        let ch = self.weights_for(r)?;
        phase.lap("wiring: challenges and weights");
        let cover = cover(table.layout);
        // With a device, it takes the copy lists and marks the blocks they meet (inside an
        // explicit scope; [`crate::gpu::maybe_wiring_touch`]); the host marks the rest.
        #[cfg(feature = "vulkan")]
        let mut gpu = if ch.legacy_e.is_none() && n <= 32 {
            let cover32: Vec<(u32, u32)> = cover.iter().map(|&(off, vars)| (off as u32, (off + (1 << vars) - 1) as u32)).collect();
            crate::gpu::maybe_wiring_touch(table.words.len(), || self.copy_lists(&ch), &cover32)
        } else {
            None
        };
        #[cfg(feature = "vulkan")]
        let touched = match &gpu {
            Some((g, marked)) if g.lists => {
                let mut t = self.touched_blocks_in(&cover, false);
                t.iter_mut().zip(marked).for_each(|(t, &m)| *t |= m);
                t
            }
            _ => self.touched_blocks(&cover),
        };
        #[cfg(not(feature = "vulkan"))]
        let touched = self.touched_blocks(&cover);
        phase.lap("wiring: blocks the constraints touch");
        let blocks: Vec<usize> = (0..cover.len()).filter(|&i| touched[i]).collect();
        if crate::slab::trace_enabled() {
            let kinds: Vec<String> =
                ch.blocks.iter().map(|b| format!("{:?} 2^{}: {}", b.kind, b.vars, self.block_len(b.kind))).collect();
            let table_blocks: Vec<String> = blocks.iter().map(|&i| format!("2^{} at {}", cover[i].1, cover[i].0)).collect();
            eprintln!("wiring constraints: {}; table blocks {}", kinds.join(", "), table_blocks.join(", "));
        }
        let mut slot = vec![usize::MAX; cover.len()];
        for (j, &i) in blocks.iter().enumerate() {
            slot[i] = j;
        }

        let packed = packed_blocks(&cover, &blocks);
        // The packed blocks in order, and each one's slot among them.
        let packed_js: Vec<usize> = (0..blocks.len()).filter(|&j| packed[blocks[j]]).collect();
        let mut pslot = vec![usize::MAX; blocks.len()];
        for (p, &j) in packed_js.iter().enumerate() {
            pslot[j] = p;
        }
        let eq_r6 = (ch.r.len() >= 6).then(|| eq_table(&ch.r[..6]));
        // The device counts the copy lists' runs into the packed blocks and builds their entries
        // itself; the host walks the other constraints and the runs the device left to it.
        #[cfg(feature = "vulkan")]
        let device_lists: Option<Vec<(u8, u8, u32)>> = match gpu.as_mut() {
            Some((g, _)) if g.lists => {
                let slots: Vec<Option<u32>> = (0..cover.len()).map(|i| (slot[i] != usize::MAX && packed[i]).then(|| pslot[slot[i]] as u32)).collect();
                let over = crate::gpu::wiring_count(g, &slots, packed_js.len());
                phase.lap("wiring: copy runs counted on the device");
                over.map(|o| o.into_iter().map(|x| (x.list, x.side, x.k)).collect())
            }
            _ => None,
        };
        #[cfg(not(feature = "vulkan"))]
        let device_lists: Option<Vec<(u8, u8, u32)>> = None;
        let (mut w, records) = self.walk_blocks(&ch, &cover, &blocks, &packed, &slot, device_lists.as_deref(), eq_r6.as_deref())?;
        phase.lap("wiring: weight walk");
        let block_words = |i: usize| {
            let (off, vars) = cover[i];
            &table.words[off >> 6..(off + (1 << vars)) >> 6]
        };
        // Each packed block's run shapes in its device group order, once the device holds it.
        #[cfg_attr(not(feature = "vulkan"), allow(unused_mut))]
        let mut device_shapes: Vec<Option<Vec<(RunShape, Vec<E>)>>> = (0..blocks.len()).map(|_| None).collect();
        #[cfg(feature = "vulkan")]
        if let Some((g, _)) = gpu.as_ref().filter(|_| !packed_js.is_empty()) {
            let factors = SharedFactors::new(&ch.sources, packed_js.iter().map(|&j| records[j].values.as_slice()));
            // A block's words are read from the prover's resident table when it has one.
            let ranges: Vec<crate::gpu::TableRange<'_>> = packed_js.iter().map(|&j| crate::gpu::table_range(block_words(blocks[j]))).collect();
            let plans: Vec<crate::gpu::BlockPlan<'_>> = packed_js
                .iter()
                .enumerate()
                .map(|(p, &j)| crate::gpu::BlockPlan { words: ranges[p].words(), host: records[j].host_groups(|src| factors.ab(p, src, &ch.sources)), expand: None })
                .collect();
            if let Some(placed) = crate::gpu::wiring_place(g, plans, &factors.table) {
                let eq6 = eq_r6.as_deref().unwrap_or(&[]);
                for (&j, block) in packed_js.iter().zip(placed) {
                    let shapes = records[j].raw_shapes(&block.raw, eq6);
                    w[j] = matrix(&block.sums, &shapes);
                    device_shapes[j] = Some(shapes);
                }
            }
        }
        for (j, &i) in blocks.iter().enumerate() {
            if packed[i] && device_shapes[j].is_none() {
                w[j] = records[j].cross(block_words(i), &ch.sources);
            }
        }
        phase.lap("wiring: block matrices");

        let sums: Vec<E> = blocks
            .iter()
            .zip(&w)
            .map(|(&i, wb)| {
                let mut acc = E::ZERO;
                if packed[i] {
                    return wb.chunks_exact(64).enumerate().fold(acc, |a, (j, row)| a ^ row[j]);
                }
                for (k, &word) in block_words(i).iter().enumerate() {
                    let mut bits = word;
                    while bits != 0 {
                        acc ^= wb[(k << 6) | bits.trailing_zeros() as usize];
                        bits &= bits - 1;
                    }
                }
                acc
            })
            .collect();
        let sent_sums = tx.send(LABEL_PARTS, &sums);
        phase.lap("wiring: block sums");

        let mut parts = Vec::with_capacity(blocks.len());
        let mut claims = Vec::with_capacity(blocks.len());
        for (j, ((((&i, wb), record), shapes), sent_sum)) in blocks.iter().zip(w).zip(records).zip(device_shapes).zip(sent_sums).enumerate() {
            let (off, vars) = cover[i];
            let (rounds, point, value) = if packed[i] {
                #[cfg(feature = "vulkan")]
                let device = shapes.map(|shapes| OnDevice { gpu: &gpu.as_ref().expect("a placed block's device").0, slot: pslot[j], shapes });
                #[cfg(not(feature = "vulkan"))]
                let device: Option<OnDevice<'_, E>> = {
                    let _ = (j, shapes);
                    None
                };
                Self::packed_sumcheck_in(block_words(i), wb, device, record, &ch.sources, tx)
            } else {
                Self::block_sumcheck_in(block_words(i), wb, tx)
            };
            let sent_value = tx.send(LABEL_VALUE, &[value])[0];
            claims.push((block_table_point(&point, off, vars, n), value));
            parts.push(WiringPart { sum: sent_sum, rounds, value: sent_value });
        }
        phase.lap("wiring: block sum-checks");
        Ok((WiringProof { parts }, claims))
    }

    /// The walk of the weights into the touched blocks `blocks` of `cover`: per block, its bit table
    /// (a block that is not packed) or its record (a packed one), summed over the walk's tasks.
    /// `device_lists`: the copy runs a device counted, walked here run by run. Shared by the block
    /// sum-checks ([`Self::prove_bound`]) and the linear claim ([`LinearWiring`]).
    #[allow(clippy::too_many_arguments)]
    fn walk_blocks<E: ChallengeField>(
        &self,
        ch: &WiringChallenges<E>,
        cover: &[(usize, usize)],
        blocks: &[usize],
        packed: &[bool],
        slot: &[usize],
        device_lists: Option<&[(u8, u8, u32)]>,
        eq_r6: Option<&[E]>,
    ) -> Result<(Vec<Vec<E>>, Vec<PackedRecord<E>>), WiringError> {
        // Each block's weights: a block's own bit table, or for a packed block the record of its
        // bits and runs, from which its 64 x 64 matrix `T[b][j] = sum W(64 word + b) bit_j(m(word))`
        // is computed across the pool ([`PackedRecord::cross`]) and its word weights are bound
        // after its six rounds. The walk runs across the pool, each task over its own ranges of
        // constraints into its own tables and records, which are then added up block by block
        // (every weight is a sum, so the split does not change it).
        let sizes: Vec<usize> = blocks.iter().map(|&i| if packed[i] { 0 } else { 1 << cover[i].1 }).collect();
        struct Sort<'a, E: ChallengeField> {
            cover: &'a [(usize, usize)],
            slot: &'a [usize],
            packed: &'a [bool],
            sizes: &'a [usize],
            /// Per unpacked block, its bit table once a weight lands in it.
            w: Vec<Option<Vec<E>>>,
            /// Per packed block, its weights for binding after the six rounds.
            records: Vec<PackedRecord<E>>,
            last: usize,
            stray: bool,
        }
        impl<E: ChallengeField> Sort<'_, E> {
            fn block(&mut self, pos: usize) -> usize {
                let (off, vars) = self.cover[self.last];
                if pos < off || pos >= off + (1 << vars) {
                    self.last = block_of(self.cover, pos);
                }
                self.last
            }

            fn table(&mut self, j: usize) -> &mut [E] {
                let n = self.sizes[j];
                self.w[j].get_or_insert_with(|| vec![E::ZERO; n])
            }
        }
        impl<E: ChallengeField> WeightTarget<E> for Sort<'_, E> {
            fn bit(&mut self, pos: usize, c: Coef<E>) {
                let last = self.block(pos);
                match self.slot[last] {
                    usize::MAX => self.stray = true,
                    j if self.packed[last] => self.records[j].bit((pos - self.cover[last].0) / 64, pos % 64, c),
                    j => {
                        let off = self.cover[last].0;
                        self.table(j)[pos - off] ^= c.e;
                    }
                }
            }
            fn run(&mut self, pos: usize, len: usize, c: Coef<E>, weights: &[E]) {
                let last = self.block(pos);
                let (off, vars) = self.cover[last];
                if pos + len > off + (1 << vars) {
                    // A block smaller than the run: bit by bit.
                    for (b, &x) in weights[..len].iter().enumerate() {
                        self.bit(pos + b, Coef::explicit(c.e * x));
                    }
                    return;
                }
                match self.slot[last] {
                    usize::MAX => self.stray = true,
                    j if self.packed[last] => self.records[j].run((pos - off) / 64, (pos % 64, len, weights.len()), c, weights),
                    j => {
                        let base = pos - off;
                        let t = self.table(j);
                        for (b, &x) in weights[..len].iter().enumerate() {
                            t[base + b] ^= c.e * x;
                        }
                    }
                }
            }
        }
        let new_sort = || Sort {
            cover: &cover,
            slot: &slot,
            packed: &packed,
            sizes: &sizes,
            w: (0..blocks.len()).map(|_| None).collect(),
            records: (0..blocks.len()).map(|_| PackedRecord::default()).collect(),
            last: 0,
            stray: false,
        };
        let parts: Vec<Sort<'_, E>> = if ch.legacy_e.is_some() {
            let mut sort = new_sort();
            self.for_each_weight_split(&ch, &mut sort);
            vec![sort]
        } else {
            // Ranges of about equal numbers of constraints, a block split where a range ends.
            let on_device = |kind: BlockKind| device_lists.is_some() && matches!(kind, BlockKind::WordCopies | BlockKind::SubwordCopies);
            let lens: Vec<usize> = ch
                .blocks
                .iter()
                .map(|b| if b.hi_scale == E::ZERO || on_device(b.kind) { 0 } else { self.block_len(b.kind) })
                .collect();
            let per = lens.iter().sum::<usize>().div_ceil(4 * par::threads()).max(1 << 12);
            let mut pieces: Vec<Vec<(usize, core::ops::Range<usize>)>> = vec![Vec::new()];
            let mut room = per;
            for (b, &len) in lens.iter().enumerate() {
                let mut k = 0;
                while k < len {
                    let take = room.min(len - k);
                    pieces.last_mut().expect("a piece").push((b, k..k + take));
                    (k, room) = (k + take, room - take);
                    if room == 0 {
                        pieces.push(Vec::new());
                        room = per;
                    }
                }
            }
            let mut parts = par::map_range(pieces.len(), 1, |t| {
                let mut sort = new_sort();
                for (b, ks) in &pieces[t] {
                    self.for_each_weight_in(&ch, *b, ks.clone(), eq_r6.as_deref(), &mut sort);
                }
                sort
            });
            if let Some(over) = &device_lists {
                const CHUNK: usize = 1 << 14;
                parts.extend(par::map_range(over.len().div_ceil(CHUNK), 1, |t| {
                    let mut sort = new_sort();
                    for &(list, side, k) in &over[t * CHUNK..((t + 1) * CHUNK).min(over.len())] {
                        self.copy_run(&ch, list, side, k as usize, eq_r6.as_deref(), &mut sort);
                    }
                    sort
                }));
            }
            parts
        };
        let stray = parts.iter().any(|p| p.stray);
        let mut w_parts: Vec<Vec<Vec<E>>> = (0..blocks.len()).map(|_| Vec::new()).collect();
        let mut rec_parts: Vec<Vec<PackedRecord<E>>> = (0..blocks.len()).map(|_| Vec::new()).collect();
        for part in parts {
            for (j, t) in part.w.into_iter().enumerate() {
                w_parts[j].extend(t);
            }
            for (j, r) in part.records.into_iter().enumerate() {
                if r.len() != 0 || !r.shapes.is_empty() {
                    rec_parts[j].push(r);
                }
            }
        }
        let summed: Vec<Vec<E>> = par::map_range(blocks.len(), 1, |j| {
            let mut tables = w_parts[j].iter();
            match tables.next() {
                None => vec![E::ZERO; sizes[j]],
                Some(first) => {
                    let mut w = first.clone();
                    for t in tables {
                        w.iter_mut().zip(t).for_each(|(a, b)| *a ^= *b);
                    }
                    w
                }
            }
        });
        drop(w_parts);
        let records = rec_parts.into_iter().map(PackedRecord::merged).collect();
        if stray {
            // `touched_blocks` and `for_each_weight` disagree: a bug here, never the prover's input.
            return Err(WiringError::Shape);
        }
        Ok((summed, records))
    }

    fn verify_bound<E: MulField, A: Algebra<E>>(
        &self,
        generated: bool,
        layout: &Layout,
        proof: &WiringProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, WiringError> {
        let n = layout.bit_vars();
        self.header_in(layout, &mut PublicHeader::new(t), generated)?;
        let (blocks, words, bw) = self.receiver_words(layout);
        let sent = received(&blocks, proof)?;
        // The receiver of `Dsig.Verifier.WiringC.receive`; an evaluation it marks failed is a
        // refusal.
        let program = crate::native::wiring::Program::new(&words, bw as u64, blocks.len() as u64);
        let (point, values) = crate::native::wiring::run(a, t, program.as_ref(), &sent).ok_or(WiringError::Final)?;
        let mut at = point.len() - blocks.iter().map(|&(_, vars)| vars).sum::<usize>();
        let mut claims = Vec::with_capacity(blocks.len());
        for (&(off, vars), value) in blocks.iter().zip(values) {
            claims.push((block_table_point(&point[at..at + vars], off, vars, n), value));
            at += vars;
        }
        Ok(claims)
    }
}

/// The values of a proof in the order the receiver takes them: the blocks' shares, then per block
/// its rounds and its value. Refuses a proof of another shape.
fn received<E: ChallengeField>(blocks: &[(usize, usize)], proof: &WiringProof<E>) -> Result<Vec<E>, WiringError> {
    if proof.parts.len() != blocks.len() || blocks.iter().zip(&proof.parts).any(|(&(_, vars), part)| part.rounds.len() != vars) {
        return Err(WiringError::Shape);
    }
    let mut sent: Vec<E> = proof.parts.iter().map(|p| p.sum).collect();
    for part in &proof.parts {
        sent.extend(part.rounds.iter().flatten());
        sent.push(part.value);
    }
    Ok(sent)
}

impl Wiring {
    /// The compiled receiver's statement on `layout`: the touched blocks of [`cover`] in order,
    /// the words `WiringC.receive` reads (`words`, then each touched block's offset and
    /// variables) and the number of words before the block list. They are functions of the
    /// wiring and the layout alone, so a proof's run (`ReceiverRun`) has exactly these words.
    pub(crate) fn receiver_words(&self, layout: &Layout) -> (Vec<(usize, usize)>, Vec<u64>, usize) {
        let cover = cover(layout);
        let touched = self.touched_blocks(&cover);
        let blocks: Vec<(usize, usize)> = (0..cover.len()).filter(|&i| touched[i]).map(|i| cover[i]).collect();
        let mut words = words(self, layout.bit_vars());
        let bw = words.len();
        words.extend(blocks.iter().flat_map(|&(off, vars)| [off as u64, vars as u64]));
        (blocks, words, bw)
    }

    /// The compiled receiver's statement as a [`crate::slab_circuit::ReceiverRun`] records it:
    /// `(a, b, words)`, `a` the words before the block list and `b` the touched blocks. A verified
    /// cycle leaf's recorded rows are emitted from these (`leaf-rows wiring`), before any proof.
    pub fn receiver_statement(&self, layout: &Layout) -> (u64, u64, Vec<u64>) {
        let (blocks, words, bw) = self.receiver_words(layout);
        (bw as u64, blocks.len() as u64, words)
    }

    /// This wiring's run of the flat verifier (`crate::flat_lean`): its header's words (the word
    /// [`WIREGEN2`] when `generated`, else its lists), the receiver's words with the touched blocks
    /// appended (`a` the words before them, `b` their number), and each block's claim, its value
    /// (the receiver pushes the blocks' values last) at its `vars` draws (the receiver draws the
    /// blocks' points last, in order) followed by the block's selector bits
    /// ([`block_table_point`]).
    pub(crate) fn flat_run<'p, E: MulField, A: Algebra<E>>(
        &self,
        generated: bool,
        layout: &Layout,
        proof: &WiringProof<E>,
    ) -> Result<crate::flat_lean::FlatRun<'p, A, E>, WiringError> {
        let (key, words) = self.key(generated, layout)?;
        std::sync::Arc::new(key).flat_run(proof, Vec::new(), Some(words))
    }

    /// The receiver's key of this wiring on `layout`, with the compiled receiver's words
    /// ([`Self::receiver_words`]).
    pub(crate) fn key(&self, generated: bool, layout: &Layout) -> Result<(crate::native::wiring::WiringKey, Vec<u64>), WiringError> {
        self.validate_bounds(layout)?;
        let (blocks, words, bw) = self.receiver_words(layout);
        if layout.bit_vars() < 6 || !crate::native::wiring::words_ok(&words) {
            return Err(WiringError::Shape);
        }
        let mut header = Vec::new();
        self.absorb_in(&mut PublicHeader::recording(&mut header), generated);
        Ok((crate::native::wiring::WiringKey::new(blocks, layout.bit_vars(), bw, header, &words), words))
    }

    /// The word of [`crate::wiring_lean::words`] that holds the first value of slice `k`, `words`
    /// those words.
    pub(crate) fn slice_value_word(&self, words: &[u64], k: usize) -> usize {
        let runs = self.subword_copies.len() + self.subword_fixed.len();
        let before = 10 + 2 * (self.equal.len() + self.fixed.len() + self.word_copies.len() + self.fixed_words.len()) + 3 * runs;
        words[before + 6 * self.strided_copies.len() + 4 * self.strided_zeros.len() + 4 * k + 3] as usize
    }

    /// The word of [`crate::wiring_lean::words`] that holds the value of `fixed_words[k]`.
    pub(crate) fn fixed_word_value_word(&self, k: usize) -> usize {
        10 + 2 * (self.equal.len() + self.fixed.len() + self.word_copies.len() + k) + 1
    }
}

impl crate::native::wiring::WiringKey {
    /// The flat verifier's run of the wiring this is the key of, with the values its public words
    /// fix (`public`) and the compiled receiver's words, if the caller has them.
    pub(crate) fn flat_run<'p, E: MulField, A: Algebra<E>>(
        self: std::sync::Arc<Self>,
        proof: &WiringProof<E>,
        public: Vec<(usize, u64)>,
        words: Option<Vec<u64>>,
    ) -> Result<crate::flat_lean::FlatRun<'p, A, E>, WiringError> {
        use crate::flat_lean::{ClaimAt, FlatRun, HidRun, Kind, Statement};
        let blocks = &self.blocks;
        let sent = received(blocks, proof)?;
        let nb = blocks.len();
        let mut back: usize = blocks.iter().map(|&(_, vars)| vars).sum();
        let mut claims = Vec::with_capacity(nb);
        for (i, &(off, vars)) in blocks.iter().enumerate() {
            let (j, b, v) = ((nb - 1 - i) as u64, back as u64, vars as u64);
            claims.push(ClaimAt { j, b, n: v, b2: 0, n2: 0, sel: (off >> vars) as u64, m: (self.bit_vars - vars) as u64 });
            back -= vars;
        }
        Ok(FlatRun {
            kind: Kind::Wiring,
            receive: crate::wiring_lean::receive_raw::<A, _>,
            a: self.words_before as u64,
            b: nb as u64,
            header: self.header.clone(),
            claims,
            labels: crate::wiring_lean::LABELS,
            sent,
            statement: Statement::Wiring { key: self, public, words },
            hid: HidRun::default(),
        })
    }
}

impl CoProver for Wiring {
    type Proof = WiringProof;
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WiringProof, Vec<Claim>), WiringError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for Wiring {
    type Proof = WiringProof;
    type Error = WiringError;

    fn verify(&self, layout: &Layout, proof: &WiringProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WiringError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// The wiring as one linear claim of the slab's claim batch (`Dsig.Spine.WiringLinear`), over
/// `GF(2^320)`: the constraints are absorbed and `r` drawn as [`Wiring`] does, and nothing more is
/// sent. The claim is `sum_x W_r(x) m(x) = target(r)`; the batch's one sum-check carries it with
/// every other claim ([`crate::claim_batch::prove_claim_batch_linear`]), and the verifier evaluates
/// `W_r~` at the batch's end point by the compiled `WiringC.evalAt` (`WiringCEval.evalAt_mle`,
/// `wiring_linear_hev`). Every constraint kind [`Wiring`] has goes through it, port-copy families
/// included: the weights are the block sum-checks' own ([`Wiring::walk_blocks`]) and the evaluator
/// is the receiver's. If a constraint fails, the claim is false except at `mu / |E|` of the points
/// `r` (`wiring_linear_zero_test`). Not selected by any plan (the module documentation says why).
pub struct LinearWiring<'a>(pub &'a Wiring);

/// The wiring's weight for the claim batch's prover: its touched blocks of the cover, each a bit
/// table or a packed record, and the sum of their `64 x 64` matrices.
struct WiringFamily {
    lanes: Vec<BinExt>,
    blocks: Vec<FamilyBlock>,
    sources: Sources,
}

enum FamilyBlock {
    Bits { off: usize, vars: usize, w: Vec<BinExt> },
    Packed { word0: usize, words: usize, record: PackedRecord },
}

impl crate::claim_batch::LinearFamily for WiringFamily {
    fn lanes(&self) -> &[BinExt] {
        &self.lanes
    }

    fn bind(&self, e: &[BinExt; 64]) -> Vec<(usize, Vec<BinExt>)> {
        par::map_range(self.blocks.len(), 1, |j| match &self.blocks[j] {
            FamilyBlock::Bits { off, vars, w } => {
                let w0 = off >> 6;
                let mut k = vec![BinExt::ZERO; ((off + (1 << vars) - 1) >> 6) - w0 + 1];
                for (i, &x) in w.iter().enumerate() {
                    if x != BinExt::ZERO {
                        let p = off + i;
                        k[(p >> 6) - w0] ^= x * e[p & 63];
                    }
                }
                (w0, k)
            }
            FamilyBlock::Packed { word0, words, record } => (*word0, record.bind(e, *words, &self.sources)),
        })
    }
}

impl Wiring {
    /// `W_r~` at a point of the table, from the compiled evaluator ([`crate::wiring_lean::WiringWeight`]).
    #[allow(clippy::type_complexity)]
    fn weight_at(&self, bit_vars: usize, r: Vec<BinExt>) -> Result<Box<dyn Fn(&[BinExt]) -> Option<BinExt> + Send + Sync>, WiringError> {
        let ww = crate::wiring_lean::WiringWeight::new(words(self, bit_vars)).ok_or(WiringError::Position)?;
        Ok(Box::new(move |point: &[BinExt]| {
            let full: Vec<BinExt> = r.iter().chain(point).copied().collect();
            ww.at(&full)
        }))
    }
}

impl LinCoProver for LinearWiring<'_> {
    type Proof = ();
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<((), Vec<LinClaim>), WiringError> {
        let w = self.0;
        let layout = table.layout;
        let mut phase = crate::slab::PhaseTimer::start();
        let (r, mut arena) = w.challenges_in::<BinExt>(layout, &mut PublicHeader::new(t), false)?;
        let value = arena.target(r.len(), &r).ok_or(WiringError::Final)?;
        let ch = w.weights_for(r.clone())?;
        phase.lap("linear wiring: header, challenges and target");
        let cover = cover(layout);
        let touched = w.touched_blocks(&cover);
        let blocks: Vec<usize> = (0..cover.len()).filter(|&i| touched[i]).collect();
        let mut slot = vec![usize::MAX; cover.len()];
        for (j, &i) in blocks.iter().enumerate() {
            slot[i] = j;
        }
        let packed = packed_blocks(&cover, &blocks);
        let eq_r6 = (ch.r.len() >= 6).then(|| eq_table(&ch.r[..6]));
        let (wt, records) = w.walk_blocks(&ch, &cover, &blocks, &packed, &slot, None, eq_r6.as_deref())?;
        phase.lap("linear wiring: weight walk");
        // Each block's matrix `T[u'][u] = sum W(64 word + u') bit_u(m(word))`.
        let mats: Vec<Vec<BinExt>> = par::map_range(blocks.len(), 1, |j| {
            let (off, vars) = cover[blocks[j]];
            if packed[blocks[j]] {
                return records[j].cross(&table.words[off >> 6..(off + (1 << vars)) >> 6], &ch.sources);
            }
            let mut lanes = vec![BinExt::ZERO; 64 * 64];
            for (i, &x) in wt[j].iter().enumerate() {
                if x != BinExt::ZERO {
                    let p = off + i;
                    let row = &mut lanes[(p & 63) * 64..][..64];
                    let mut bits = table.words[p >> 6];
                    while bits != 0 {
                        row[bits.trailing_zeros() as usize] ^= x;
                        bits &= bits - 1;
                    }
                }
            }
            lanes
        });
        let mut lanes = vec![BinExt::ZERO; 64 * 64];
        for m in &mats {
            lanes.iter_mut().zip(m).for_each(|(a, b)| *a ^= *b);
        }
        let fam_blocks: Vec<FamilyBlock> = blocks
            .iter()
            .zip(wt.into_iter().zip(records))
            .map(|(&i, (bits, record))| {
                let (off, vars) = cover[i];
                if packed[i] { FamilyBlock::Packed { word0: off >> 6, words: 1 << (vars - 6), record } } else { FamilyBlock::Bits { off, vars, w: bits } }
            })
            .collect();
        phase.lap("linear wiring: block matrices");
        let weight = w.weight_at(layout.bit_vars(), r)?;
        let family = WiringFamily { lanes, blocks: fam_blocks, sources: ch.sources };
        Ok(((), vec![LinClaim { family: Box::new(family), weight, value }]))
    }
}

impl LinCoVerifier for LinearWiring<'_> {
    type Proof = ();
    type Error = WiringError;

    fn verify(&self, layout: &Layout, _proof: &(), t: &mut BinTranscript) -> Result<Vec<LinCheck>, WiringError> {
        let (r, mut arena) = self.0.challenges_in::<BinExt>(layout, &mut PublicHeader::new(t), false)?;
        let value = arena.target(r.len(), &r).ok_or(WiringError::Final)?;
        let weight = self.0.weight_at(layout.bit_vars(), r)?;
        Ok(vec![LinCheck { weight, value }])
    }
}

// ------------------------------------------------------------------------------------------------
// 64-bit word wiring (`WordWiring`)
// ------------------------------------------------------------------------------------------------

pub const LABEL_WORD_WIRING: &[u8] = b"dsig-spine/word-wiring";
pub const LABEL_WORD_WIRING_ROUND: &[u8] = b"dsig-spine/word-wiring/round";
pub const LABEL_WORD_WIRING_VALUE: &[u8] = b"dsig-spine/word-wiring/value";

/// Copy and constant constraints on aligned 64-bit table words (`0 .. layout.words()`).
///
/// Enforces `table.words[wp] == table.words[wq]` across all 64 bits and
/// `table.words[wp] == const_u64` across all 64 bits in `O(M + n)` verifier work (`64x` fewer
/// constraints than bit-level [`Wiring`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WordWiring {
    pub equal_words: Vec<(usize, usize)>,
    pub fixed_words: Vec<(usize, u64)>,
}

/// Proof produced by [`WordWiring`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordWiringProof {
    pub rounds: Vec<[BinExt; 2]>,
    /// `m~(rho)`.
    pub value: BinExt,
}

impl WordWiringProof {
    pub fn byte_len(&self) -> usize {
        dsig_binfield::BIN_EXT_BYTES * (2 * self.rounds.len() + 1)
    }

    /// Length of [`Self::to_bytes`]: word round count followed by [`Self::byte_len`].
    pub fn wire_len(&self) -> usize {
        COUNT_BYTES + self.byte_len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.wire_len());
        w.count(self.rounds.len());
        for r in &self.rounds {
            w.exts(r);
        }
        w.ext(self.value);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let rounds = r.count_within(usize::MAX, 2 * BIN_EXT_BYTES)?;
        let flat = r.exts(rounds.checked_mul(2)?)?;
        let rounds = flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        let value = r.ext()?;
        r.finish()?;
        Some(Self { rounds, value })
    }
}

impl WordWiring {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn equal(&mut self, wp: usize, wq: usize) {
        self.equal_words.push((wp, wq));
    }

    pub fn equal_word(&mut self, wp: usize, wq: usize) {
        self.equal_words.push((wp, wq));
    }

    pub fn equal_run(&mut self, wp: usize, wq: usize, len_words: usize) {
        self.equal_words.extend((0..len_words).map(|i| (wp + i, wq + i)));
    }

    pub fn equal_word_run(&mut self, wp: usize, wq: usize, len_words: usize) {
        self.equal_run(wp, wq, len_words);
    }

    pub fn fix(&mut self, wp: usize, value: u64) {
        self.fixed_words.push((wp, value));
    }

    pub fn fix_word(&mut self, wp: usize, value: u64) {
        self.fixed_words.push((wp, value));
    }

    pub fn fix_words(&mut self, wp: usize, values: &[u64]) {
        self.fixed_words.extend(values.iter().copied().enumerate().map(|(i, v)| (wp + i, v)));
    }

    /// Whether `table` satisfies every 64-bit word copy and constant constraint.
    pub fn holds(&self, table: &Bits<'_>) -> bool {
        let num_words = table.layout.words();
        self.equal_words.iter().all(|&(wp, wq)| wp < num_words && wq < num_words && table.words[wp] == table.words[wq])
            && self.fixed_words.iter().all(|&(wp, c)| wp < num_words && table.words[wp] == c)
    }

    fn count(&self) -> usize {
        self.equal_words.len() + self.fixed_words.len()
    }

    /// Canonical 32-byte `TurboSHAKE256` (`DOMAIN_GATE_TABLE`) digest of the public word wiring
    /// constraints (`u64_le(equal_len) || u64_le(fixed_len) || equal_pairs || fixed_pairs`),
    /// keeping Fiat-Shamir absorption `O(1)` (`32` bytes) for recursive in-circuit verification.
    pub fn digest(&self) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(16 + 16 * (self.equal_words.len() + self.fixed_words.len()));
        bytes.extend_from_slice(&(self.equal_words.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.fixed_words.len() as u64).to_le_bytes());
        for &(wp, wq) in &self.equal_words {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&(wq as u64).to_le_bytes());
        }
        for &(wp, c) in &self.fixed_words {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&c.to_le_bytes());
        }
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(&bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    }

    /// Absorb the 32-byte constraint digest and draw `(e_i, tau_b)` where `e_i = eq(tau_i, i)` and `tau_b in E^6`.
    fn weights(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), WiringError> {
        let num_words = layout.words();
        if self.equal_words.iter().any(|&(wp, wq)| wp >= num_words || wq >= num_words)
            || self.fixed_words.iter().any(|&(wp, _)| wp >= num_words)
        {
            return Err(WiringError::Position);
        }
        t.absorb_digest32(LABEL_WORD_WIRING, &self.digest());
        let mu = self.count().max(1).next_power_of_two().trailing_zeros() as usize;
        let tau_i = t.challenge_exts(mu);
        let tau_b = t.challenge_exts(6);
        Ok((eq_table(&tau_i), tau_b))
    }

    /// `sum_{k} e_{E + k} * mle_u64(c_k, tau_b)` computed in 64 field multiplications.
    fn target(&self, e: &[BinExt], eq_tau_b: &[BinExt]) -> BinExt {
        let base = self.equal_words.len();
        let mut bit_acc = [BinExt::ZERO; 64];
        for (k, &(_, mut c)) in self.fixed_words.iter().enumerate() {
            let ek = e[base + k];
            while c != 0 {
                let b = c.trailing_zeros() as usize;
                bit_acc[b] ^= ek;
                c &= c - 1;
            }
        }
        (0..64).fold(BinExt::ZERO, |acc, b| acc ^ (eq_tau_b[b] * bit_acc[b]))
    }
}

impl CoProver for WordWiring {
    type Proof = WordWiringProof;
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WordWiringProof, Vec<Claim>), WiringError> {
        let n = table.layout.bit_vars();
        let num_words = table.layout.words();
        let (e, tau_b) = self.weights(table.layout, t)?;
        let eq_tau_b = eq_table(&tau_b);
        let mut claim = self.target(&e, &eq_tau_b);

        // Accumulate word-level weights `W_word[w]` (`1/64` of bit-table size) and 64-element bit sum
        // `S[b] = sum_w W_word[w] * bit(words[w], b)` for the first 6 rounds.
        let mut w_word = vec![BinExt::ZERO; num_words];
        for (i, &(wp, wq)) in self.equal_words.iter().enumerate() {
            w_word[wp] ^= e[i];
            w_word[wq] ^= e[i];
        }
        let base = self.equal_words.len();
        for (k, &(wp, _)) in self.fixed_words.iter().enumerate() {
            w_word[wp] ^= e[base + k];
        }

        let mut s_bits = vec![BinExt::ZERO; 64];
        for (w_idx, &ww) in w_word.iter().enumerate() {
            if ww == BinExt::ZERO {
                continue;
            }
            let mut bits = table.words[w_idx];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                s_bits[b] ^= ww;
                bits &= bits - 1;
            }
        }

        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);

        // Rounds 0..6: exact rank-1 bit-within-word sumcheck over `eq_tau_b[0..64]` and `s_bits[0..64]`.
        let mut cur_eq_b = eq_tau_b;
        for _ in 0..6 {
            let [c0, c2] = pair_products_c02(&cur_eq_b, &s_bits);
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            rounds.push([c0, c2]);
            point.push(r);
            cur_eq_b = fold(&cur_eq_b, r);
            s_bits = fold(&s_bits, r);
        }
        let eq_lo_scale = cur_eq_b[0];

        let eq6: [BinExt; 64] = eq_table(&point[..6]).try_into().unwrap();
        for ww in &mut w_word {
            if *ww != BinExt::ZERO {
                *ww *= eq_lo_scale;
            }
        }

        // Rounds 6..n: word-index sumcheck at 1/64 table size.
        let start = crate::quad::RoundStart::of(t);
        let (_, value) = crate::quad::c02_rounds_on_words(w_word, &table.words[..num_words], &eq6, start, |[c0, c2]| {
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            rounds.push([c0, c2]);
            point.push(r);
            r
        });
        t.absorb_ext(LABEL_WORD_WIRING_VALUE, &[value]);
        Ok((WordWiringProof { rounds, value }, vec![(point, value)]))
    }
}

impl CoVerifier for WordWiring {
    type Proof = WordWiringProof;
    type Error = WiringError;

    fn verify(&self, layout: &Layout, proof: &WordWiringProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WiringError> {
        let n = layout.bit_vars();
        if proof.rounds.len() != n {
            return Err(WiringError::Shape);
        }
        let (e, tau_b) = self.weights(layout, t)?;
        let eq_tau_b = eq_table(&tau_b);
        let mut claim = self.target(&e, &eq_tau_b);
        let mut point = Vec::with_capacity(n);
        for &[c0, c2] in &proof.rounds {
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            point.push(r);
        }
        t.absorb_ext(LABEL_WORD_WIRING_VALUE, &[proof.value]);

        let rho_lo = &point[..6];
        let rho_hi = &point[6..];
        let eq_lo_factor = eq_eval(&tau_b, rho_lo);
        let h = rho_hi.len() / 2;
        let (lo, hi) = (eq_table(&rho_hi[..h]), eq_table(&rho_hi[h..]));
        let at_word = |w: usize| lo[w & ((1 << h) - 1)] * hi[w >> h];
        let mut w_sum = BinExt::ZERO;
        for (i, &(wp, wq)) in self.equal_words.iter().enumerate() {
            w_sum ^= e[i] * (at_word(wp) ^ at_word(wq));
        }
        let base = self.equal_words.len();
        for (k, &(wp, _)) in self.fixed_words.iter().enumerate() {
            w_sum ^= e[base + k] * at_word(wp);
        }
        let w_eval = eq_lo_factor * w_sum;
        if claim != w_eval * proof.value {
            return Err(WiringError::Final);
        }
        Ok(vec![(point, proof.value)])
    }
}


#[cfg(test)]
mod codec_tests {
    use dsig_binfield::wire::{Reader, Writer};
    use dsig_binfield::BinExt;

    #[test]
    fn rounds_are_read_back_exactly() {
        let rounds = vec![vec![BinExt::ONE, BinExt::basis(7)], vec![BinExt::basis(300), BinExt::ZERO]];
        let mut w = Writer::new();
        w.rounds(&rounds);
        w.rounds::<BinExt>(&[]);
        let bytes = w.finish();
        assert_eq!(bytes.len(), 2 * super::COUNT_BYTES + 4 * 40 + 2 * super::COUNT_BYTES);
        let mut r = Reader::new(&bytes);
        assert_eq!(r.rounds(), Some(rounds));
        assert_eq!(r.rounds(), Some(Vec::new()));
        assert_eq!(r.finish(), Some(()));
        // Zero rounds of nonzero width, rounds of zero width, and a count past the end are refused.
        for bad in [[0u64, 2], [3, 0], [u64::MAX, u64::MAX]] {
            let b: Vec<u8> = bad.iter().flat_map(|x| x.to_le_bytes()).collect();
            assert_eq!(Reader::new(&b).rounds(), None, "{bad:?}");
        }
        assert_eq!(Reader::new(&[1, 2]).finish(), None);
    }
}

#[cfg(test)]
mod word_wiring_tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    #[test]
    fn word_wiring_multi_segment_copy_constants_codec_and_tamper_rejection() {
        let layout = Layout::new(&[("seg_a", 10), ("seg_b", 11), ("seg_c", 9)]).unwrap();
        let mut rng = XofRng::from_seed([0x71; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();

        let ra = layout.word_range(layout.id("seg_a").unwrap());
        let rb = layout.word_range(layout.id("seg_b").unwrap());
        let rc = layout.word_range(layout.id("seg_c").unwrap());

        let mut ww = WordWiring::new();
        // Copy a 5-word run (`BinExt` limbs) from `seg_a` to `seg_b`, plus individual word copies.
        for i in 0..5 {
            words[rb.start + 8 + i] = words[ra.start + 3 + i];
        }
        ww.equal_word_run(ra.start + 3, rb.start + 8, 5);

        words[rc.start + 7] = words[rb.start + 19];
        ww.equal_word(rb.start + 19, rc.start + 7);

        // Fix several public constant 64-bit words (including 0, u64::MAX, and arbitrary patterns).
        let fixed_vals = [0u64, u64::MAX, 0xDEAD_BEEF_CAFE_BABEu64, 0x0123_4567_89AB_CDEFu64];
        for (idx, &val) in fixed_vals.iter().enumerate() {
            words[rc.start + idx] = val;
        }
        ww.fix_words(rc.start, &fixed_vals);

        let bits_view = Bits { layout: &layout, words: &words };
        assert!(ww.holds(&bits_view));

        let mut tp = BinTranscript::new(b"test-word-wiring");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ww", &mut tp).unwrap();
        let proof = sp.run(&ww, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        // Codec roundtrip and exact byte-length enforcement.
        let encoded = proof.to_bytes();
        assert_eq!(encoded.len(), proof.wire_len());
        let decoded = WordWiringProof::from_bytes(&encoded).expect("valid WordWiringProof");
        assert_eq!(decoded, proof);
        assert!(WordWiringProof::from_bytes(&encoded[..encoded.len() - 1]).is_none());
        assert!(WordWiringProof::from_bytes(&[encoded.as_slice(), &[0]].concat()).is_none());

        let mut tv = BinTranscript::new(b"test-word-wiring");
        let mut sv =
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ww", &mut tv).unwrap();
        sv.run(&ww, &decoded, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // 1-bit tamper in a copied word must fail with `WiringError::Final`.
        let mut bad_copy = words.clone();
        bad_copy[rb.start + 10] ^= 1u64 << 43;
        assert!(!ww.holds(&Bits { layout: &layout, words: &bad_copy }));
        let mut tp_bad = BinTranscript::new(b"test-word-wiring-bad-copy");
        let mut sp_bad =
            SlabProver::commit(layout.clone(), bad_copy, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ww", &mut tp_bad).unwrap();
        let bad_proof = sp_bad.run(&ww, &mut rng, &mut tp_bad).unwrap();
        let bad_open = sp_bad.open(&mut tp_bad).unwrap();
        let mut tv_bad = BinTranscript::new(b"test-word-wiring-bad-copy");
        let mut sv_bad =
            SlabVerifier::new(layout.clone(), &bad_open.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ww", &mut tv_bad)
                .unwrap();
        assert_eq!(sv_bad.run(&ww, &bad_proof, &mut tv_bad), Err(SlabError::Coprocessor(WiringError::Final)));

        // 1-bit tamper in a fixed constant word must also fail with `WiringError::Final`.
        let mut bad_const = words.clone();
        bad_const[rc.start + 2] ^= 1u64 << 0;
        let mut tp_bad2 = BinTranscript::new(b"test-word-wiring-bad-const");
        let mut sp_bad2 =
            SlabProver::commit(layout.clone(), bad_const, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ww", &mut tp_bad2).unwrap();
        let bad_proof2 = sp_bad2.run(&ww, &mut rng, &mut tp_bad2).unwrap();
        let bad_open2 = sp_bad2.open(&mut tp_bad2).unwrap();
        let mut tv_bad2 = BinTranscript::new(b"test-word-wiring-bad-const");
        let mut sv_bad2 =
            SlabVerifier::new(layout.clone(), &bad_open2.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ww", &mut tv_bad2)
                .unwrap();
        assert_eq!(sv_bad2.run(&ww, &bad_proof2, &mut tv_bad2), Err(SlabError::Coprocessor(WiringError::Final)));

        // Out-of-bounds word index rejected with `WiringError::Position`.
        let mut oob = WordWiring::new();
        oob.equal_word(0, layout.words());
        let mut tp_oob = BinTranscript::new(b"test-word-wiring-oob");
        let mut sp_oob = SlabProver::commit(layout, words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"ww", &mut tp_oob).unwrap();
        assert_eq!(sp_oob.run(&oob, &mut rng, &mut tp_oob), Err(SlabError::Coprocessor(WiringError::Position)));
    }
}

#[cfg(test)]
mod compact_wiring_tests {
    use super::*;
    use crate::hidden::harness;
    use crate::slab::{SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    fn set_bit(words: &mut [u64], pos: usize, bit: bool) {
        if bit {
            words[pos >> 6] |= 1u64 << (pos & 63);
        } else {
            words[pos >> 6] &= !(1u64 << (pos & 63));
        }
    }

    fn get_bit(words: &[u64], pos: usize) -> bool {
        ((words[pos >> 6] >> (pos & 63)) & 1) == 1
    }

    /// Build a rich compact [`Wiring`] exercising every descriptor kind, stride parity, boundary
    /// crossing, and non-power-of-two count, plus a satisfying table.
    pub(super) fn rich_fixture_for_blocks() -> (Layout, Wiring, Vec<u64>, Vec<usize>) {
        rich_fixture()
    }

    fn rich_fixture() -> (Layout, Wiring, Vec<u64>, Vec<usize>) {
        let layout = Layout::new(&[("a", 12), ("b", 12), ("c", 13)]).unwrap();
        let mut rng = XofRng::from_seed([0x99; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let (sa, sb, sc) = (layout.id("a").unwrap(), layout.id("b").unwrap(), layout.id("c").unwrap());
        let (ra, rb, rc) = (layout.word_range(sa), layout.word_range(sb), layout.word_range(sc));
        let mut w = Wiring::default();
        let mut tamper_bits = Vec::new();

        // 1. Legacy single bit copy and single bit fix.
        let p_eq = layout.position(sa, 7);
        let q_eq = layout.position(sb, 19);
        let bit_eq = get_bit(&words, p_eq);
        set_bit(&mut words, q_eq, bit_eq);
        w.equal(p_eq, q_eq);
        tamper_bits.push(q_eq);

        let p_fx = layout.position(sb, 33);
        w.fix(p_fx, get_bit(&words, p_fx));
        tamper_bits.push(p_fx);

        // 2. Single aligned 64-bit word copy (`word_copies`) and constant (`fixed_words`).
        words[rb.start + 1] = words[ra.start + 1];
        w.equal_run((ra.start + 1) << 6, (rb.start + 1) << 6, 64);
        tamper_bits.push(((rb.start + 1) << 6) + 51);

        words[rc.start + 1] = 0xCAFE_BABE_1234_5678;
        w.fix_word((rc.start + 1) << 6, 0xCAFE_BABE_1234_5678, 64);
        tamper_bits.push(((rc.start + 1) << 6) + 12);

        // 3. Unaligned 64-bit copy crossing word boundary (`subword_copies`) and partial fixed word (`subword_fixed`).
        let p_sub = ((ra.start + 2) << 6) + 2;
        let q_sub = ((rb.start + 2) << 6) + 59;
        for b in 0..64 {
            let bit = get_bit(&words, p_sub + b);
            set_bit(&mut words, q_sub + b, bit);
        }
        w.equal_run(p_sub, q_sub, 64);
        tamper_bits.push(q_sub + 6);

        let p_sub_fx = ((rc.start + 2) << 6) + 50;
        let sub_val = 0x1A_55AAu64;
        for b in 0..21 {
            set_bit(&mut words, p_sub_fx + b, ((sub_val >> b) & 1) == 1);
        }
        w.fix_word(p_sub_fx, sub_val, 21);
        tamper_bits.push(p_sub_fx + 18);

        // 4. Contiguous word slice (`count = 7`, non-power-of-two).
        for k in 0..7 {
            words[rb.start + 8 + k] = words[ra.start + 8 + k];
        }
        w.equal_word_slice((ra.start + 8) << 6, (rb.start + 8) << 6, 7);
        tamper_bits.push(((rb.start + 11) << 6) + 63);

        // 5. Strided aligned word copy with odd src_stride=3 words, even dst_stride=4 words, count=5.
        for k in 0..5 {
            words[rb.start + 20 + k * 4] = words[ra.start + 20 + k * 3];
        }
        w.equal_strided((ra.start + 20) << 6, 3 << 6, (rb.start + 20) << 6, 4 << 6, 5, 64);
        tamper_bits.push(((rb.start + 20 + 12) << 6) + 3);

        // 6. Strided unaligned copy (`bit_width = 13`, odd word stride + non-word stride fallback).
        for k in 0..4 {
            let sp = ((ra.start + 40) << 6) + k * 128 + 5;
            let dp = ((rb.start + 40) << 6) + k * 256 + 57;
            for b in 0..13 {
                let bit = get_bit(&words, sp + b);
                set_bit(&mut words, dp + b, bit);
            }
        }
        w.equal_strided(((ra.start + 40) << 6) + 5, 128, ((rb.start + 40) << 6) + 57, 256, 4, 13);
        tamper_bits.push(((rb.start + 40) << 6) + 2 * 256 + 65);

        // 6b. Non-word-multiple stride (`stride = 19`, `bit_width = 9`, `count = 3`).
        for k in 0..3 {
            let sp = ((ra.start + 56) << 6) + k * 19;
            let dp = ((rb.start + 56) << 6) + k * 23;
            for b in 0..9 {
                let bit = get_bit(&words, sp + b);
                set_bit(&mut words, dp + b, bit);
            }
        }
        w.equal_strided((ra.start + 56) << 6, 19, (rb.start + 56) << 6, 23, 3, 9);
        tamper_bits.push(((rb.start + 56) << 6) + 23 + 4);

        // 7. Strided zero block with `bit_width = 132` (`> 64`, unaligned offset 130, stride 1024 like IntMul).
        for k in 0..3 {
            let sp = ((rc.start + 32) << 6) + k * 1024 + 130;
            for b in 0..132 {
                set_bit(&mut words, sp + b, false);
            }
        }
        w.fix_zero_strided(((rc.start + 32) << 6) + 130, 1024, 3, 132);
        tamper_bits.push(((rc.start + 32) << 6) + 1024 + 130 + 99);

        // 8. Strided constant word slice (`stride_words = 3`, `count = 5`, non-power-of-two).
        let consts = vec![0u64, u64::MAX, 0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210, 0x5555_AAAA_3333_CCCC];
        for (k, &v) in consts.iter().enumerate() {
            words[rc.start + 8 + k * 3] = v;
        }
        w.fix_word_slice((rc.start + 8) << 6, 3, consts);
        tamper_bits.push(((rc.start + 8 + 9) << 6) + 27);

        // 9. A port-copy family: 6 instances of a stride-1 port and a broadcast port of 64 bits
        // into 2-word slots.
        let fam = CopyFamily { n: 6, w: 64, gs: 6, gd: 6, ports: vec![(rb.start + 58, 1), (rb.start + 57, 0)], d0: rc.start + 100, pq: 1 };
        for i in 0..fam.n {
            for p in 0..fam.ports.len() {
                words[fam.dst(i, p) >> 6] = words[fam.src(i, p) >> 6];
            }
        }
        tamper_bits.push(fam.dst(4, 1) + 17);
        w.families.push(fam);

        assert!(w.holds(&Bits { layout: &layout, words: &words }));
        (layout, w, words, tamper_bits)
    }

    /// A family's weights, numbered `(instance, port)` (`StructSum.fam_after`'s layout), give
    /// `sum_x W(x) m(x) = 0` exactly when every copy holds: on a satisfying table, and not after
    /// one copied bit is flipped on either side, in a broadcast port (stride 0) or a strided one,
    /// for 32- and 64-bit units and a port count that is not a power of two.
    #[test]
    fn family_weights_vanish_exactly_on_satisfying_tables() {
        let layout = Layout::new(&[("words", 14), ("slots", 14)]).unwrap();
        let (sw, ss) = (layout.word_range(layout.id("words").unwrap()), layout.word_range(layout.id("slots").unwrap()));
        let mut rng = XofRng::from_seed([0x5f; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        // 5 instances of 3 input ports read as the low 32 bits of witness words (a broadcast
        // word, a stride-16 word, a stride-1 word) into 32-bit units of 8-unit slots, and 6
        // instances of 2 ports of 64 bits at word stride 4 into 64-bit units of 4-unit slots.
        let fams = [
            CopyFamily { n: 5, w: 32, gs: 6, gd: 5, ports: vec![(sw.start + 3, 0), (sw.start + 40, 16), (sw.start + 200, 1)], d0: (ss.start << 1) + 16, pq: 3 },
            CopyFamily { n: 6, w: 64, gs: 6, gd: 6, ports: vec![(sw.start + 100, 4), (sw.start + 101, 4)], d0: ss.start + 64, pq: 2 },
        ];
        let set = |words: &mut [u64], pos: usize, bit: bool| {
            if bit { words[pos >> 6] |= 1 << (pos & 63) } else { words[pos >> 6] &= !(1 << (pos & 63)) }
        };
        let get = |words: &[u64], pos: usize| (words[pos >> 6] >> (pos & 63)) & 1 == 1;
        for f in &fams {
            for i in 0..f.n {
                for p in 0..f.ports.len() {
                    for b in 0..f.w {
                        let v = get(&words, f.src(i, p) + b);
                        set(&mut words, f.dst(i, p) + b, v);
                    }
                }
            }
        }
        let w = Wiring { families: fams.to_vec(), ..Wiring::default() };
        assert!(w.validate_bounds(&layout).is_ok());
        let total = |w: &Wiring, words: &[u64]| {
            let ch = w.weights_for(BinTranscript::new(b"family-weights").challenge_exts(w.place_compact_blocks().unwrap().1)).unwrap();
            let mut s = BinExt::ZERO;
            w.for_each_weight(&ch, |pos, e| {
                if get(words, pos) {
                    s ^= e;
                }
            });
            s
        };
        assert!(w.holds(&Bits { layout: &layout, words: &words }));
        assert_eq!(total(&w, &words), BinExt::ZERO);
        let flips = [fams[0].src(0, 0) + 31, fams[0].dst(4, 1) + 7, fams[0].dst(2, 2), fams[1].src(5, 1) + 63, fams[1].dst(3, 0) + 40];
        for pos in flips {
            let mut bad = words.clone();
            let v = get(&bad, pos);
            set(&mut bad, pos, !v);
            assert!(!w.holds(&Bits { layout: &layout, words: &bad }), "flip at {pos}");
            assert_ne!(total(&w, &bad), BinExt::ZERO, "flip at {pos}");
        }
        // The placement: each family a block of 6 + pv + iv variables.
        let (placed, mu) = w.place_compact_blocks().unwrap();
        let vars: Vec<usize> = placed.iter().map(|b| b.4).collect();
        assert_eq!(vars, vec![6 + 2 + 3, 6 + 1 + 3]);
        assert_eq!(mu, 12);
        literal_weights_at_independent_points(&layout, &w, b"family-literal-small");
    }

    /// The compiled evaluator (`WiringC.famAt`) against the literal weights, on families that
    /// take each of its paths: a broadcast port (the instances' range sum), power-of-two strides
    /// read from the family tables (bands of more than one group of 64 instances too), a stride
    /// that is not a power of two (term by term), a port count that is not a power of two, and a
    /// family of 16-bit units (copy by copy from the run table).
    #[test]
    fn family_evaluator_matches_literal_weights() {
        let layout = Layout::new(&[("words", 16), ("slots", 16)]).unwrap();
        let (sw, ss) = (layout.word_range(layout.id("words").unwrap()), layout.word_range(layout.id("slots").unwrap()));
        let mut rng = XofRng::from_seed([0x6e; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let fams = [
            CopyFamily { n: 40, w: 32, gs: 5, gd: 5, ports: vec![(2 * sw.start + 1, 0), (2 * sw.start + 100, 2), (2 * sw.start + 300, 7), (2 * sw.start + 700, 4)], d0: 2 * ss.start, pq: 2 },
            CopyFamily { n: 70, w: 64, gs: 6, gd: 6, ports: vec![(sw.start + 400, 1), (sw.start + 500, 8)], d0: ss.start + 200, pq: 1 },
            CopyFamily { n: 5, w: 20, gs: 5, gd: 6, ports: (0..5).map(|p| (2 * sw.start + 1300 + p, 16)).collect(), d0: ss.start + 400, pq: 3 },
            CopyFamily { n: 3, w: 16, gs: 4, gd: 5, ports: vec![(4 * sw.start + 3000, 3), (4 * sw.start + 3001, 0)], d0: 2 * ss.start + 1000, pq: 1 },
        ];
        let set = |words: &mut [u64], pos: usize, bit: bool| {
            if bit { words[pos >> 6] |= 1 << (pos & 63) } else { words[pos >> 6] &= !(1 << (pos & 63)) }
        };
        let get = |words: &[u64], pos: usize| (words[pos >> 6] >> (pos & 63)) & 1 == 1;
        for f in &fams {
            for i in 0..f.n {
                for p in 0..f.ports.len() {
                    for b in 0..f.w {
                        let v = get(&words, f.src(i, p) + b);
                        set(&mut words, f.dst(i, p) + b, v);
                    }
                }
            }
        }
        let w = Wiring { families: fams.to_vec(), ..Wiring::default() };
        assert!(w.validate_bounds(&layout).is_ok());
        assert!(w.holds(&Bits { layout: &layout, words: &words }));
        assert_eq!(crate::wiring_lean::fam_pairs(&w.families), vec![(8, 6), (8, 7), (7, 6), (7, 9), (9, 9)]);
        assert!(w.place_compact_blocks().unwrap().1 >= 15);
        literal_weights_at_independent_points(&layout, &w, b"family-literal");
    }

    #[test]
    fn repeated_column_weights_match_scattering_at_independent_points() {
        let layout = Layout::new(&[("lanes", 16)]).unwrap();
        let mut w = Wiring::default();
        for bits in 1..=10 {
            let stride = 1 << bits;
            for lane in 0..stride.min(9) {
                for count in [0, 1, 3, 4, 15, 16] {
                    for width in [1, 2] {
                        w.equal_strided(lane + stride, stride, lane + 20 * stride, stride, count, width);
                    }
                }
                w.fix_zero_strided(lane + 2 * stride, stride, 15, 1);
            }
        }
        literal_weights_at_independent_points(&layout, &w, b"column-cache");
    }

    /// The compiled evaluator's `W~` against the literal weights' multilinear extension at
    /// independent points of the table's variables and of one more, and its count of challenges
    /// against the prover's placement.
    fn literal_weights_at_independent_points(layout: &Layout, w: &Wiring, label: &[u8]) {
        crate::native::wiring::tests::agrees_with_lean(layout, w);
        let mut t = BinTranscript::new(label);
        let ch = w.weights(layout, &mut t).unwrap();
        let mut arena = Arena::for_statement(words(w, layout.bit_vars()));
        assert_eq!(arena.mu(), Some(ch.r.len()));
        for extra in [0, 1, 0] {
            let rho = t.challenge_exts(layout.bit_vars() + extra);
            let eq = eq_table(&rho);
            let mut expected = BinExt::ZERO;
            w.for_each_weight(&ch, |p, e| expected ^= e * eq[p]);
            assert_eq!(arena.weight(ch.r.len(), &ch.r, &rho), Some(expected));
        }
    }

    /// The flat (bit-level only) numbering, which the evaluator places as one block.
    #[test]
    fn flat_wiring_weight_is_the_literal_weights_mle() {
        let layout = Layout::new(&[("lanes", 16)]).unwrap();
        let mut w = Wiring::default();
        for k in 0..37 {
            w.equal(3 * k + 1, 40_000 - 7 * k);
            w.fix(11 * k + 5, k % 3 == 0);
        }
        literal_weights_at_independent_points(&layout, &w, b"flat-wiring");
    }

    /// The Solana bank step's wiring (`SOLANA_STEP_DIR/{SOLANA_STEP_STEM}.slcl`, default
    /// `solana_bank_step`; its public words a
    /// fixed pattern, which moves only the values of the constants) evaluated as the receiver does:
    /// `W~` at a point of every touched block (its own variables random, its selector bits above)
    /// and the target, by the compiled evaluator. Prints the fastest of five passes (run with
    /// `DSIG_THREADS=1`), each block's time and the operations the compiled code called.
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
    fn bank_step_weight_evaluator_timed() {
        use crate::slab_circuit::LoadedSlabCircuit;
        use std::time::Instant;
        let dirs = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
        let stem = std::env::var("SOLANA_STEP_STEM").unwrap_or_else(|_| "solana_bank_step".into());
        let path = dirs
            .split(':')
            .map(|d| std::path::Path::new(d).join(format!("{stem}.slcl")))
            .find(|p| p.is_file())
            .expect("a directory of SOLANA_STEP_DIR holds the step's .slcl");
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&std::fs::read(path).unwrap()).unwrap();
        let io: Vec<u64> = (0..circuit.pub_io_words().len() as u64)
            .map(|i| (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32)
            .collect();
        let plan = circuit.build_plan(&io).unwrap();
        let (layout, w) = (&plan.layout, &plan.wiring);
        let n = layout.bit_vars();
        println!(
            "bank step wiring: table 2^{n}; lists equal {} fixed {} word_copies {} fixed_words {} subword_copies {} \
             subword_fixed {} strided_copies {} strided_zeros {} slices {}; threads {}",
            w.equal.len(),
            w.fixed.len(),
            w.word_copies.len(),
            w.fixed_words.len(),
            w.subword_copies.len(),
            w.subword_fixed.len(),
            w.strided_copies.len(),
            w.strided_zeros.len(),
            w.fixed_word_slices.len(),
            dsig_field::par::threads(),
        );
        let mut t = BinTranscript::new(b"bank-step-wiring");
        let (r, mut arena) = w.challenges_in(layout, &mut PublicHeader::new(&mut t), false).unwrap();
        let mu = r.len();
        let blocks = cover(layout);
        let touched = w.touched_blocks(&blocks);
        let hit: Vec<(usize, usize)> = (0..blocks.len()).filter(|&i| touched[i]).map(|i| blocks[i]).collect();
        let points: Vec<Vec<BinExt>> =
            hit.iter().map(|&(off, vars)| block_table_point(&t.challenge_exts(vars), off, vars, n)).collect();
        let fastest = |f: &mut dyn FnMut()| {
            (0..5)
                .map(|_| {
                    let t0 = Instant::now();
                    f();
                    t0.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min)
        };
        let weights = fastest(&mut || {
            for p in &points {
                std::hint::black_box(arena.weight(mu, &r, p).expect("evaluated"));
            }
        });
        let target = fastest(&mut || {
            std::hint::black_box(arena.target(mu, &r).expect("evaluated"));
        });
        println!("touched blocks {}, mu {mu}: W~ at the block points {weights:.2} ms, target {target:.3} ms", points.len());
        crate::native::wiring::tests::agrees_with_lean(layout, w);
        let t0 = Instant::now();
        let (key, _) = w.key(true, layout).unwrap();
        let made = t0.elapsed().as_secs_f64() * 1e3;
        let program = key.program().unwrap();
        let rhos: Vec<&[BinExt]> = points.iter().zip(&hit).map(|(p, &(_, vars))| &p[..vars]).collect();
        let native = fastest(&mut || {
            std::hint::black_box(program.weights(&r, &rhos));
        });
        let native_target = fastest(&mut || {
            std::hint::black_box(program.target(&[], &r));
        });
        println!("in Rust: {}; made with its words in {made:.2} ms; W~ {native:.3} ms, target {native_target:.3} ms", program.describe());
        let before = dsig_field::traffic::snapshot();
        for p in &points {
            arena.weight(mu, &r, p);
        }
        arena.target(mu, &r);
        println!("W~ at the block points and the target, once: {}", dsig_field::traffic::snapshot().since(before));
        for (block, p) in hit.iter().zip(&points) {
            arena.counts = Default::default();
            let t0 = Instant::now();
            arena.weight(mu, &r, p);
            println!("block {block:?}: {:.3} ms, {:?}", t0.elapsed().as_secs_f64() * 1e3, arena.counts);
        }
        arena.counts = Default::default();
        arena.target(mu, &r);
        println!("target: {:?}", arena.counts);
    }

    /// The bank step's wiring (`SOLANA_STEP_DIR/{SOLANA_STEP_STEM}.slcl`, default
    /// `solana_bank_step_open`, the step of slot 482,658,308; public words a fixed pattern, which
    /// moves only the values of the constants), a key whose arx families `lower_arx` wires as
    /// `CopyFamily` descriptors: it has families, all of at least four instances; `validate_bounds`
    /// and `check_evaluable` accept it, so the compiled `WiringC.wordsOk` holds of its words
    /// (`WiringCWords.WordsOk` by `WiringCWordsOk.wordsOk_iff`); its evaluator draws as many
    /// challenges as the prover's placement; and at a drawn point of every touched block the
    /// compiled `W~` is the sum of the block's literal weights times `eq` at that point. Every
    /// block a family's ports or slots meet is touched.
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
    fn bank_step_family_weights_are_the_literal_weights() {
        use crate::slab_circuit::LoadedSlabCircuit;
        use std::time::Instant;
        let dirs = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
        let stem = std::env::var("SOLANA_STEP_STEM").unwrap_or_else(|_| "solana_bank_step_open".into());
        let path = dirs
            .split(':')
            .map(|d| std::path::Path::new(d).join(format!("{stem}.slcl")))
            .find(|p| p.is_file())
            .expect("a directory of SOLANA_STEP_DIR holds the step's .slcl");
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&std::fs::read(path).unwrap()).unwrap();
        let io: Vec<u64> = (0..circuit.pub_io_words().len() as u64)
            .map(|i| (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32)
            .collect();
        let plan = circuit.build_plan(&io).unwrap();
        let (layout, w) = (&plan.layout, &plan.wiring);
        let n = layout.bit_vars();
        let ports: usize = w.families.iter().map(|f| f.ports.len()).sum();
        let instances: usize = w.families.iter().map(|f| f.n).sum();
        let t0 = Instant::now();
        let statement = words(w, n);
        let words_ms = t0.elapsed().as_secs_f64() * 1e3;
        let t0 = Instant::now();
        assert!(crate::wiring_lean::words_ok(statement.clone()), "the compiled wordsOk");
        let ok_ms = t0.elapsed().as_secs_f64() * 1e3;
        println!(
            "{stem}: table 2^{n}, {} families ({instances} instances, {ports} ports, {} family tables), \
             {} strided copies, {} strided zeros, {} slices, {} words; words {words_ms:.2} ms, wordsOk {ok_ms:.3} ms",
            w.families.len(),
            crate::wiring_lean::fam_pairs(&w.families).len(),
            w.strided_copies.len(),
            w.strided_zeros.len(),
            w.fixed_word_slices.len(),
            statement.len(),
        );
        assert!(!w.families.is_empty() && w.families.iter().all(|f| f.n >= 4 && !f.ports.is_empty()));
        assert!(w.validate_bounds(layout).is_ok() && w.check_evaluable(n).is_ok());

        let mut t = BinTranscript::new(b"bank-step-family-weights");
        let ch = w.weights(layout, &mut t).unwrap();
        let mut arena = Arena::for_statement(statement);
        assert_eq!(arena.mu(), Some(ch.r.len()));
        let blocks = cover(layout);
        let touched = w.touched_blocks(&blocks);
        for f in &w.families {
            for i in 0..f.n {
                for p in 0..f.ports.len() {
                    assert!(touched[block_of(&blocks, f.src(i, p))] && touched[block_of(&blocks, f.dst(i, p))]);
                }
            }
        }
        // A drawn point per touched block, its `eq` split at 12 coordinates.
        let hit: Vec<usize> = (0..blocks.len()).filter(|&b| touched[b]).collect();
        let mut slot = vec![usize::MAX; blocks.len()];
        let mut tables = Vec::with_capacity(hit.len());
        for (s, &b) in hit.iter().enumerate() {
            slot[b] = s;
            let point = t.challenge_exts(blocks[b].1);
            let l = point.len().min(12);
            tables.push((eq_table(&point[..l]), eq_table(&point[l..]), l, point));
        }
        let mut expected = vec![BinExt::ZERO; hit.len()];
        let t0 = Instant::now();
        w.for_each_weight(&ch, |pos, e| {
            let b = block_of(&blocks, pos);
            let s = slot[b];
            assert!(s != usize::MAX, "a weight at {pos}, outside the touched blocks");
            let (lo, hi, l, _) = &tables[s];
            let y = pos - blocks[b].0;
            expected[s] ^= e * lo[y & ((1 << l) - 1)] * hi[y >> l];
        });
        let literal_ms = t0.elapsed().as_secs_f64() * 1e3;
        for (s, &b) in hit.iter().enumerate() {
            let (off, vars) = blocks[b];
            let got = arena.weight(ch.r.len(), &ch.r, &block_table_point(&tables[s].3, off, vars, n));
            assert_eq!(got, Some(expected[s]), "block {:?}", blocks[b]);
        }
        println!("{} touched blocks agree; literal weights {literal_ms:.0} ms", hit.len());
    }

    /// The hiding prover's replay of the wiring's receiver on the bank step (`SOLANA_STEP_DIR`):
    /// `verify_bound`'s run of the compiled `WiringC.receive` in the mode of a
    /// [`crate::hidden::Recorder`], beside the same run in the transparent mode, on values that are
    /// not a proof (every check is evaluated: the transparent verdict is a refusal, the replay
    /// records the checks as queries). Prints the arena's
    /// operations on public and on carried values and the fastest of five runs of each (run with
    /// `DSIG_THREADS=1`).
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
    fn bank_step_hiding_wiring_replay_timed() {
        use crate::intmul_lean::Arena as RecvArena;
        use crate::slab_circuit::LoadedSlabCircuit;
        use crate::wiring_lean::{LABELS, receive_on};
        use std::time::Instant;
        let dirs = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
        let path = dirs
            .split(':')
            .map(|d| std::path::Path::new(d).join("solana_bank_step.slcl"))
            .find(|p| p.is_file())
            .expect("a directory of SOLANA_STEP_DIR holds solana_bank_step.slcl");
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&std::fs::read(path).unwrap()).unwrap();
        let io: Vec<u64> = (0..circuit.pub_io_words().len() as u64)
            .map(|i| (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32)
            .collect();
        let plan = circuit.build_plan(&io).unwrap();
        let (layout, w) = (&plan.layout, &plan.wiring);
        let n = layout.bit_vars();
        let (blocks, words, bw) = w.receiver_words(layout);
        let vars: usize = blocks.iter().map(|&(_, v)| v).sum();
        let sends = 2 * blocks.len() + 2 * vars;
        let mut rng = XofRng::from_seed([0x3b; 32]);
        let mut rand_ext = || BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
        let sent: Vec<BinExt> = (0..sends).map(|_| rand_ext()).collect();
        let shape = HiddenShape { sends, products: 0 };
        let pads: Vec<BinExt> = (0..shape.slots()).map(|_| rand_ext()).collect();
        println!(
            "bank step wiring receiver: table 2^{n}, {} words, {} touched blocks of {vars} variables, {sends} values; threads {}",
            words.len(),
            blocks.len(),
            dsig_field::par::threads(),
        );
        let run = |hidden: bool, count: bool| {
            let mut t = BinTranscript::new(b"bank-step-hiding-wiring");
            w.header_in(layout, &mut PublicHeader::new(&mut t), false).unwrap();
            let (public, carried) = if hidden {
                let mut rec = crate::hidden::Recorder::prover(0, shape, &pads);
                let mut arena = RecvArena::new(&mut rec, &mut t, LABELS, &sent, &words);
                // The prover's replay records each check as a query for the verifier, so it
                // returns the claims whatever the values.
                assert!(receive_on(&mut arena, bw, blocks.len()).is_some());
                (arena.public_ops, arena.carried_ops)
            } else {
                let mut plain = Plain;
                let mut arena = RecvArena::new(&mut plain, &mut t, LABELS, &sent, &words);
                assert!(receive_on(&mut arena, bw, blocks.len()).is_none());
                (arena.public_ops, arena.carried_ops)
            };
            if count {
                let mode = if hidden { "hiding replay" } else { "transparent" };
                println!("{mode}: {public} operations on public values, {carried} on carried ones");
            }
        };
        let fastest = |hidden: bool| {
            (0..5)
                .map(|_| {
                    let t0 = Instant::now();
                    run(hidden, false);
                    t0.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min)
        };
        run(false, true);
        run(true, true);
        let (plain, hidden) = (fastest(false), fastest(true));
        println!("compiled WiringC.receive: transparent {plain:.3} ms, hiding replay {hidden:.3} ms");
    }

    #[test]
    fn compact_sublinear_weight_eval_matches_scattered_mle_exact() {
        let (layout, w, _words, _) = rich_fixture();
        let mut t = BinTranscript::new(b"compact-exact-test");
        let ch = w.weights(&layout, &mut t).unwrap();
        let mut rng = XofRng::from_seed([0x33; 32]);
        let rand_ext = |rng: &mut XofRng| BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
        let n = layout.bit_vars();
        let mut flat_w = vec![BinExt::ZERO; 1 << n];
        w.for_each_weight(&ch, |pos, e| flat_w[pos] ^= e);

        // Test both transparent (`rho.len() = n`) and ZK (`rho.len() = n + 1`) evaluation points.
        for extra in [0usize, 1] {
            let rho: Vec<BinExt> = (0..n + extra).map(|_| rand_ext(&mut rng)).collect();
            let got = Arena::for_statement(words(&w, n)).weight(ch.r.len(), &ch.r, &rho).unwrap();
            let mut want = BinExt::ZERO;
            let eq_rho = eq_table(&rho[..n]);
            let top = if extra == 1 { BinExt::ONE ^ rho[n] } else { BinExt::ONE };
            for (pos, &val) in flat_w.iter().enumerate() {
                if val != BinExt::ZERO {
                    want ^= val * eq_rho[pos];
                }
            }
            want *= top;
            assert_eq!(got, want, "extra={extra} mismatch between sublinear eval and scattered W~");
        }
    }

    #[test]
    fn compact_wiring_transparent_and_zk_prove_verify_and_reject_every_tamper() {
        let (layout, w, words, tamper_bits) = rich_fixture();
        let mut rng = XofRng::from_seed([0xA5; 32]);

        // Transparent mode roundtrip.
        let mut tp = BinTranscript::new(b"compact-transparent");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"cw", &mut tp).unwrap();
        let proof = sp.run(&w, &mut rng, &mut tp).unwrap();
        let open = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"compact-transparent");
        let mut sv = SlabVerifier::new(layout.clone(), &open.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"cw", &mut tv).unwrap();
        sv.run(&w, &proof, &mut tv).unwrap();
        sv.finish(&open, &mut tv).unwrap();

        // Hiding mode roundtrip via `Wiring` + `run_hidden` + `ZKU1`.
        harness::run(&layout, &words, &w, harness::Variant::default()).unwrap();

        // Every single descriptor kind catches a 1-bit tamper in both `holds` and hiding mode.
        for (idx, &bit_pos) in tamper_bits.iter().enumerate() {
            let mut bad = words.clone();
            let flipped = !get_bit(&bad, bit_pos);
            set_bit(&mut bad, bit_pos, flipped);
            assert!(!w.holds(&Bits { layout: &layout, words: &bad }), "tamper {idx} undetected by holds()");
            assert!(
                harness::run(&layout, &bad, &w, harness::Variant::default()).is_err(),
                "tamper {idx} undetected by hiding Wiring"
            );
        }

        // Out-of-bounds and overflow checks.
        let size = 1usize << layout.bit_vars();
        let mut oob1 = Wiring::default();
        oob1.equal_strided(0, 64, size - 64, 64, 2, 64);
        assert!(matches!(oob1.weights(&layout, &mut BinTranscript::new(b"oob")), Err(WiringError::Position)));

        let mut oob2 = Wiring::default();
        oob2.fix_zero_strided(size - 10, 64, 1, 11);
        assert!(matches!(oob2.weights(&layout, &mut BinTranscript::new(b"oob")), Err(WiringError::Position)));

        let mut oob3 = Wiring::default();
        oob3.equal_strided(0, usize::MAX, 0, 64, 3, 64);
        assert!(matches!(oob3.weights(&layout, &mut BinTranscript::new(b"oob")), Err(WiringError::Position)));
    }

    /// The wiring's transparent run over `GF(2^192)` as over `GF(2^320)`: the same constraints prove and verify at either with
    /// a shorter proof at three words a value, and a table with one bit changed is refused at either.
    #[test]
    fn explicit_wiring_proves_transparently_at_192_as_at_320() {
        fn at<E: MulField>() -> usize {
            let (layout, w, words, tamper_bits) = rich_fixture();
            let co = w.explicit().over::<E>();
            let (target, dest) = (BinTarget::Everyday80, dsig_binfield::Destination::Offchain);
            let run = |words: Vec<u64>| -> Result<usize, ()> {
                let mut rng = XofRng::from_seed([0xA5; 32]);
                let mut tp = BinTranscript::new(b"explicit-widths");
                let mut sp = SlabProver::commit(layout.clone(), words, target, dest, b"cw", &mut tp).unwrap().over::<E>();
                let proof = sp.run(&co, &mut rng, &mut tp).map_err(|_| ())?;
                let open = sp.open_direct(&mut tp).map_err(|_| ())?;
                let mut tv = BinTranscript::new(b"explicit-widths");
                let mut sv = SlabVerifier::new(layout.clone(), &open.commitment, target, dest, b"cw", &mut tv).unwrap().over::<E>();
                sv.run(&co, &proof, &mut tv).map_err(|_| ())?;
                sv.finish_direct(&open, &mut tv).map_err(|_| ())?;
                Ok(proof.to_bytes().len())
            };
            let len = run(words.clone()).expect("the constraints hold");
            for (i, &bit) in tamper_bits.iter().enumerate() {
                let mut bad = words.clone();
                let flipped = !get_bit(&bad, bit);
                set_bit(&mut bad, bit, flipped);
                assert!(run(bad).is_err(), "bit {i} changed");
            }
            len
        }
        let (narrow, wide) = (at::<dsig_binfield::BinExt192>(), at::<BinExt>());
        assert!(narrow < wide, "{narrow} bytes at three words, {wide} at five");
    }
}

#[cfg(test)]
mod block_wiring_tests {
    use super::*;
    use crate::slab::{SlabOpening, SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    const TARGET: BinTarget = BinTarget::Everyday80;

    /// `mark_progression` marks exactly the blocks a run of the progression meets, whatever was
    /// marked before: against visiting every run, over a cover of uneven blocks, progressions that
    /// start in any block, strides below, at and past the block sizes, and marks already set.
    #[test]
    fn mark_progression_marks_the_blocks_its_runs_meet() {
        let mut cover = Vec::new();
        let mut size = 0usize;
        for vars in [3usize, 3, 4, 2, 2, 5, 1, 1, 6, 0, 0, 3] {
            cover.push((size, vars));
            size += 1 << vars;
        }
        let mut cases = 0;
        for start in 0..size {
            for stride in [1usize, 2, 3, 5, 8, 17, 40, 64] {
                for count in [2usize, 3, 7] {
                    for width in [1usize, 2, 5] {
                        if start + (count - 1) * stride + width > size {
                            continue;
                        }
                        for marked in [None, Some(block_of(&cover, start)), Some(cover.len() - 1)] {
                            let mut want = vec![false; cover.len()];
                            let mut got = vec![false; cover.len()];
                            if let Some(m) = marked {
                                want[m] = true;
                                got[m] = true;
                            }
                            for k in 0..count {
                                for b in 0..width {
                                    want[block_of(&cover, start + k * stride + b)] = true;
                                }
                            }
                            mark_progression(&cover, &mut got, start, stride, count, width);
                            assert_eq!(got, want, "start {start} stride {stride} count {count} width {width} marked {marked:?}");
                            cases += 1;
                        }
                    }
                }
            }
        }
        assert!(cases > 10_000, "{cases} cases");
    }

    fn prove(layout: &Layout, words: &[u64], w: &Wiring) -> (WiringProof, SlabOpening) {
        let mut t = BinTranscript::new(b"block-wiring");
        let mut p = SlabProver::commit(layout.clone(), words.to_vec(), TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let proof = p.run(w, &mut XofRng::from_seed([3; 32]), &mut t).unwrap();
        (proof, p.open(&mut t).unwrap())
    }

    fn verify(layout: &Layout, w: &Wiring, proof: &WiringProof, opening: &SlabOpening) -> Result<(), String> {
        let mut t = BinTranscript::new(b"block-wiring");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        v.run(w, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn every_touched_block_from_2_16_bits_is_packed() {
        let mut blocks = vec![(0, 22); 4];
        blocks.push((0, 6));
        assert_eq!(packed_blocks(&blocks, &[0, 1, 2, 3, 4]), [true, true, true, true, false]);
        blocks.push((0, 23));
        blocks.push((0, 16));
        blocks.push((0, 15));
        assert_eq!(packed_blocks(&blocks, &[0, 1, 2, 3, 4, 5, 6, 7]), [true, true, true, true, false, true, true, false]);
        assert_eq!(packed_blocks(&blocks, &[1, 5]), [false, true, false, false, false, true, false, false]);
    }

    #[test]
    fn packed_block_matches_dense_with_pads_and_repeated_positions() {
        let layout = Layout::new(&[("a", 16), ("b", 16)]).unwrap();
        let mut wiring = Wiring::default();
        let offset = 1usize << 16;
        for i in 0..1024 {
            wiring.equal(i * 63, offset + i * 64);
            wiring.fix(offset + 63, i % 5 == 0);
            wiring.fix_word(offset + i * 64, i as u64, 64);
        }
        let words: Vec<_> = (0..layout.words()).map(|i| (i as u64).wrapping_mul(0x9e3779b97f4a7c15)).collect();
        let mut a = BinTranscript::new(b"wiring-gram");
        let ch = wiring.weights(&layout, &mut a).unwrap();
        let mut dense = vec![BinExt::ZERO; 1 << 16];
        let mut cross = vec![BinExt::ZERO; 4096];
        wiring.for_each_weight(&ch, |p, e| {
            if p >= offset {
                dense[p - offset] ^= e;
                for j in 0..64 {
                    if words[p / 64] >> j & 1 != 0 {
                        cross[64 * (p % 64) + j] ^= e;
                    }
                }
            }
        });
        let mut b = a.clone();
        let pads = a.challenge_exts(32);
        assert_eq!(b.challenge_exts(32), pads);
        let block = &words[offset / 64..];
        let expected = Wiring::block_sumcheck_in(block, dense, &mut Tx::padded(&mut a, &pads));
        // The block's record, as the sorting walk keeps it for a packed block.
        struct Recorder {
            off: usize,
            words: usize,
            rec: PackedRecord,
        }
        impl WeightTarget<BinExt> for Recorder {
            fn bit(&mut self, pos: usize, c: Coef) {
                let local = pos.wrapping_sub(self.off) / 64;
                if local < self.words {
                    self.rec.bit(local, pos % 64, c);
                }
            }
            fn run(&mut self, pos: usize, len: usize, c: Coef, weights: &[BinExt]) {
                let local = pos.wrapping_sub(self.off) / 64;
                if local < self.words {
                    self.rec.run(local, (pos % 64, len, weights.len()), c, weights);
                }
            }
        }
        let mut recorder = Recorder { off: offset, words: block.len(), rec: PackedRecord::default() };
        wiring.for_each_weight_split(&ch, &mut recorder);
        assert_eq!(recorder.rec.cross(block, &ch.sources), cross, "the record's matrix is the dense weights' matrix");
        let actual = Wiring::packed_sumcheck_in(block, cross, None, recorder.rec, &ch.sources, &mut Tx::padded(&mut b, &pads));
        assert_eq!(actual, expected);
        assert_eq!(a.challenge_ext(), b.challenge_ext());
    }

    #[test]
    fn the_cover_partitions_the_table_into_aligned_blocks() {
        for segs in [
            vec![("a", 12), ("b", 12), ("c", 13)],
            vec![("a", 6)],
            vec![("big", 14), ("x", 7), ("y", 9), ("z", 6)],
            vec![("a", 10), ("b", 6), ("c", 6), ("d", 11)],
        ] {
            let layout = Layout::new(&segs).unwrap();
            let c = cover(&layout);
            let mut pos = 0usize;
            for &(off, vars) in &c {
                assert_eq!(off, pos, "contiguous");
                assert_eq!(off & ((1 << vars) - 1), 0, "aligned");
                assert!(vars >= 6, "whole words");
                pos += 1 << vars;
            }
            assert_eq!(pos, 1 << layout.bit_vars(), "covers the table");
            for s in layout.segments() {
                assert!(c.contains(&(s.offset, s.vars)), "every segment is a block");
            }
        }
    }

    #[test]
    fn the_verifier_touches_exactly_the_blocks_the_weights_land_in() {
        let (layout, w, _, _) = super::compact_wiring_tests::rich_fixture_for_blocks();
        let c = cover(&layout);
        let touched = w.touched_blocks(&c);
        let ch = w.weights(&layout, &mut BinTranscript::new(b"touch")).unwrap();
        let mut hit = vec![false; c.len()];
        w.for_each_weight(&ch, |pos, _| hit[block_of(&c, pos)] = true);
        assert_eq!(touched, hit);
        assert!(touched.iter().filter(|&&x| x).count() >= 3, "the fixture spans several blocks");
    }

    #[test]
    fn moving_or_dropping_a_block_share_is_rejected() {
        let (layout, w, words, _) = super::compact_wiring_tests::rich_fixture_for_blocks();
        let (proof, opening) = prove(&layout, &words, &w);
        verify(&layout, &w, &proof, &opening).unwrap();
        assert!(proof.parts.len() >= 2);
        assert_eq!(WiringProof::from_bytes(&proof.to_bytes()).unwrap(), proof);
        assert_eq!(proof.to_bytes().len(), proof.wire_len());
        assert!(WiringProof::from_bytes(&proof.to_bytes()[1..]).is_none());

        // Shift some of one block's share to another: the total still matches the target.
        let mut bad = proof.clone();
        let delta = BinExt::basis(5);
        bad.parts[0].sum ^= delta;
        bad.parts[1].sum ^= delta;
        assert!(verify(&layout, &w, &bad, &opening).is_err());
        // Drop a block.
        let mut bad = proof.clone();
        bad.parts.pop();
        assert!(verify(&layout, &w, &bad, &opening).unwrap_err().contains("Shape"));
        // A block's sumcheck with a round too few.
        let mut bad = proof;
        bad.parts[0].rounds.pop();
        assert!(verify(&layout, &w, &bad, &opening).unwrap_err().contains("Shape"));
    }

    #[test]
    fn every_tamper_is_rejected_in_the_transparent_mode() {
        let (layout, w, words, tamper_bits) = super::compact_wiring_tests::rich_fixture_for_blocks();
        for (idx, &bit) in tamper_bits.iter().enumerate() {
            let mut bad = words.clone();
            bad[bit >> 6] ^= 1 << (bit & 63);
            let (proof, opening) = prove(&layout, &bad, &w);
            assert!(verify(&layout, &w, &proof, &opening).is_err(), "tamper {idx}");
        }
    }

    #[test]
    fn constraints_in_the_gaps_between_segments_are_enforced() {
        // Segments of 2^10 and 2^6 bits leave gap blocks between and after them.
        let layout = Layout::new(&[("a", 10), ("b", 6)]).unwrap();
        let c = cover(&layout);
        let gap = *c.iter().find(|&&(off, vars)| !layout.segments().iter().any(|s| (s.offset, s.vars) == (off, vars))).unwrap();
        let mut rng = XofRng::from_seed([8; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let a = layout.word_range(layout.id("a").unwrap()).start;
        let g = gap.0 >> 6;
        words[g] = words[a + 3];
        let mut w = Wiring::default();
        w.equal_run((a + 3) << 6, g << 6, 64);
        w.fix_word((g + 1) << 6, words[g + 1], 64);
        let (proof, opening) = prove(&layout, &words, &w);
        verify(&layout, &w, &proof, &opening).unwrap();
        for bit in [(g << 6) + 17, ((g + 1) << 6) + 40] {
            let mut bad = words.clone();
            bad[bit >> 6] ^= 1 << (bit & 63);
            let (proof, opening) = prove(&layout, &bad, &w);
            assert!(verify(&layout, &w, &proof, &opening).is_err(), "gap bit {bit}");
        }
        // An empty wiring touches no block and leaves no claim (a slab needs another coprocessor's
        // claims to open: `BinPcs` refuses an empty claim list).
        let empty = Wiring::default();
        let bits = Bits { layout: &layout, words: &words };
        let (proof, claims) = empty.prove(&bits, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(b"e")).unwrap();
        assert!(proof.parts.is_empty() && claims.is_empty());
        assert_eq!(empty.verify(&layout, &proof, &mut BinTranscript::new(b"e")), Ok(Vec::new()));
    }

    #[test]
    fn wiring_runs_hiding_with_refusals_and_two_witnesses() {
        use crate::hidden::harness;

        let layout = Layout::new(&[("a", 8), ("b", 8)]).unwrap();
        let a = layout.word_range(layout.id("a").unwrap()).start;
        let b = layout.word_range(layout.id("b").unwrap()).start;
        let mut w = Wiring::default();
        w.word_copies.push((a, b));
        w.fixed_words.push((a + 1, 0xDEAD_BEEF_1234_5678));

        let mut wa = vec![0u64; layout.words()];
        wa[a] = 0xAAAA_BBBB_CCCC_DDDD;
        wa[b] = wa[a];
        wa[a + 1] = 0xDEAD_BEEF_1234_5678;
        wa[a + 2] = 0x1111_2222_3333_4444;
        let mut wb = wa.clone();
        wb[a] = 0x5555_6666_7777_8888;
        wb[b] = wb[a];
        wb[a + 2] ^= 0xFFFF_0000_FFFF_0000;

        harness::run(&layout, &wa, &w, harness::Variant::default()).unwrap();
        // Check 0 is the block-sum total check (`sum_B s_B == target`), which fails when a copy constraint is violated.
        let mut bad = wa.clone();
        bad[b] ^= 1;
        harness::false_table_outcomes(&layout, &bad, &w, 0);
        // Two distinct witnesses under one view (shifted pads).
        harness::one_view_two_witnesses(&layout, &w, &wa, &wb, &|p| {
            p.parts
                .iter()
                .map(|part| part.sum)
                .chain(p.parts.iter().flat_map(|part| part.rounds.iter().flatten().copied().chain(core::iter::once(part.value))))
                .collect()
        });
    }
}

#[cfg(test)]
mod linear_wiring_tests {
    use super::*;
    use crate::slab::{LinearOpening, SlabProver, SlabVerifier};
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_binfield::{BinPcsError, BinTarget, Destination, GF2_64};

    fn point(layout: &Layout, salt: u64) -> Vec<BinExt> {
        (0..layout.bit_vars()).map(|i| BinExt::from_gf64(GF2_64::new(salt ^ ((i as u64 + 1) << 7)))).collect()
    }

    /// Prove `w` on `words` as a linear claim, with one external point claim beside it.
    fn prove(layout: &Layout, w: &Wiring, words: &[u64]) -> Result<(Claim, LinearOpening), String> {
        let mut rng = XofRng::from_seed([7; 32]);
        let z = point(layout, 0x9e37_79b9);
        let claim = (z.clone(), mle_eval_bits(words, &z));
        let mut tp = BinTranscript::new(b"linear-wiring");
        let mut sp = SlabProver::commit(layout.clone(), words.to_vec(), BinTarget::Everyday80, Destination::Offchain, b"lw", &mut tp).unwrap();
        sp.push_claims([claim.clone()], &mut tp).unwrap();
        sp.run_linear(&LinearWiring(w), &mut rng, &mut tp).map_err(|e| format!("prove {e:?}"))?;
        Ok((claim, sp.open_linear(&mut tp).map_err(|e| format!("open {e:?}"))?))
    }

    fn verify(layout: &Layout, w: &Wiring, claim: &Claim, opening: &LinearOpening) -> Result<(), String> {
        let mut tv = BinTranscript::new(b"linear-wiring");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.opening.commitment, BinTarget::Everyday80, Destination::Offchain, b"lw", &mut tv).unwrap();
        sv.push_claims([claim.clone()], &mut tv).unwrap();
        sv.run_linear(&LinearWiring(w), &(), &mut tv).map_err(|e| format!("verify run {e:?}"))?;
        sv.finish_linear(opening, &mut tv).map_err(|e| format!("finish {e:?}"))
    }

    fn round_trip(layout: &Layout, w: &Wiring, words: &[u64]) -> Result<(), String> {
        let (claim, opening) = prove(layout, w, words)?;
        verify(layout, w, &claim, &opening)
    }

    /// Every constraint kind, a port-copy family among them, on blocks below the packed size: the
    /// table that holds verifies, a flip of any one constrained bit is refused at the batch, and
    /// so is a moved weight beside the proof.
    #[test]
    fn linear_wiring_accepts_what_holds_and_refuses_each_flipped_bit() {
        let (layout, w, words, tamper) = super::compact_wiring_tests::rich_fixture_for_blocks();
        assert!(!w.families.is_empty() && w.holds(&Bits { layout: &layout, words: &words }));
        let (claim, opening) = prove(&layout, &w, &words).unwrap();
        verify(&layout, &w, &claim, &opening).expect("the table that holds verifies");
        for i in 0..opening.weights.len() {
            let mut moved = LinearOpening { opening: opening.opening.clone(), weights: opening.weights.clone() };
            moved.weights[i] ^= BinExt::ONE;
            assert_eq!(verify(&layout, &w, &claim, &moved), Err("finish Batch(FinalCheck)".into()), "weight {i}");
        }
        for &pos in &tamper {
            let mut bad = words.clone();
            bad[pos >> 6] ^= 1 << (pos & 63);
            assert!(!w.holds(&Bits { layout: &layout, words: &bad }));
            assert_eq!(round_trip(&layout, &w, &bad), Err("finish Batch(FinalCheck)".into()), "bit {pos}");
        }
    }

    /// Copies, a strided copy and a constant on blocks of `2^18` bits, which the walk keeps as
    /// packed records.
    #[test]
    fn linear_wiring_on_packed_blocks() {
        let layout = Layout::new(&[("a", 18), ("b", 18), ("c", 12)]).unwrap();
        let mut rng = XofRng::from_seed([0x31; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let (ra, rb) = (layout.word_range(layout.id("a").unwrap()), layout.word_range(layout.id("b").unwrap()));
        let mut w = Wiring::default();
        for k in 0..900 {
            words[rb.start + 3 + k] = words[ra.start + 5 + k];
        }
        w.equal_word_slice((ra.start + 5) << 6, (rb.start + 3) << 6, 900);
        for k in 0..37 {
            let (sp, dp) = (((ra.start + 1200) << 6) + 128 * k + 3, ((rb.start + 1500) << 6) + 192 * k + 61);
            for b in 0..17 {
                let bit = (words[(sp + b) >> 6] >> ((sp + b) & 63)) & 1;
                words[(dp + b) >> 6] = (words[(dp + b) >> 6] & !(1 << ((dp + b) & 63))) | (bit << ((dp + b) & 63));
            }
        }
        w.equal_strided(((ra.start + 1200) << 6) + 3, 128, ((rb.start + 1500) << 6) + 61, 192, 37, 17);
        words[ra.start + 3000] = 0x0123_4567_89ab_cdef;
        w.fix_word((ra.start + 3000) << 6, 0x0123_4567_89ab_cdef, 64);
        assert!(w.holds(&Bits { layout: &layout, words: &words }));
        round_trip(&layout, &w, &words).expect("the table that holds verifies");
        for pos in [((rb.start + 400) << 6) + 9, ((rb.start + 1500) << 6) + 192 * 20 + 70, ((ra.start + 3000) << 6) + 33] {
            let mut bad = words.clone();
            bad[pos >> 6] ^= 1 << (pos & 63);
            assert!(!w.holds(&Bits { layout: &layout, words: &bad }));
            assert_eq!(round_trip(&layout, &w, &bad), Err("finish Batch(FinalCheck)".into()), "bit {pos}");
        }
    }

    /// A linear claim leaves a prover only through `open_linear` and is discharged only by
    /// `finish_linear`: the plain endings refuse with their claim errors.
    #[test]
    fn plain_endings_refuse_a_pending_linear_claim() {
        let (layout, w, words, _) = super::compact_wiring_tests::rich_fixture_for_blocks();
        let mut rng = XofRng::from_seed([9; 32]);
        let mut tp = BinTranscript::new(b"linear-wiring");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, Destination::Offchain, b"lw", &mut tp).unwrap();
        sp.run_linear(&LinearWiring(&w), &mut rng, &mut tp).unwrap();
        assert_eq!(sp.open(&mut tp).err(), Some(BinPcsError::Claims));
        let (claim, opening) = prove(&layout, &w, &words).unwrap();
        let mut tv = BinTranscript::new(b"linear-wiring");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.opening.commitment, BinTarget::Everyday80, Destination::Offchain, b"lw", &mut tv).unwrap();
        sv.push_claims([claim], &mut tv).unwrap();
        sv.run_linear(&LinearWiring(&w), &(), &mut tv).unwrap();
        assert_eq!(sv.finish(&opening.opening, &mut tv), Err(crate::slab::OpeningError::Batch(crate::claim_batch::ClaimBatchError::Shape)));
    }

    /// Wall time of the block sum-checks against the linear claim on one table of
    /// `2^LINEAR_WIRING_BITS` bits (default 24) with strided copies over half of it, each path
    /// from its run to its opening, the linear one verified.
    #[test]
    #[ignore]
    fn linear_wiring_cost() {
        let bits: usize = std::env::var("LINEAR_WIRING_BITS").ok().and_then(|v| v.parse().ok()).unwrap_or(24);
        let layout = Layout::new(&[("a", bits - 1), ("b", bits - 1)]).unwrap();
        let mut rng = XofRng::from_seed([0x55; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let (ra, rb) = (layout.word_range(layout.id("a").unwrap()), layout.word_range(layout.id("b").unwrap()));
        let half = ra.len() / 2;
        let mut w = Wiring::default();
        for k in 0..half {
            words[rb.start + k] = words[ra.start + 2 * k];
        }
        w.equal_strided(ra.start << 6, 128, rb.start << 6, 64, half, 64);
        for k in 0..half / 4 {
            let (sp, dp) = (((ra.start + 2 * k + 1) << 6) + 5, ((rb.start + half + k) << 6) + 11);
            for b in 0..40 {
                let bit = (words[(sp + b) >> 6] >> ((sp + b) & 63)) & 1;
                words[(dp + b) >> 6] = (words[(dp + b) >> 6] & !(1 << ((dp + b) & 63))) | (bit << ((dp + b) & 63));
            }
        }
        w.equal_strided(((ra.start + 1) << 6) + 5, 128, ((rb.start + half) << 6) + 11, 64, half / 4, 40);
        assert!(w.holds(&Bits { layout: &layout, words: &words }));
        let z = point(&layout, 0x51);
        let claim = (z.clone(), mle_eval_bits(&words, &z));
        let ms = |t: std::time::Instant| t.elapsed().as_secs_f64() * 1e3;
        for rep in 0..3 {
            let mut tp = BinTranscript::new(b"lw-cost");
            let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, Destination::Offchain, b"lw", &mut tp).unwrap();
            sp.push_claims([claim.clone()], &mut tp).unwrap();
            let t0 = std::time::Instant::now();
            let proof = sp.run(&w, &mut rng, &mut tp).unwrap();
            let run = ms(t0);
            let t0 = std::time::Instant::now();
            let opening = sp.open(&mut tp).unwrap();
            let (open, bytes) = (ms(t0), opening.byte_len() + proof.byte_len());

            let mut tp = BinTranscript::new(b"lw-cost");
            let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, Destination::Offchain, b"lw", &mut tp).unwrap();
            sp.push_claims([claim.clone()], &mut tp).unwrap();
            let t0 = std::time::Instant::now();
            sp.run_linear(&LinearWiring(&w), &mut rng, &mut tp).unwrap();
            let lrun = ms(t0);
            let t0 = std::time::Instant::now();
            let lin = sp.open_linear(&mut tp).unwrap();
            let lopen = ms(t0);
            let mut tv = BinTranscript::new(b"lw-cost");
            let mut sv = SlabVerifier::new(layout.clone(), &lin.opening.commitment, BinTarget::Everyday80, Destination::Offchain, b"lw", &mut tv).unwrap();
            sv.push_claims([claim.clone()], &mut tv).unwrap();
            let t0 = std::time::Instant::now();
            sv.run_linear(&LinearWiring(&w), &(), &mut tv).unwrap();
            sv.finish_linear(&lin, &mut tv).unwrap();
            eprintln!(
                "LINEAR_WIRING rep={rep} bits={bits} blocks: run_ms={run:.2} open_ms={open:.2} bytes={bytes} linear: run_ms={lrun:.2} open_ms={lopen:.2} verify_ms={:.2} bytes={}",
                ms(t0),
                lin.byte_len(),
            );
        }
    }
}
