//! Lean-emitted `SLBC` v1/v2 circuits on Solana: one zero-alloc lowering, a frozen `SLIR` view,
//! and the closed-form block sums the cranked verifier evaluates in `O(log count)`.
//!
//! An `SLBC` VK payload is `[slbc_len: u32][SLBC bytes][SLIR]`. `SLIR` is the canonical lowering
//! of the `SLBC` bytes onto the one constraint the `SolanaKeccakSlab` argument proves, the AND row
//! `(A & B) ^ C = 0` over shifted-XOR linear forms of 64-bit words:
//!
//! * flat `andRows` stay flat rows;
//! * a `UniformRowBlock` stays a template (refs + template rows) in its own aligned power-of-two
//!   row sub-cube `row_base | (r << tpl_vars) | t`, never unrolled on chain;
//! * a `ShoutRead` of a table with `addr_bits <= 8` becomes a range row, one bit-select word per
//!   address bit and a multiplexer tree per tuple component whose root row equates the selected
//!   entry to the value form; inside a block these rows are template rows over per-instance words;
//! * an `IntMul` row (`lhs * rhs = hi:lo`, unsigned 64 x 64 -> 128) becomes five flat glue rows and
//!   one 64-instance Horner block `acc' = 2 acc + (x & -bit(y))` with exact carry words.
//!
//! [`lower_and_rows`] and [`lower_tail`] walk the `SLBC` bytes once, validating them, and hand
//! every lowered item to a [`LowerSink`]. The host encoder writes `SLIR` from it, the host prover
//! solves the extended witness from it, and `OP_FREEZE_VK` checks the uploaded `SLIR` against it
//! byte for byte ([`SlirChecker`]), so all three see one lowering.
//!
//! Words of the extended witness: the `numWords` Lean words, then per `IntMul` an optional
//! operand word and `65` records of [`MUL_RECORD_WORDS`] words, then the flat-read auxiliaries,
//! then per block `count` instances of a power-of-two aligned run of auxiliaries.

#[cfg(test)]
use crate::field::EXT3_BYTES;
use crate::field::{Ext3, SlabExt};
use crate::wprg::{FIELD_TAG, LeanShiftOp, MAX_ROW_VARS, MAX_WORD_VARS, WprgView};

pub const SLBC_MAGIC: &[u8; 4] = b"SLBC";
pub const SLIR_MAGIC: &[u8; 4] = b"SLIR";
pub const SLIR_VERSION: u32 = 1;
/// `magic[4] | version u32 | ext_words u32 | row_span u32 | flat_base u32 | flat_vars u8
///  | n_blocks u8 | reserved u16 | wprg_len u32 | blocks_len u32`.
pub const SLIR_HEADER_BYTES: usize = 32;
/// `count u32 | idx_base u32 | row_base u32 | tpl_vars u8 | inst_vars u8 | reserved u16
///  | n_refs u32 | n_rows u32 | total_terms u32`, then `n_refs` refs (`tag u32 | off u32 |
/// stride u32`), `3 * n_rows` constants, `3 * n_rows + 1` term offsets and the 6-byte terms.
pub const SLIR_BLOCK_HEADER_BYTES: usize = 28;
pub const SLIR_REF_BYTES: usize = 12;
/// Public words a statement pins (one `pub_io` block holds at most as many).
pub const MAX_SLBC_PUB: usize = 96;
/// Largest table address width lowered to a multiplexer tree.
pub const MAX_SBF_ADDR_BITS: usize = 8;
pub const MAX_SLBC_TABLES: usize = 16;
pub const MAX_SLIR_BLOCKS: usize = 64;
/// Refs of one lowered block (its `SLBC` refs plus lowering auxiliaries and table words).
pub const MAX_BLOCK_REFS: usize = 128;
/// Largest odd part of a block stride; bounds the carry-automaton state count.
pub const MAX_ODD_STRIDE: usize = 94;
/// Entries of each of the four carry-automaton arrays in the verifier workspace.
pub const DP_CAP: usize = 96;
/// Offset span of one carry-automaton cluster (in units of the stride's power-of-two part).
pub const CLUSTER_SPAN: usize = 63;

// The carry automaton's largest state array is `max(d_len, s_odd + 2)` entries.
const _: () = assert!(MAX_ODD_STRIDE + 2 <= DP_CAP && CLUSTER_SPAN + 1 <= DP_CAP);

/// Work units of one SLIR template-row crank sub-step. A unit is about one `Ext3`
/// multiplication (~350 CU on SBPFv3, from the SLIR steps of the LiteSVM SLBC benchmark), so a
/// full step stays near `0.9M` CU. The crank takes rows while they fit, at least one per step, and
/// `OP_FREEZE_VK` refuses a block with a single row over the budget, so every frozen VK cranks.
pub const SLIR_STEP_WORK: usize = 2_560;
/// Per template row: `eq(r_i, t)`, the side powers of `gamma` and the constants' MLEs.
pub const SLIR_ROW_WORK: usize = 16;
/// Per `Index` term in the constant phase: 64 bit-weight updates.
pub const SLIR_INDEX_TERM_WORK: usize = 64;
/// Per affine term in the weight phase: a shift bilinear (cached) and one multiplication.
pub const SLIR_AFFINE_TERM_WORK: usize = 8;
/// The same of a field ([`LeanShiftOp::Field`]), whose bilinear form takes up to twice the products of a shift.
pub const SLIR_FIELD_TERM_WORK: usize = 2 * SLIR_AFFINE_TERM_WORK;
/// Words of one `IntMul` Horner record: `y, pp, c, lo, d, hi` and two unused words, so the
/// record stride is a power of two and the block's carry automaton has a single state.
pub const MUL_RECORD_WORDS: usize = 8;
pub const MUL_STEPS: usize = 64;
/// Flat-row terms one `OP_FREEZE_VK` call compares; a larger circuit freezes over several calls.
pub const FREEZE_SLBC_TERM_CHUNK: usize = 16_384;
const MAX_EXTRA: usize = 6;
const MAX_WORDS: usize = 1 << MAX_WORD_VARS;
const MAX_ROWS: usize = 1 << MAX_ROW_VARS;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlbcError {
    /// Not a well-formed `SLBC` circuit or `SLIR` lowering.
    Malformed,
    /// Well-formed, but beyond what the Solana verifier runs.
    Unsupported,
    /// The uploaded `SLIR` is not the canonical lowering of the `SLBC` bytes.
    Mismatch,
}

type Res<T> = Result<T, SlbcError>;
use SlbcError::{Malformed, Mismatch, Unsupported};

/// One 6-byte term `(index: u32 LE, tag, amount)`; `index` is a word (flat) or a code (template).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Term {
    pub idx: u32,
    pub tag: u8,
    pub amt: u8,
}

impl Term {
    pub const fn id(idx: u32) -> Self {
        Self { idx, tag: 0, amt: 0 }
    }
    pub const fn sll(idx: u32, s: u8) -> Self {
        Self { idx, tag: 1, amt: s }
    }
    pub const fn srl(idx: u32, s: u8) -> Self {
        Self { idx, tag: 2, amt: s }
    }
    pub const fn sar63(idx: u32) -> Self {
        Self { idx, tag: 3, amt: 63 }
    }
    #[inline]
    pub fn bytes(self) -> [u8; 6] {
        let i = self.idx.to_le_bytes();
        [i[0], i[1], i[2], i[3], self.tag, self.amt]
    }
    #[inline]
    pub fn op(self) -> Option<LeanShiftOp> {
        LeanShiftOp::decode(self.tag, self.amt)
    }
}

#[inline(always)]
fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
fn rd_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

fn get_u32(b: &[u8], off: usize) -> Res<u32> {
    let s = b.get(off..off.checked_add(4).ok_or(Malformed)?).ok_or(Malformed)?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

/// Constant of an encoded `SLBC` linear form (`const u64 | count u32 | count * 6 B`).
#[inline]
fn lin_const(lin: &[u8]) -> u64 {
    if lin.is_empty() { 0 } else { rd_u64(lin, 0) }
}

/// The index of a linear form that is one unshifted index with no constant.
fn lin_bare(lin: &[u8]) -> Option<u32> {
    (lin.len() == 18 && lin_const(lin) == 0 && lin[16] == 0 && lin[17] == 0).then(|| rd_u32(lin, 12))
}

/// One side of a lowered row: an optional encoded `SLBC` linear form, an extra constant and up to
/// [`MAX_EXTRA`] extra terms appended after the form's own terms.
#[derive(Clone, Copy, Debug)]
pub struct LSide<'a> {
    pub lin: &'a [u8],
    pub konst: u64,
    extra: [Term; MAX_EXTRA],
    n_extra: usize,
}

impl<'a> LSide<'a> {
    pub const ZERO: LSide<'static> = LSide { lin: &[], konst: 0, extra: [Term::id(0); MAX_EXTRA], n_extra: 0 };

    pub fn of_lin(lin: &'a [u8]) -> Self {
        LSide { lin, konst: 0, extra: [Term::id(0); MAX_EXTRA], n_extra: 0 }
    }

    pub fn of_terms(terms: &[Term]) -> LSide<'static> {
        let mut s = LSide::ZERO;
        for &t in terms {
            s = s.with(t);
        }
        s
    }

    /// Append one extra term (at most [`MAX_EXTRA`]; the lowering never needs more).
    pub fn with(mut self, t: Term) -> Self {
        self.extra[self.n_extra] = t;
        self.n_extra += 1;
        self
    }

    pub fn with_const(mut self, c: u64) -> Self {
        self.konst ^= c;
        self
    }

    #[inline]
    pub fn constant(&self) -> u64 {
        lin_const(self.lin) ^ self.konst
    }

    /// The encoded 6-byte terms of the linear form (without the extras).
    #[inline]
    pub fn lin_terms(&self) -> &'a [u8] {
        if self.lin.is_empty() { &[] } else { &self.lin[12..] }
    }

    #[inline]
    pub fn extras(&self) -> &[Term] {
        &self.extra[..self.n_extra]
    }

    #[inline]
    pub fn term_count(&self) -> usize {
        self.lin_terms().len() / 6 + self.n_extra
    }

    /// Every term, the form's own first, then the extras.
    pub fn for_each_term(&self, mut f: impl FnMut(Term)) {
        for t in self.lin_terms().chunks_exact(6) {
            f(Term { idx: rd_u32(t, 0), tag: t[4], amt: t[5] });
        }
        for &t in self.extras() {
            f(t);
        }
    }
}

pub type LRow<'a> = [LSide<'a>; 3];

/// Lean `BlockRef`, also used for the lowering's own per-instance and table words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockRef {
    /// Word `off + r * stride` in instance `r`.
    Affine { off: u32, stride: u32 },
    /// The constant `idx_base + r` in instance `r`.
    Index,
}

/// Receiver of one lowering walk. `def` names the word (flat) or code (template) a row defines:
/// it occurs in `C` unshifted once and otherwise only left-shifted, so the row fixes it bit by bit
/// from bit `0` given every word defined before it.
pub trait LowerSink {
    fn flat_row(&mut self, row: &LRow<'_>, def: Option<u32>) -> Res<()>;
    fn block_begin(&mut self, count: u32, idx_base: u32) -> Res<()>;
    fn block_ref(&mut self, r: BlockRef) -> Res<()>;
    fn block_row(&mut self, row: &LRow<'_>, def: Option<u32>) -> Res<()>;
    fn block_end(&mut self) -> Res<()>;
}

#[derive(Clone, Copy)]
struct Rd<'a> {
    b: &'a [u8],
    pos: usize,
}

impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Res<&'a [u8]> {
        let end = self.pos.checked_add(n).ok_or(Malformed)?;
        let s = self.b.get(self.pos..end).ok_or(Malformed)?;
        self.pos = end;
        Ok(s)
    }
    fn u8(&mut self) -> Res<u8> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Res<usize> {
        Ok(rd_u32(self.take(4)?, 0) as usize)
    }
    /// One encoded linear form whose indices are below `bound` and whose ops decode.
    fn lin(&mut self, bound: usize) -> Res<&'a [u8]> {
        let start = self.pos;
        self.take(8)?;
        let n = self.u32()?;
        let terms = self.take(n.checked_mul(6).ok_or(Malformed)?)?;
        for t in terms.chunks_exact(6) {
            if rd_u32(t, 0) as usize >= bound || LeanShiftOp::decode(t[4], t[5]).is_none() {
                return Err(Malformed);
            }
        }
        Ok(&self.b[start..self.pos])
    }
}

/// Fixed-size `SLBC` header and the offsets of its public-word list and first AND row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlbcHeader {
    pub version: u32,
    pub num_words: usize,
    pub n_pub: usize,
    pub n_and: usize,
    pub n_mul: usize,
    pub n_tables: usize,
    pub n_reads: usize,
    pub n_blocks: usize,
    pub pub_off: usize,
    pub and_off: usize,
}

impl SlbcHeader {
    pub fn parse(b: &[u8]) -> Res<Self> {
        let mut r = Rd { b, pos: 0 };
        if r.take(4)? != SLBC_MAGIC {
            return Err(Malformed);
        }
        let version = r.u32()? as u32;
        if version != 1 && version != 2 {
            return Err(Malformed);
        }
        let num_words = r.u32()?;
        let [n_pub, n_and, n_mul, n_tables, n_reads] = [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
        let n_blocks = if version == 2 { r.u32()? } else { 0 };
        if version == 2 && n_blocks == 0 {
            return Err(Malformed);
        }
        if num_words == 0 || num_words > MAX_WORDS || n_pub > MAX_SLBC_PUB {
            return Err(Unsupported);
        }
        let pub_off = r.pos;
        for _ in 0..n_pub {
            if r.u32()? >= num_words {
                return Err(Malformed);
            }
        }
        Ok(Self { version, num_words, n_pub, n_and, n_mul, n_tables, n_reads, n_blocks, pub_off, and_off: r.pos })
    }

    /// Public word `k` (`k < n_pub`) of an already parsed circuit.
    #[inline]
    pub fn pub_word(&self, b: &[u8], k: usize) -> usize {
        rd_u32(b, self.pub_off + 4 * k) as usize
    }
}

fn checked_words(next: usize, add: usize) -> Res<usize> {
    let end = next.checked_add(add).ok_or(Unsupported)?;
    if end > MAX_WORDS { Err(Unsupported) } else { Ok(end) }
}

fn align_up(x: usize, a: usize) -> Res<usize> {
    debug_assert!(a.is_power_of_two());
    x.checked_add(a - 1).map(|v| v & !(a - 1)).ok_or(Unsupported)
}

/// Lower `n` flat AND rows starting at byte `pos`, stopping early once `term_budget` terms have
/// been lowered (at least one row is always lowered). Returns `(rows lowered, next byte)`.
pub fn lower_and_rows<S: LowerSink>(
    b: &[u8],
    hdr: &SlbcHeader,
    pos: usize,
    n: usize,
    term_budget: usize,
    sink: &mut S,
) -> Res<(usize, usize)> {
    let mut r = Rd { b, pos };
    let mut terms = 0usize;
    let mut done = 0usize;
    while done < n && (done == 0 || terms < term_budget) {
        let a = r.lin(hdr.num_words)?;
        let bl = r.lin(hdr.num_words)?;
        let c = r.lin(hdr.num_words)?;
        terms += (a.len() + bl.len() + c.len() - 36) / 6;
        sink.flat_row(&[LSide::of_lin(a), LSide::of_lin(bl), LSide::of_lin(c)], None)?;
        done += 1;
    }
    Ok((done, r.pos))
}

#[derive(Clone, Copy, Debug, Default)]
struct Table {
    addr_bits: usize,
    tuple: usize,
    /// Byte offset of a public table's entries, or `usize::MAX` for a witness slice.
    data_off: usize,
    word_off: usize,
}

#[derive(Clone, Copy)]
enum X {
    Const(u64),
    Word(u32),
}

/// Where a read's lowered rows and auxiliary words go: flat words, or codes of the open block.
struct ReadCtx {
    block: bool,
    bound: usize,
    next_word: usize,
    next_code: usize,
    aux_slot: usize,
    aux_base: usize,
    aux_stride: usize,
    index_mask: [u64; 2],
}

impl ReadCtx {
    fn alloc_aux<S: LowerSink>(&mut self, sink: &mut S) -> Res<u32> {
        if self.block {
            let code = self.new_code()?;
            let off = self.aux_base.checked_add(self.aux_slot).ok_or(Unsupported)?;
            sink.block_ref(BlockRef::Affine { off: off as u32, stride: self.aux_stride as u32 })?;
            self.aux_slot += 1;
            Ok(code)
        } else {
            let w = self.next_word;
            self.next_word = checked_words(w, 1)?;
            Ok(w as u32)
        }
    }

    fn new_code(&mut self) -> Res<u32> {
        let code = self.next_code;
        if code >= MAX_BLOCK_REFS {
            return Err(Unsupported);
        }
        self.next_code += 1;
        Ok(code as u32)
    }

    fn table_word<S: LowerSink>(&mut self, word: usize, sink: &mut S) -> Res<u32> {
        if self.block {
            let code = self.new_code()?;
            sink.block_ref(BlockRef::Affine { off: word as u32, stride: 0 })?;
            Ok(code)
        } else {
            Ok(word as u32)
        }
    }

    fn emit<S: LowerSink>(&self, sink: &mut S, row: &LRow<'_>, def: Option<u32>) -> Res<()> {
        if self.block { sink.block_row(row, def) } else { sink.flat_row(row, def) }
    }

    fn is_index(&self, code: u32) -> bool {
        let c = code as usize;
        self.block && c < 128 && (self.index_mask[c >> 6] >> (c & 63)) & 1 == 1
    }

    /// A bare operand usable directly as a word (a flat word, or an affine template code).
    fn bare(&self, lin: &[u8]) -> Option<u32> {
        lin_bare(lin).filter(|&i| !self.is_index(i))
    }
}

/// Parse one read header and address form; `(table, address form)`.
fn read_head<'a>(r: &mut Rd<'a>, tabs: &[Table], n_tables: usize, bound: usize) -> Res<(Table, &'a [u8])> {
    let (t, n_vals) = (r.u32()?, r.u32()?);
    if t >= n_tables || tabs[t].tuple != n_vals {
        return Err(Malformed);
    }
    Ok((tabs[t], r.lin(bound)?))
}

/// Auxiliary words one read lowers to; skips the read in `r`.
fn read_aux_count(r: &mut Rd<'_>, tabs: &[Table], n_tables: usize, ctx: &ReadCtx) -> Res<usize> {
    let (tab, addr) = read_head(r, tabs, n_tables, ctx.bound)?;
    for _ in 0..tab.tuple {
        r.lin(ctx.bound)?;
    }
    let proj = usize::from(ctx.bare(addr).is_none());
    let inner = tab.tuple.checked_mul((1usize << tab.addr_bits) - 2).ok_or(Unsupported)?;
    proj.checked_add(tab.addr_bits).and_then(|v| v.checked_add(inner)).ok_or(Unsupported)
}

fn entry<S: LowerSink>(ctx: &mut ReadCtx, sink: &mut S, b: &[u8], tab: &Table, e: usize, j: usize) -> Res<X> {
    let cell = e * tab.tuple + j;
    if tab.data_off != usize::MAX {
        Ok(X::Const(rd_u64(b, tab.data_off + 8 * cell)))
    } else {
        Ok(X::Word(ctx.table_word(tab.word_off + cell, sink)?))
    }
}

/// One multiplexer node `out = x0 ^ ((x0 ^ x1) & -bit)`; the root equates `out` to `val`.
fn mux_node<S: LowerSink>(
    ctx: &mut ReadCtx,
    sink: &mut S,
    x0: X,
    x1: X,
    sel: u32,
    root: Option<&[u8]>,
) -> Res<Option<X>> {
    let mut a = LSide::ZERO;
    for x in [x0, x1] {
        a = match x {
            X::Const(c) => a.with_const(c),
            X::Word(w) => a.with(Term::id(w)),
        };
    }
    let b = LSide::ZERO.with(Term::sar63(sel));
    let (c, out, def) = match root {
        Some(val) => (LSide::of_lin(val), None, None),
        None => {
            let m = ctx.alloc_aux(sink)?;
            (LSide::ZERO.with(Term::id(m)), Some(X::Word(m)), Some(m))
        }
    };
    let c = match x0 {
        X::Const(k) => c.with_const(k),
        X::Word(w) => c.with(Term::id(w)),
    };
    ctx.emit(sink, &[a, b, c], def)?;
    Ok(out)
}

/// Lower one read: optional address projection, range row, bit-select words, then one
/// post-order multiplexer tree per tuple component.
fn lower_read<S: LowerSink>(
    r: &mut Rd<'_>,
    b: &[u8],
    tabs: &[Table],
    n_tables: usize,
    ctx: &mut ReadCtx,
    sink: &mut S,
) -> Res<()> {
    let (tab, addr) = read_head(r, tabs, n_tables, ctx.bound)?;
    let ab = tab.addr_bits;
    let aw = match ctx.bare(addr) {
        Some(w) => w,
        None => {
            let p = ctx.alloc_aux(sink)?;
            let c = LSide::of_lin(addr).with(Term::id(p));
            ctx.emit(sink, &[LSide::ZERO, LSide::ZERO, c], Some(p))?;
            p
        }
    };
    let range = LSide::ZERO.with(Term::srl(aw, ab as u8));
    ctx.emit(sink, &[LSide::ZERO, LSide::ZERO, range], None)?;
    let mut sel = [0u32; MAX_SBF_ADDR_BITS];
    for (k, slot) in sel.iter_mut().enumerate().take(ab) {
        let s = ctx.alloc_aux(sink)?;
        let c = LSide::ZERO.with(Term::id(s)).with(Term::sll(aw, (63 - k) as u8));
        ctx.emit(sink, &[LSide::ZERO, LSide::ZERO, c], Some(s))?;
        *slot = s;
    }
    for j in 0..tab.tuple {
        let val = r.lin(ctx.bound)?;
        let mut pending: [Option<X>; MAX_SBF_ADDR_BITS] = [None; MAX_SBF_ADDR_BITS];
        for n in 0..(1usize << (ab - 1)) {
            let x0 = entry(ctx, sink, b, &tab, 2 * n, j)?;
            let x1 = entry(ctx, sink, b, &tab, 2 * n + 1, j)?;
            let mut v = mux_node(ctx, sink, x0, x1, sel[0], (ab == 1).then_some(val))?;
            let mut lvl = 0usize;
            while lvl + 1 < ab {
                match pending[lvl].take() {
                    Some(left) => {
                        let right = v.ok_or(Malformed)?;
                        let root = (lvl + 2 == ab).then_some(val);
                        v = mux_node(ctx, sink, left, right, sel[lvl + 1], root)?;
                        lvl += 1;
                    }
                    None => {
                        pending[lvl] = v;
                        break;
                    }
                }
            }
        }
    }
    Ok(())
}

/// `IntMul` Horner block codes.
const M_Y: u32 = 0;
const M_PP: u32 = 1;
const M_C: u32 = 2;
const M_LO: u32 = 3;
const M_D: u32 = 4;
const M_HI: u32 = 5;
const M_YN: u32 = 6;
const M_LON: u32 = 7;
const M_HIN: u32 = 8;
const M_X: u32 = 9;

/// The 64-instance Horner block of one `IntMul` row over records at `rec` (instance `k` reads
/// record `k` and writes `y, lo, hi` of record `k + 1`) and multiplicand word `x`:
/// `y' = y << 1`, `pp = x & -(y >> 63)`, `lo' = (lo << 1) + pp` with carries `c`,
/// `hi' = ((hi << 1) | (lo >> 63)) + (c >> 63)` with carries `d`.
fn lower_mul_block<S: LowerSink>(sink: &mut S, rec: usize, x: u32) -> Res<()> {
    let w = MUL_RECORD_WORDS as u32;
    let rec = rec as u32;
    sink.block_begin(MUL_STEPS as u32, 0)?;
    for off in [0, 1, 2, 3, 4, 5, w, w + 3, w + 5] {
        sink.block_ref(BlockRef::Affine { off: rec + off, stride: w })?;
    }
    sink.block_ref(BlockRef::Affine { off: x, stride: 0 })?;
    let z = LSide::ZERO;
    let t = LSide::of_terms;
    // Rows are emitted one at a time so no frame holds more than one `LRow`.
    sink.block_row(&[z, z, t(&[Term::id(M_YN), Term::sll(M_Y, 1)])], Some(M_YN))?;
    sink.block_row(&[t(&[Term::id(M_X)]), t(&[Term::sar63(M_Y)]), t(&[Term::id(M_PP)])], Some(M_PP))?;
    let c1 = Term::sll(M_C, 1);
    sink.block_row(
        &[t(&[Term::sll(M_LO, 1), c1]), t(&[Term::id(M_PP), c1]), t(&[Term::id(M_C), c1])],
        Some(M_C),
    )?;
    sink.block_row(&[z, z, t(&[Term::id(M_LON), Term::sll(M_LO, 1), Term::id(M_PP), c1])], Some(M_LON))?;
    let d1 = Term::sll(M_D, 1);
    sink.block_row(
        &[
            t(&[Term::sll(M_HI, 1), Term::srl(M_LO, 63), d1]),
            t(&[Term::srl(M_C, 63), d1]),
            t(&[Term::id(M_D), d1]),
        ],
        Some(M_D),
    )?;
    let hin = [Term::id(M_HIN), Term::sll(M_HI, 1), Term::srl(M_LO, 63), Term::srl(M_C, 63), d1];
    sink.block_row(&[z, z, t(&hin)], Some(M_HIN))?;
    sink.block_end()
}

/// Lower everything after the flat AND rows (`pos` is the byte after the last one): `IntMul`
/// rows, tables, flat reads and blocks. Returns the extended word count.
pub fn lower_tail<S: LowerSink>(b: &[u8], hdr: &SlbcHeader, pos: usize, sink: &mut S) -> Res<usize> {
    let (words, end) = lower_tail_range(b, hdr, pos, sink)?;
    if end != b.len() { return Err(Malformed); }
    Ok(words)
}

// Return the exact source cursor as well, so uniform banks can stop
// after a whole block and resume without decoding prior templates.
fn lower_tail_range<S: LowerSink>(b: &[u8], hdr: &SlbcHeader, pos: usize, sink: &mut S) -> Res<(usize, usize)> {
    let nw = hdr.num_words;
    let mut r = Rd { b, pos };
    let mut next = nw;

    for _ in 0..hdr.n_mul {
        let [lhs, rhs, lo, hi] = [r.lin(nw)?, r.lin(nw)?, r.lin(nw)?, r.lin(nw)?];
        let x = match lin_bare(rhs) {
            Some(w) => w,
            None => {
                let p = next as u32;
                next = checked_words(next, 1)?;
                sink.flat_row(&[LSide::ZERO, LSide::ZERO, LSide::of_lin(rhs).with(Term::id(p))], Some(p))?;
                p
            }
        };
        let rec = align_up(next, MUL_RECORD_WORDS)?;
        next = checked_words(rec, (MUL_STEPS + 1) * MUL_RECORD_WORDS)?;
        let last = rec + MUL_STEPS * MUL_RECORD_WORDS;
        let (y0, lo0, hi0) = (rec as u32, (rec + 3) as u32, (rec + 5) as u32);
        let z = LSide::ZERO;
        sink.flat_row(&[z, z, LSide::of_lin(lhs).with(Term::id(y0))], Some(y0))?;
        sink.flat_row(&[z, z, z.with(Term::id(lo0))], Some(lo0))?;
        sink.flat_row(&[z, z, z.with(Term::id(hi0))], Some(hi0))?;
        sink.flat_row(&[z, z, LSide::of_lin(lo).with(Term::id((last + 3) as u32))], None)?;
        sink.flat_row(&[z, z, LSide::of_lin(hi).with(Term::id((last + 5) as u32))], None)?;
        lower_mul_block(sink, rec, x)?;
    }

    if hdr.n_tables > MAX_SLBC_TABLES {
        return Err(Unsupported);
    }
    let mut tabs = [Table::default(); MAX_SLBC_TABLES];
    for tab in tabs.iter_mut().take(hdr.n_tables) {
        let (addr_bits, tuple, kind) = (r.u32()?, r.u32()?, r.u8()?);
        if tuple == 0 {
            return Err(Malformed);
        }
        if !(1..=MAX_SBF_ADDR_BITS).contains(&addr_bits) {
            return Err(Unsupported);
        }
        let cells = (1usize << addr_bits).checked_mul(tuple).ok_or(Malformed)?;
        *tab = match kind {
            0 => {
                let data_off = r.pos;
                r.take(cells.checked_mul(8).ok_or(Malformed)?)?;
                Table { addr_bits, tuple, data_off, word_off: 0 }
            }
            1 => {
                let word_off = r.u32()?;
                if word_off.checked_add(cells).is_none_or(|end| end > nw) {
                    return Err(Malformed);
                }
                Table { addr_bits, tuple, data_off: usize::MAX, word_off }
            }
            _ => return Err(Malformed),
        };
    }

    let mut ctx = ReadCtx {
        block: false,
        bound: nw,
        next_word: next,
        next_code: 0,
        aux_slot: 0,
        aux_base: 0,
        aux_stride: 0,
        index_mask: [0; 2],
    };
    for _ in 0..hdr.n_reads {
        lower_read(&mut r, b, &tabs, hdr.n_tables, &mut ctx, sink)?;
    }
    next = ctx.next_word;

    for _ in 0..hdr.n_blocks {
        let [count, idx_base, n_refs, n_and, n_reads] = [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
        if n_refs > MAX_BLOCK_REFS {
            return Err(Unsupported);
        }
        let refs_pos = r.pos;
        let mut index_mask = [0u64; 2];
        for code in 0..n_refs {
            match r.u8()? {
                0 => {
                    let (off, stride) = (r.u32()?, r.u32()?);
                    if count > 0 {
                        let last = (count - 1).checked_mul(stride).and_then(|s| s.checked_add(off));
                        if last.is_none_or(|w| w >= nw) {
                            return Err(Malformed);
                        }
                        if count > 1 && stride > 0 && (stride >> stride.trailing_zeros()) > MAX_ODD_STRIDE {
                            return Err(Unsupported);
                        }
                    }
                }
                1 => index_mask[code >> 6] |= 1 << (code & 63),
                _ => return Err(Malformed),
            }
        }
        let and_pos = r.pos;
        // Only reads need a sizing pass for auxiliary words. A nonempty
        // AND-only template can validate terms as it emits each row.
        // Empty instances still need to consume the source bytes here.
        let one_pass = n_reads == 0 && count > 0;
        if !one_pass {
            for _ in 0..3 * n_and {
                r.lin(n_refs)?;
            }
        }
        let mut pre = ReadCtx { block: true, bound: n_refs, index_mask, ..ctx_template() };
        let mut aux = 0usize;
        for _ in 0..n_reads {
            aux = aux.checked_add(read_aux_count(&mut r, &tabs, hdr.n_tables, &pre)?).ok_or(Unsupported)?;
        }
        let end_pos = r.pos;
        if count == 0 || (n_and == 0 && n_reads == 0) {
            continue;
        }
        let stride = if aux == 0 { 0 } else { aux.checked_next_power_of_two().ok_or(Unsupported)? };
        let base = if stride == 0 { next } else { align_up(next, stride)? };
        next = checked_words(base, count.checked_mul(stride).ok_or(Unsupported)?)?;

        sink.block_begin(count as u32, idx_base as u32)?;
        let mut rr = Rd { b, pos: refs_pos };
        for _ in 0..n_refs {
            let rf = match rr.u8()? {
                0 => BlockRef::Affine { off: rr.u32()? as u32, stride: rr.u32()? as u32 },
                _ => BlockRef::Index,
            };
            sink.block_ref(rf)?;
        }
        rr.pos = and_pos;
        for _ in 0..n_and {
            let [a, bl, c] = [rr.lin(n_refs)?, rr.lin(n_refs)?, rr.lin(n_refs)?];
            sink.block_row(&[LSide::of_lin(a), LSide::of_lin(bl), LSide::of_lin(c)], None)?;
        }
        pre.next_code = n_refs;
        pre.aux_base = base;
        pre.aux_stride = stride;
        for _ in 0..n_reads {
            lower_read(&mut rr, b, &tabs, hdr.n_tables, &mut pre, sink)?;
        }
        if one_pass {
            r.pos = rr.pos;
        } else if pre.aux_slot != aux || rr.pos != end_pos {
            return Err(Malformed);
        }
        sink.block_end()?;
    }
    Ok((next, r.pos))
}

const fn ctx_template() -> ReadCtx {
    ReadCtx {
        block: false,
        bound: 0,
        next_word: 0,
        next_code: 0,
        aux_slot: 0,
        aux_base: 0,
        aux_stride: 0,
        index_mask: [0; 2],
    }
}

#[inline]
pub const fn ceil_log2(n: usize) -> usize {
    if n <= 1 { 0 } else { (usize::BITS - (n - 1).leading_zeros()) as usize }
}

/// Largest-first placement of power-of-two row regions (`vars[0]` the flat region, then the
/// blocks): every region of `2^v` rows starts at a multiple of `2^v`, and the regions tile
/// `0..span`. Writes each region's first row into `bases` and returns `span`.
pub fn slir_layout(vars: &[u8], bases: &mut [u32]) -> Res<usize> {
    let mut cursor = 0usize;
    for v in (0..=MAX_ROW_VARS).rev() {
        for (i, &rv) in vars.iter().enumerate() {
            if rv as usize == v {
                bases[i] = cursor as u32;
                cursor += 1 << v;
            }
        }
    }
    if cursor > MAX_ROWS { Err(Unsupported) } else { Ok(cursor) }
}

/// Zero-copy view of one frozen `SLIR` block record.
#[derive(Clone, Copy, Debug)]
pub struct BlockView<'a> {
    rec: &'a [u8],
    pub count: usize,
    pub idx_base: usize,
    pub row_base: usize,
    pub tpl_vars: usize,
    pub inst_vars: usize,
    pub n_refs: usize,
    pub n_rows: usize,
    pub total_terms: usize,
    consts_base: usize,
    offsets_base: usize,
    terms_base: usize,
}

impl<'a> BlockView<'a> {
    /// Parse the record at the start of `bytes`; `None` if it does not fit. Returns the view and
    /// the record's byte length.
    pub fn parse(bytes: &'a [u8]) -> Option<(Self, usize)> {
        if bytes.len() < SLIR_BLOCK_HEADER_BYTES {
            return None;
        }
        let n_refs = rd_u32(bytes, 16) as usize;
        let n_rows = rd_u32(bytes, 20) as usize;
        let total_terms = rd_u32(bytes, 24) as usize;
        let consts_base = SLIR_BLOCK_HEADER_BYTES.checked_add(n_refs.checked_mul(SLIR_REF_BYTES)?)?;
        let offsets_base = consts_base.checked_add(n_rows.checked_mul(24)?)?;
        let terms_base = offsets_base.checked_add(n_rows.checked_mul(3)?.checked_add(1)?.checked_mul(4)?)?;
        let len = terms_base.checked_add(total_terms.checked_mul(6)?)?;
        if bytes.len() < len {
            return None;
        }
        Some((
            Self {
                rec: &bytes[..len],
                count: rd_u32(bytes, 0) as usize,
                idx_base: rd_u32(bytes, 4) as usize,
                row_base: rd_u32(bytes, 8) as usize,
                tpl_vars: bytes[12] as usize,
                inst_vars: bytes[13] as usize,
                n_refs,
                n_rows,
                total_terms,
                consts_base,
                offsets_base,
                terms_base,
            },
            len,
        ))
    }

    #[inline]
    pub fn reference(&self, code: usize) -> BlockRef {
        let at = SLIR_BLOCK_HEADER_BYTES + SLIR_REF_BYTES * code;
        if rd_u32(self.rec, at) == 1 {
            BlockRef::Index
        } else {
            BlockRef::Affine { off: rd_u32(self.rec, at + 4), stride: rd_u32(self.rec, at + 8) }
        }
    }

    #[inline]
    pub fn row_consts(&self, t: usize) -> [u64; 3] {
        let at = self.consts_base + 24 * t;
        [rd_u64(self.rec, at), rd_u64(self.rec, at + 8), rd_u64(self.rec, at + 16)]
    }

    #[inline]
    pub fn side_terms(&self, t: usize, side: usize) -> &'a [u8] {
        let lin = 3 * t + side;
        let lo = rd_u32(self.rec, self.offsets_base + 4 * lin) as usize;
        let hi = rd_u32(self.rec, self.offsets_base + 4 * (lin + 1)) as usize;
        &self.rec[self.terms_base + 6 * lo..self.terms_base + 6 * hi]
    }

    /// Crank work of template row `t`: `(constant phase, weight phase)` in [`SLIR_STEP_WORK`] units.
    pub fn row_work(&self, t: usize) -> (usize, usize) {
        let (mut idx, mut aff) = (0usize, 0usize);
        for side in 0..3 {
            for term in self.side_terms(t, side).chunks_exact(6) {
                let code = u32::from_le_bytes([term[0], term[1], term[2], term[3]]) as usize;
                if code < self.n_refs && self.reference(code) == BlockRef::Index {
                    idx += SLIR_INDEX_TERM_WORK;
                } else if term[4] >= FIELD_TAG {
                    aff += SLIR_FIELD_TERM_WORK;
                } else {
                    aff += SLIR_AFFINE_TERM_WORK;
                }
            }
        }
        (SLIR_ROW_WORK + idx, SLIR_ROW_WORK + aff)
    }

    /// The template-row run a crank sub-step starting at `t_cur` takes in `phase` (`0` constants,
    /// `1` weights): at most `max_rows` rows and `max_work` units, at least one row. Returns the
    /// run's end and its work. A fixed crank passes [`SLIR_STEP_WORK`]; a counted one what its
    /// budget still affords.
    pub fn row_run_end(&self, t_cur: usize, max_rows: usize, phase: usize, max_work: usize) -> (usize, usize) {
        let mut end = t_cur;
        let mut work = 0usize;
        while end < self.n_rows && end - t_cur < max_rows {
            let w = self.row_work(end);
            let w = if phase == 0 { w.0 } else { w.1 };
            if end > t_cur && work + w > max_work {
                break;
            }
            work += w;
            end += 1;
        }
        (end, work)
    }

    /// The template rows' constants (three `u64` a row).
    #[inline]
    pub fn consts(&self) -> &'a [u8] {
        &self.rec[self.consts_base..self.offsets_base]
    }

    /// The template rows' term layout: the CSR offsets and the terms. Two blocks with equal
    /// `tpl_vars`, rows and terms and equal templates read their references the same way.
    #[inline]
    pub fn template(&self) -> &'a [u8] {
        &self.rec[self.offsets_base..]
    }

    fn offset(&self, lin: usize) -> Option<usize> {
        let at = self.offsets_base + 4 * lin;
        Some(u32::from_le_bytes(self.rec.get(at..at + 4)?.try_into().ok()?) as usize)
    }
}

/// Zero-copy view of a frozen `SLBC` VK payload: the `SLBC` bytes and their `SLIR` lowering.
#[derive(Clone, Copy, Debug)]
pub struct SlbcVk<'a> {
    pub slbc: &'a [u8],
    pub hdr: SlbcHeader,
    pub ext_words: usize,
    pub row_span: usize,
    pub flat_base: usize,
    pub flat_vars: usize,
    pub n_blocks: usize,
    pub flat: WprgView<'a>,
    blocks: &'a [u8],
}

/// Byte slices `(slbc, slir header, wprg, blocks)` of a payload, checking only the lengths.
fn split_payload(payload: &[u8]) -> Res<(&[u8], &[u8], &[u8], &[u8])> {
    let slbc_len = get_u32(payload, 0)? as usize;
    let slbc_end = 4usize.checked_add(slbc_len).ok_or(Malformed)?;
    let slbc = payload.get(4..slbc_end).ok_or(Malformed)?;
    let hdr_end = slbc_end.checked_add(SLIR_HEADER_BYTES).ok_or(Malformed)?;
    let head = payload.get(slbc_end..hdr_end).ok_or(Malformed)?;
    if &head[0..4] != SLIR_MAGIC || rd_u32(head, 4) != SLIR_VERSION || rd_u16_at(head, 22) != 0 {
        return Err(Malformed);
    }
    let wprg_len = rd_u32(head, 24) as usize;
    let blocks_len = rd_u32(head, 28) as usize;
    let wprg_end = hdr_end.checked_add(wprg_len).ok_or(Malformed)?;
    let blocks_end = wprg_end.checked_add(blocks_len).ok_or(Malformed)?;
    if blocks_end != payload.len() {
        return Err(Malformed);
    }
    Ok((slbc, head, &payload[hdr_end..wprg_end], &payload[wprg_end..blocks_end]))
}

/// Take out of a payload whose `SLIR` was checked against its `SLBC` bytes what [`SlbcVk::from_frozen`] and the checks of proofs do not read: the circuit behind its public words, of which the
/// `SLIR` is the lowering. The `SLIR` moves up to them. How long the payload is then; `None`, and nothing moved, where it is none.
pub fn drop_source(payload: &mut [u8]) -> Option<usize> {
    let (slbc, ..) = split_payload(payload).ok()?;
    let (end, kept) = (4 + slbc.len(), SlbcHeader::parse(slbc).ok()?.and_off);
    payload.copy_within(end.., 4 + kept);
    payload[..4].copy_from_slice(&(kept as u32).to_le_bytes());
    Some(payload.len() - (end - 4 - kept))
}

#[inline(always)]
fn rd_u16_at(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

impl<'a> SlbcVk<'a> {
    /// `O(n_pub)` view over an `SLBC` VK payload whose `SLIR` `OP_FREEZE_VK` already checked.
    pub fn from_frozen(payload: &'a [u8]) -> Option<Self> {
        let (slbc, head, wprg, blocks) = split_payload(payload).ok()?;
        let hdr = SlbcHeader::parse(slbc).ok()?;
        let flat = WprgView::from_frozen(wprg)?;
        Some(Self {
            slbc,
            hdr,
            ext_words: rd_u32(head, 8) as usize,
            row_span: rd_u32(head, 12) as usize,
            flat_base: rd_u32(head, 16) as usize,
            flat_vars: head[20] as usize,
            n_blocks: head[21] as usize,
            flat,
            blocks,
        })
    }

    /// Fully check `payload` (its `SLIR` against the canonical lowering of its `SLBC` bytes) in
    /// one pass and return its view. The cranked verifier and the host use this; `OP_FREEZE_VK`
    /// runs the same check in budgeted calls ([`slbc_freeze_step`]).
    pub fn parse(payload: &'a [u8]) -> Res<Self> {
        let mut st = SlbcFreeze::START;
        loop {
            if slbc_freeze_step(payload, &mut st, usize::MAX)? {
                break;
            }
        }
        Self::from_frozen(payload).ok_or(Malformed)
    }

    /// Row-index variables of the whole circuit, at least [`crate::wprg::MIN_ROW_VARS`] (the
    /// outer finals' blinding needs it).
    #[inline]
    pub fn row_vars(&self) -> usize {
        self.row_span.max(1 << crate::wprg::MIN_ROW_VARS).next_power_of_two().trailing_zeros() as usize
    }

    /// Block `i` (`i < n_blocks`) of a frozen payload.
    pub fn block(&self, i: usize) -> Option<BlockView<'a>> {
        let mut at = 0usize;
        for _ in 0..i {
            at += BlockView::parse(self.blocks.get(at..)?)?.1;
        }
        Some(BlockView::parse(self.blocks.get(at..)?)?.0)
    }

    /// Blocks `i..n_blocks` of a frozen payload, in order, each parsed once.
    pub fn blocks_from(&self, i: usize) -> impl Iterator<Item = BlockView<'a>> + 'a {
        let blocks = self.blocks;
        let mut at = 0usize;
        let mut k = 0usize;
        let n = self.n_blocks;
        core::iter::from_fn(move || {
            while k < n {
                let (bv, len) = BlockView::parse(blocks.get(at..)?)?;
                at += len;
                k += 1;
                if k > i {
                    return Some(bv);
                }
            }
            None
        })
    }
}

/// Progress of an immutable `SLBC` freeze. The source cursor points to
/// the next unchecked flat AND row or the next template block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlbcFreeze {
    pub rows_checked: usize,
    pub pos: usize,
    /// Checked source blocks, including empty blocks omitted from SLIR.
    pub source_blocks: usize,
    pub emitted_blocks: usize,
}

impl SlbcFreeze {
    pub const START: Self = Self { rows_checked: 0, pos: 0, source_blocks: 0, emitted_blocks: 0 };
}

/// Compare a bounded run of flat rows. Uniform AND-only banks then
/// advance a whole number of templates per call. Circuits requiring
/// shared auxiliary state finish in one tail pass. Only a fully checked
/// `SLIR` returns `true`. The host uses `usize::MAX` for one-shot lowering.
pub fn slbc_freeze_step(payload: &[u8], st: &mut SlbcFreeze, term_budget: usize) -> Res<bool> {
    let (slbc, head, wprg, blocks) = split_payload(payload)?;
    let hdr = SlbcHeader::parse(slbc)?;
    let flat = WprgView::parse_header(wprg).ok_or(Malformed)?;
    let mut chk = SlirChecker::new(flat, blocks, st.rows_checked);
    let pos = if st.rows_checked == 0 && st.source_blocks == 0 { hdr.and_off } else { st.pos };
    // Blocks with reads need retained table/auxiliary state. For plain
    // banks every block is independent and the word count stays fixed.
    let banked = term_budget != usize::MAX && hdr.n_blocks > 5
        && hdr.n_mul == 0 && hdr.n_tables == 0 && hdr.n_reads == 0;
    if st.rows_checked < hdr.n_and {
        let mut rows = hdr.n_and - st.rows_checked;
        if banked { rows = rows.min(512); }
        let (done, next) = lower_and_rows(slbc, &hdr, pos, rows, term_budget, &mut chk)?;
        st.rows_checked += done;
        st.pos = next;
        if st.rows_checked < hdr.n_and || banked {
            return Ok(false);
        }
    } else {
        st.pos = pos;
    }
    let ext_words = if banked {
        // The account is immutable after writing the last byte. Rebuild
        // the region layout from the already checked block headers.
        if st.emitted_blocks > st.source_blocks || st.emitted_blocks > MAX_SLIR_BLOCKS {
            return Err(Mismatch);
        }
        for _ in 0..st.emitted_blocks {
            let (bv, len) = BlockView::parse(&blocks[chk.blk_at..]).ok_or(Mismatch)?;
            chk.blk_at += len;
            chk.blk += 1;
            chk.vars[chk.blk] = (bv.tpl_vars + bv.inst_vars) as u8;
        }
        let n_blocks = hdr.n_blocks.checked_sub(st.source_blocks).ok_or(Mismatch)?.min(5);
        let slice = SlbcHeader { n_blocks, ..hdr };
        let (words, end) = lower_tail_range(slbc, &slice, st.pos, &mut chk)?;
        st.source_blocks += n_blocks;
        st.emitted_blocks = chk.blk;
        st.pos = end;
        if st.source_blocks < hdr.n_blocks { return Ok(false); }
        if end != slbc.len() { return Err(Malformed); }
        words
    } else {
        lower_tail(slbc, &hdr, st.pos, &mut chk)?
    };
    chk.finish(&hdr, head, ext_words)?;
    if !flat.offsets_valid() {
        return Err(Mismatch);
    }
    Ok(true)
}

/// [`LowerSink`] comparing each lowered item with the uploaded `SLIR`.
struct SlirChecker<'a> {
    flat: WprgView<'a>,
    blocks: &'a [u8],
    flat_row: usize,
    flat_terms: usize,
    blk: usize,
    blk_at: usize,
    cur: Option<BlockView<'a>>,
    cur_count: usize,
    ref_idx: usize,
    row_idx: usize,
    row_terms: usize,
    vars: [u8; MAX_SLIR_BLOCKS + 1],
}

fn eq_bytes(a: &[u8], b: &[u8]) -> Res<()> {
    if a == b { Ok(()) } else { Err(Mismatch) }
}

/// Compare one lowered row with `(consts, offsets, terms)` of a CSR starting at term `start`.
fn check_row(
    row: &LRow<'_>,
    consts: [u64; 3],
    offset: impl Fn(usize) -> Option<usize>,
    terms: &[u8],
    lin0: usize,
    start: &mut usize,
) -> Res<()> {
    for (side, s) in row.iter().enumerate() {
        if consts[side] != s.constant() {
            return Err(Mismatch);
        }
        let lo = offset(lin0 + side).ok_or(Mismatch)?;
        let hi = offset(lin0 + side + 1).ok_or(Mismatch)?;
        if lo != *start || hi.checked_sub(lo) != Some(s.term_count()) {
            return Err(Mismatch);
        }
        let lt = s.lin_terms();
        let got = terms.get(6 * lo..6 * hi).ok_or(Mismatch)?;
        eq_bytes(&got[..lt.len()], lt)?;
        for (k, t) in s.extras().iter().enumerate() {
            let at = lt.len() + 6 * k;
            eq_bytes(&got[at..at + 6], &t.bytes())?;
        }
        *start = hi;
    }
    Ok(())
}

impl<'a> SlirChecker<'a> {
    fn new(flat: WprgView<'a>, blocks: &'a [u8], rows_checked: usize) -> Self {
        // Rows before `rows_checked` were compared by earlier calls, so their end offset holds.
        let flat_terms =
            get_u32(flat.raw(), flat.offsets_base() + 12 * rows_checked).map_or(usize::MAX, |v| v as usize);
        Self {
            flat,
            blocks,
            flat_row: rows_checked,
            flat_terms,
            blk: 0,
            blk_at: 0,
            cur: None,
            cur_count: 0,
            ref_idx: 0,
            row_idx: 0,
            row_terms: 0,
            vars: [0; MAX_SLIR_BLOCKS + 1],
        }
    }

    fn finish(&mut self, hdr: &SlbcHeader, head: &[u8], ext_words: usize) -> Res<()> {
        if self.flat_row == 0 {
            // A circuit lowered entirely into blocks keeps one empty flat row.
            let zero = [LSide::ZERO; 3];
            self.flat_row(&zero, None)?;
        }
        let f = &self.flat;
        if self.flat_row != f.num_and_rows
            || self.flat_terms != f.total_terms
            || f.num_words != ext_words
            || f.input_words != hdr.num_words
            || f.output_offset != 0
            || f.output_words != 0
            || self.cur.is_some()
            || self.blk_at != self.blocks.len()
        {
            return Err(Mismatch);
        }
        let n_blocks = self.blk;
        let flat_vars = ceil_log2(self.flat_row);
        self.vars[0] = flat_vars as u8;
        let mut bases = [0u32; MAX_SLIR_BLOCKS + 1];
        let span = slir_layout(&self.vars[..n_blocks + 1], &mut bases)?;
        let mut at = 0usize;
        for &base in &bases[1..n_blocks + 1] {
            let (bv, len) = BlockView::parse(&self.blocks[at..]).ok_or(Mismatch)?;
            if bv.row_base != base as usize {
                return Err(Mismatch);
            }
            at += len;
        }
        if rd_u32(head, 8) as usize != ext_words
            || rd_u32(head, 12) as usize != span
            || rd_u32(head, 16) != bases[0]
            || head[20] as usize != flat_vars
            || head[21] as usize != n_blocks
        {
            return Err(Mismatch);
        }
        Ok(())
    }
}

impl LowerSink for SlirChecker<'_> {
    fn flat_row(&mut self, row: &LRow<'_>, _def: Option<u32>) -> Res<()> {
        let f = self.flat;
        let r = self.flat_row;
        if r >= f.num_and_rows || r >= MAX_ROWS {
            return Err(Mismatch);
        }
        let consts = [f.row_const(r, 0), f.row_const(r, 1), f.row_const(r, 2)];
        let raw = f.raw();
        let (ob, tb) = (f.offsets_base(), f.terms_base());
        let offset = |lin: usize| get_u32(raw, ob + 4 * lin).ok().map(|v| v as usize);
        check_row(row, consts, offset, &raw[tb..], 3 * r, &mut self.flat_terms)?;
        self.flat_row += 1;
        Ok(())
    }

    fn block_begin(&mut self, count: u32, idx_base: u32) -> Res<()> {
        if self.cur.is_some() || self.blk >= MAX_SLIR_BLOCKS {
            return Err(Unsupported);
        }
        let (bv, _) = BlockView::parse(self.blocks.get(self.blk_at..).ok_or(Mismatch)?).ok_or(Mismatch)?;
        if bv.count != count as usize || bv.idx_base != idx_base as usize || bv.offset(0) != Some(0) {
            return Err(Mismatch);
        }
        self.cur = Some(bv);
        self.cur_count = count as usize;
        self.ref_idx = 0;
        self.row_idx = 0;
        self.row_terms = 0;
        Ok(())
    }

    fn block_ref(&mut self, r: BlockRef) -> Res<()> {
        let bv = self.cur.ok_or(Mismatch)?;
        if self.ref_idx >= bv.n_refs {
            return Err(Mismatch);
        }
        let mut want = [0u8; SLIR_REF_BYTES];
        match r {
            BlockRef::Affine { off, stride } => {
                want[4..8].copy_from_slice(&off.to_le_bytes());
                want[8..12].copy_from_slice(&stride.to_le_bytes());
            }
            BlockRef::Index => want[0] = 1,
        }
        let at = SLIR_BLOCK_HEADER_BYTES + SLIR_REF_BYTES * self.ref_idx;
        eq_bytes(&bv.rec[at..at + SLIR_REF_BYTES], &want)?;
        self.ref_idx += 1;
        Ok(())
    }

    fn block_row(&mut self, row: &LRow<'_>, _def: Option<u32>) -> Res<()> {
        let bv = self.cur.ok_or(Mismatch)?;
        let t = self.row_idx;
        if t >= bv.n_rows || t >= MAX_ROWS {
            return Err(Mismatch);
        }
        let terms = &bv.rec[bv.terms_base..];
        check_row(row, bv.row_consts(t), |lin| bv.offset(lin), terms, 3 * t, &mut self.row_terms)?;
        let (const_work, weight_work) = bv.row_work(t);
        if const_work > SLIR_STEP_WORK || weight_work > SLIR_STEP_WORK {
            return Err(Unsupported);
        }
        self.row_idx += 1;
        Ok(())
    }

    fn block_end(&mut self) -> Res<()> {
        let bv = self.cur.take().ok_or(Mismatch)?;
        let tv = ceil_log2(self.row_idx);
        let iv = ceil_log2(self.cur_count);
        if self.ref_idx != bv.n_refs
            || self.row_idx != bv.n_rows
            || self.row_terms != bv.total_terms
            || bv.tpl_vars != tv
            || bv.inst_vars != iv
            || tv + iv > MAX_ROW_VARS
            || rd_u16_at(bv.rec, 14) != 0
        {
            return Err(Mismatch);
        }
        self.vars[1 + self.blk] = (tv + iv) as u8;
        self.blk += 1;
        self.blk_at += bv.rec.len();
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// Closed-form block sums (verifier side; `ws` is a caller-owned scratch byte region).
// ---------------------------------------------------------------------------------------------

/// Generic `eq(r, idx)` on the hypercube over [`SlabExt`]: zero when `idx` has bits beyond `r.len()`.
#[inline]
pub fn eq_at_index_in_range_f<F: SlabExt>(r: &[F], idx: usize) -> F {
    if r.len() < usize::BITS as usize && (idx >> r.len()) != 0 {
        return F::ZERO;
    }
    crate::field::eq_at_index_f(r, idx)
}

/// `eq(r, idx)` on the hypercube: zero when `idx` has bits beyond `r.len()`.
#[inline]
pub fn eq_at_index_in_range(r: &[Ext3], idx: usize) -> Ext3 {
    eq_at_index_in_range_f(r, idx)
}

/// Generic `sum_{x < limit} eq(a, x)` in `O(a.len())` multiplications over [`SlabExt`].
pub fn eq_prefix_sum_f<F: SlabExt>(a: &[F], limit: usize) -> F {
    let n = a.len();
    if limit == 0 {
        return F::ZERO;
    }
    if n < usize::BITS as usize && limit >= (1usize << n) {
        return F::ONE;
    }
    // Grow the selected prefix from the least significant bit. When the
    // count bit is set, add the complete lower half and the selected
    // prefix of the upper half. A trailing zero contributes no work.
    let first = limit.trailing_zeros() as usize;
    let mut part = F::ONE ^ a[first];
    for k in first + 1..n {
        let hi = part * a[k];
        part = if (limit >> k) & 1 == 1 { F::ONE ^ a[k] ^ hi } else { part ^ hi };
    }
    part
}

/// `sum_{x < limit} eq(a, x)` in `O(a.len())` multiplications.
pub fn eq_prefix_sum(a: &[Ext3], limit: usize) -> Ext3 {
    eq_prefix_sum_f(a, limit)
}

/// Generic `sum_{r < count} eq(r_r, r) * sum_k bit_w[k] * bit(idx_base + r, k)` over [`SlabExt`].
pub fn eval_index_bit_sum_f<F: SlabExt>(
    r_r: &[F],
    count: usize,
    idx_base: usize,
    ws: &[u8],
    w_off: usize,
) -> F {
    if count == 0 {
        return F::ZERO;
    }
    let iv = r_r.len();
    let idx = idx_base as u64;
    let full = iv < usize::BITS as usize && count >= (1usize << iv);
    let mut weight = [[F::ZERO; 2]; 2];
    let mut acc = [[F::ZERO; 2]; 2];
    weight[0][if full { 0 } else { 1 }] = F::ONE;
    // Above the final variable there are only two possible constant
    // suffixes (with or without carry). Fold their set bits together.
    for k in 0..iv.min(64) {
        let bw = F::read_le(ws, w_off + k * F::BYTES);
        let bk = ((idx >> k) & 1) as usize;
        let mut nw = [[F::ZERO; 2]; 2];
        let mut na = [[F::ZERO; 2]; 2];
        let rw = [F::ONE ^ r_r[k], r_r[k]];
        let ck = (count >> k) & 1;
        for carry in 0..2 {
            for cmp in 0..2 {
                let (w, a) = (weight[carry][cmp], acc[carry][cmp]);
                if w.is_zero() && a.is_zero() {
                    continue;
                }
                let a_with = a ^ (w * bw);
                for (u, &ru) in rw.iter().enumerate() {
                    let s = bk + carry + u;
                    let nc = s >> 1;
                    let ncmp = if full {
                        0
                    } else if u < ck {
                        0
                    } else if u > ck {
                        1
                    } else {
                        cmp
                    };
                    nw[nc][ncmp] ^= ru * w;
                    na[nc][ncmp] ^= ru * if s & 1 == 1 { a_with } else { a };
                }
            }
        }
        weight = nw;
        acc = na;
    }
    let mut sum = acc[0][0] ^ acc[1][0];
    if iv < 64 {
        for carry in 0..2 {
            let mut high = (idx >> iv).wrapping_add(carry as u64) << iv;
            if high == 0 || weight[carry][0].is_zero() { continue; }
            let mut bits = F::ZERO;
            while high != 0 {
                bits ^= F::read_le(ws, w_off + high.trailing_zeros() as usize * F::BYTES);
                high &= high - 1;
            }
            sum ^= weight[carry][0] * bits;
        }
    }
    sum
}

/// `sum_{r < count} eq(r_r, r) * sum_k bit_w[k] * bit(idx_base + r, k)` by a carry automaton
/// over the 64 bit positions, with `bit_w` the 64 `Ext3` entries at `ws[w_off..]`.
pub fn eval_index_bit_sum(r_r: &[Ext3], count: usize, idx_base: usize, ws: &[u8], w_off: usize) -> Ext3 {
    eval_index_bit_sum_f(r_r, count, idx_base, ws, w_off)
}

/// Generic carry-automaton evaluation over [`SlabExt`].
#[allow(clippy::too_many_arguments)]
pub fn affine_cluster_sum_f<F: SlabExt>(
    ws: &mut [u8],
    off: usize,
    r_r: &[F],
    count: usize,
    rho_hi: &[F],
    base_hi: usize,
    s_odd: usize,
    d_len: usize,
) -> Option<F> {
    let iv = r_r.len();
    if count == 0 || d_len == 0 || d_len > DP_CAP || iv > rho_hi.len() {
        return None;
    }
    let arr = |k: usize| off + k * DP_CAP * F::BYTES;
    let at = |k: usize, c: usize| arr(k) + c * F::BYTES;
    let full = iv < usize::BITS as usize && count == (1usize << iv);
    let (mut ge, mut ge_n, mut lt, mut lt_n) = (0usize, 1usize, 2usize, 3usize);
    let mut len = d_len;
    if !full {
        ws[arr(lt)..arr(lt) + len * F::BYTES].fill(0);
    }
    for k in 0..iv {
        let bk = (base_hi >> k) & 1;
        let (r, w) = (r_r[k], rho_hi[k]);
        let both = r * w;
        let wt = [[F::ONE ^ r ^ w ^ both, w ^ both], [r ^ both, both]];
        let next_len = ((len + s_odd) >> 1) + 1;
        if next_len > DP_CAP {
            return None;
        }
        ws[arr(ge_n)..arr(ge_n) + next_len * F::BYTES].fill(0);
        if !full {
            ws[arr(lt_n)..arr(lt_n) + next_len * F::BYTES].fill(0);
        }
        let ck = (count >> k) & 1;
        for c in 0..len {
            let s0 = bk + c;
            let s1 = s0 + s_odd;
            let v_ge = F::read_le(ws, at(ge, c));
            if full {
                if v_ge.is_zero() {
                    continue;
                }
                let x0 = F::read_le(ws, at(ge_n, s0 >> 1)) ^ (v_ge * wt[0][s0 & 1]);
                x0.write_le(ws, at(ge_n, s0 >> 1));
                let x1 = F::read_le(ws, at(ge_n, s1 >> 1)) ^ (v_ge * wt[1][s1 & 1]);
                x1.write_le(ws, at(ge_n, s1 >> 1));
                continue;
            }
            let v_lt = F::read_le(ws, at(lt, c));
            if v_lt.is_zero() && v_ge.is_zero() {
                continue;
            }
            let both = v_lt ^ v_ge;
            let add = |ws: &mut [u8], dst: usize, slot: usize, v: F, w: F| {
                if !v.is_zero() {
                    let x = F::read_le(ws, at(dst, slot)) ^ (v * w);
                    x.write_le(ws, at(dst, slot));
                }
            };
            let (w_lo, w_hi) = (wt[0][s0 & 1], wt[1][s1 & 1]);
            if ck == 1 {
                add(ws, lt_n, s0 >> 1, both, w_lo);
                add(ws, lt_n, s1 >> 1, v_lt, w_hi);
                add(ws, ge_n, s1 >> 1, v_ge, w_hi);
            } else {
                add(ws, lt_n, s0 >> 1, v_lt, w_lo);
                add(ws, ge_n, s0 >> 1, v_ge, w_lo);
                add(ws, ge_n, s1 >> 1, both, w_hi);
            }
        }
        core::mem::swap(&mut ge, &mut ge_n);
        core::mem::swap(&mut lt, &mut lt_n);
        len = next_len;
    }
    let tail = &rho_hi[iv..];
    let hi_base = base_hi >> iv;
    let src = if full { ge } else { lt };
    let mut acc = F::ZERO;
    for c in 0..len {
        let v = F::read_le(ws, at(src, c));
        if !v.is_zero() {
            acc ^= v * eq_at_index_in_range_f(tail, hi_base + c);
        }
    }
    Some(acc)
}

/// Carry-automaton evaluation of
/// `sum_d init[d] * sum_{r < count} eq(r_r, r) * eq(rho_hi, base_hi + d + r * s_odd)`.
///
/// `ws[off..]` holds four [`DP_CAP`]-entry `Ext3` arrays; on entry the first holds
/// `init[..d_len]`. `None` if a state array would exceed [`DP_CAP`] or `r_r` is longer than
/// `rho_hi` (never for a frozen block, whose instance words all lie below `2^word_vars`).
#[allow(clippy::too_many_arguments)]
pub fn affine_cluster_sum(
    ws: &mut [u8],
    off: usize,
    r_r: &[Ext3],
    count: usize,
    rho_hi: &[Ext3],
    base_hi: usize,
    s_odd: usize,
    d_len: usize,
) -> Option<Ext3> {
    affine_cluster_sum_f(ws, off, r_r, count, rho_hi, base_hi, s_odd, d_len)
}

#[cfg(test)]
#[path = "slbc_tests.rs"]
mod tests;
