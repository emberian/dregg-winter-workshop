//! 1-pass cache-linear native SIMD witness evaluator for flat CSR [`WordSystem`] circuits.
//!
//! [`CompiledWordWitness`] compiles any straight-line [`WordSystem`] (including 64-bit and
//! parallel 32-bit carry-chain additions/subtractions) into a flat instruction tape (`steps` +
//! contiguous `terms`) with zero `Vec<u32>` offset indirection:
//!
//! * [`CompiledWordWitness::eval_1`]: evaluates one lane in a single linear pass.
//! * [`CompiledWordWitness::eval_batch`]: evaluates an arbitrary batch of lanes directly into a
//!   [`dsig_slab::word_ops::SimdWordAndCo`] segment word buffer using explicit AVX2 4x64-bit
//!   (`x86_64`), ARM64 2x64-bit (`aarch64`), or portable 4-lane SoA vector loops.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use dsig_slab::word_ops::{PackedWordTerm, ShiftOp, WordSystem};

const TAG_ID: u8 = 0;
const TAG_SLL: u8 = 1;
const TAG_SRL: u8 = 2;
const TAG_SAR: u8 = 3;
const TAG_ROTR32: u8 = 4;
const TAG_ROTR64: u8 = 5;
const TAG_SLL32: u8 = 6;
const TAG_SRL32: u8 = 7;
const TAG_LANE_ROT32: u8 = 8;

/// Errors returned when compiling a [`WordSystem`] into a [`CompiledWordWitness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SimdJitError {
    /// The underlying [`WordSystem`] failed structural validation.
    InvalidSystem,
    /// An input word index is outside `0..word_count`.
    InputOutOfRange { word: usize, word_count: usize },
    /// An input word index appeared more than once.
    DuplicateInput(usize),
    /// Some non-input witness words could not be resolved into a straight-line 1-pass schedule.
    UnresolvableWords { remaining_words: usize },
    /// A word needed at the end of stage `stage` is not solvable from the inputs known by then.
    UnsolvedAtStage { stage: usize, word: usize },
}

/// Pre-unpacked 8-byte term stored contiguously in [`CompiledWordWitness::terms`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FlatTerm {
    word_idx: u32,
    op_tag: u8,
    arg: u8,
    flags: u8,
    _pad: u8,
}

const _: () = assert!(core::mem::size_of::<FlatTerm>() == 8);

impl FlatTerm {
    #[inline]
    fn from_packed(t: PackedWordTerm) -> Self {
        let op = t.op;
        Self {
            word_idx: t.word_idx,
            op_tag: (op & 0xFF) as u8,
            arg: ((op >> 8) & 0xFF) as u8,
            flags: ((op >> 16) & 0xFF) as u8,
            _pad: 0,
        }
    }

    #[inline(always)]
    fn apply_scalar(self, x: u64) -> u64 {
        match self.op_tag {
            TAG_ID => x,
            TAG_SLL => if self.arg >= 64 { 0 } else { x << self.arg },
            TAG_SRL => if self.arg >= 64 { 0 } else { x >> self.arg },
            TAG_SAR => ((x as i64) >> self.arg.min(63)) as u64,
            TAG_ROTR32 => {
                let r = (self.arg & 31) as u32;
                let lo = (x as u32).rotate_right(r) as u64;
                let hi = ((x >> 32) as u32).rotate_right(r) as u64;
                lo | (hi << 32)
            }
            TAG_ROTR64 => x.rotate_right((self.arg & 63) as u32),
            TAG_SLL32 => {
                if self.arg >= 32 {
                    return 0;
                }
                let lo = ((x as u32) << self.arg) as u64;
                let hi = (((x >> 32) as u32) << self.arg) as u64;
                lo | (hi << 32)
            }
            TAG_SRL32 => {
                if self.arg >= 32 {
                    return 0;
                }
                let lo = ((x as u32) >> self.arg) as u64;
                let hi = (((x >> 32) as u32) >> self.arg) as u64;
                lo | (hi << 32)
            }
            TAG_LANE_ROT32 => {
                let src_hi = (self.flags & 1) != 0;
                let dst_hi = (self.flags & 2) != 0;
                let sll1 = (self.flags & 4) != 0;
                let mut lane = if src_hi { (x >> 32) as u32 } else { x as u32 };
                lane = lane.rotate_right((self.arg & 31) as u32);
                if sll1 {
                    lane <<= 1;
                }
                if dst_hi { (lane as u64) << 32 } else { lane as u64 }
            }
            _ => unreachable!("validated FlatTerm op_tag"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StepKind {
    /// `dst = C_rest` (`A == 0` or `B == 0`).
    XorLinear,
    /// `dst = (A & B) ^ C_rest`.
    BitAndXor,
    /// Single-row 64-bit carry-chain addition/subtraction (`Sll(1)` on `dst` in `A, B, C`).
    Add64Recur,
    /// Single-row parallel 32-bit carry-chain addition (`Sll32(1)` on `dst` in `A, B, C`).
    Add32Recur,
    /// General bit-serial strictly-upward recurrence (`Sll(s >= 1)` or `Sll32(s >= 1)` on `dst`).
    /// The self terms read `dst & self_mask`: all ones, or the constant of a row `m = dst & K` when
    /// the self terms are those of `m` (a lane-local carry chain, [`mask_rows`]).
    GeneralBitRecur {
        is_32bit: bool,
        self_mask: u64,
        self_a_off: u32,
        self_a_len: u16,
        self_b_off: u32,
        self_b_len: u16,
        self_c_off: u32,
        self_c_len: u16,
    },
}

/// One flat, cache-linear step in a [`CompiledWordWitness`] schedule.
#[derive(Clone, Copy, Debug)]
struct CompiledStep {
    dst: u32,
    kind: StepKind,
    a_off: u32,
    a_len: u16,
    b_off: u32,
    b_len: u16,
    c_off: u32,
    c_len: u16,
    const_a: u64,
    const_b: u64,
    const_c: u64,
}

/// Cache-linear 1-pass compiled witness evaluator for a [`WordSystem`].
#[derive(Clone, Debug)]
pub struct CompiledWordWitness {
    word_count: usize,
    word_vars: usize,
    lane_stride: usize,
    input_words: Vec<u32>,
    steps: Vec<CompiledStep>,
    /// `stage_ends[s]`: the steps solvable once the inputs of stages `0..=s` are known.
    stage_ends: Vec<usize>,
    terms: Vec<FlatTerm>,
    self_terms: Vec<FlatTerm>,
}

fn is_strict_upward_64(op: ShiftOp) -> bool {
    matches!(op, ShiftOp::Sll(s) if s >= 1)
}

fn is_strict_upward_32(op: ShiftOp) -> bool {
    matches!(op, ShiftOp::Sll32(s) if s >= 1)
}

/// The rows [`CompiledWordWitness::compile_staged`] has to look at, in the order a scan of all rows, repeated
/// until it solves none, would come to them. [`classify_row`] depends on which words of its row are known, and
/// solves none with more than two unknown.
struct ReadyRows {
    /// The rows of word `w` are `rows[offs[w]..offs[w + 1]]`, each once.
    offs: Vec<u32>,
    rows: Vec<u32>,
    unknown: Vec<u32>,
    /// Waiting for this pass or for the next one.
    queued: Vec<bool>,
    pass: BinaryHeap<Reverse<u32>>,
    later: Vec<u32>,
}

impl ReadyRows {
    fn new(sys: &WordSystem, defined: &[bool]) -> Self {
        let m = sys.num_rows();
        // The distinct words of a row.
        let words = |row: usize, out: &mut Vec<usize>| {
            out.clear();
            out.extend((0..3).flat_map(|side| sys.row_terms(row, side)).map(|t| t.word_index()));
            out.sort_unstable();
            out.dedup();
        };
        let mut of = Vec::new();
        let mut offs = vec![0u32; sys.word_count + 1];
        let mut unknown = vec![0u32; m];
        for (row, n) in unknown.iter_mut().enumerate() {
            words(row, &mut of);
            of.iter().for_each(|&w| offs[w + 1] += 1);
            *n = of.iter().filter(|&&w| !defined[w]).count() as u32;
        }
        (0..sys.word_count).for_each(|w| offs[w + 1] += offs[w]);
        let (mut at, mut rows) = (offs.clone(), vec![0u32; offs[sys.word_count] as usize]);
        for row in 0..m {
            words(row, &mut of);
            for &w in &of {
                rows[at[w] as usize] = row as u32;
                at[w] += 1;
            }
        }
        let queued: Vec<bool> = unknown.iter().map(|&n| n <= 2).collect();
        let pass = (0..m as u32).filter(|&r| queued[r as usize]).map(Reverse).collect();
        ReadyRows { offs, rows, unknown, queued, pass, later: Vec::new() }
    }

    /// `w` became known when the scan had passed the rows before `from`.
    fn define(&mut self, w: usize, from: usize) {
        for &r in &self.rows[self.offs[w] as usize..self.offs[w + 1] as usize] {
            let row = r as usize;
            self.unknown[row] -= 1;
            if self.unknown[row] <= 2 && !core::mem::replace(&mut self.queued[row], true) {
                if row >= from { self.pass.push(Reverse(r)) } else { self.later.push(r) }
            }
        }
    }

    fn next(&mut self) -> Option<usize> {
        let Reverse(r) = self.pass.pop()?;
        self.queued[r as usize] = false;
        Some(r as usize)
    }

    /// Begin the next pass, if there is anything to look at.
    fn again(&mut self) -> bool {
        self.pass.extend(self.later.drain(..).map(Reverse));
        !self.pass.is_empty()
    }
}

/// Inspect row `row` of `sys` against `defined`. If the row defines exactly one currently
/// undefined word `dst` via a straight-line or bit-serial upward recurrence, returns its
/// `(dst, kind, a_terms, b_terms, c_terms, self_a, self_b, self_c)`.
#[allow(clippy::type_complexity)]
fn classify_row(
    sys: &WordSystem,
    row: usize,
    defined: &[bool],
    masks: &[Option<(usize, u64)>],
) -> Option<(
    usize,
    StepKind,
    Vec<FlatTerm>,
    Vec<FlatTerm>,
    Vec<FlatTerm>,
    Vec<FlatTerm>,
    Vec<FlatTerm>,
    Vec<FlatTerm>,
)> {
    let ta = sys.row_terms(row, 0);
    let tb = sys.row_terms(row, 1);
    let tc = sys.row_terms(row, 2);

    let mut undef: Option<usize> = None;
    let mut second: Option<usize> = None;
    for &t in ta.iter().chain(tb).chain(tc) {
        let w = t.word_index();
        if !defined[w] {
            match (undef, second) {
                (None, _) => undef = Some(w),
                (Some(prev), _) if prev == w => {}
                (Some(_), None) => second = Some(w),
                (Some(_), Some(s)) if s == w => {}
                _ => return None,
            }
        }
    }
    let first = undef?;
    // Two undefined words solve together only when one is the other masked by a constant
    // (`m = dst & K`, [`mask_rows`]): `dst` is then solved bit-serially with `m`'s terms as its
    // self terms over `dst & K`.
    let (dst, alias) = match second {
        None => (first, None),
        Some(other) => match (masks.get(other).copied().flatten(), masks.get(first).copied().flatten()) {
            (Some((c, k)), _) if c == first => (first, Some((other, k))),
            (_, Some((c, k))) if c == other => (other, Some((first, k))),
            _ => return None,
        },
    };
    let alias_word = alias.map(|(m, _)| m);

    // Collect terms touching `dst` vs already-defined words on each side.
    let mut a_ext = Vec::with_capacity(ta.len());
    let mut b_ext = Vec::with_capacity(tb.len());
    let mut c_ext = Vec::with_capacity(tc.len());
    let mut self_a = Vec::new();
    let mut self_b = Vec::new();
    let mut self_c = Vec::new();
    let mut c_id_parity = 0usize;

    let id_packed = ShiftOp::Id.pack();
    let mut dst_self = false;
    for &t in ta {
        if Some(t.word_index()) == alias_word {
            self_a.push(FlatTerm::from_packed(t));
        } else if t.word_index() == dst {
            dst_self = true;
            self_a.push(FlatTerm::from_packed(t));
        } else {
            a_ext.push(FlatTerm::from_packed(t));
        }
    }
    for &t in tb {
        if Some(t.word_index()) == alias_word {
            self_b.push(FlatTerm::from_packed(t));
        } else if t.word_index() == dst {
            dst_self = true;
            self_b.push(FlatTerm::from_packed(t));
        } else {
            b_ext.push(FlatTerm::from_packed(t));
        }
    }
    for &t in tc {
        if Some(t.word_index()) == alias_word {
            if t.op == id_packed {
                return None;
            }
            self_c.push(FlatTerm::from_packed(t));
        } else if t.word_index() == dst {
            if t.op == id_packed {
                c_id_parity ^= 1;
            } else {
                dst_self = true;
                self_c.push(FlatTerm::from_packed(t));
            }
        } else {
            c_ext.push(FlatTerm::from_packed(t));
        }
    }
    // A masked alias may not be mixed with unmasked self terms of `dst`.
    if alias.is_some() && dst_self {
        return None;
    }

    // `dst` MUST appear with odd multiplicity as `ShiftOp::Id` in `C` to solve `dst = ...`.
    if c_id_parity != 1 {
        return None;
    }

    let [ca, cb, _cc] = sys.consts[row];
    if alias.is_none() && self_a.is_empty() && self_b.is_empty() && self_c.is_empty() {
        let a_zero = a_ext.is_empty() && ca == 0;
        let b_zero = b_ext.is_empty() && cb == 0;
        let kind = if a_zero || b_zero {
            a_ext.clear();
            b_ext.clear();
            StepKind::XorLinear
        } else {
            StepKind::BitAndXor
        };
        return Some((dst, kind, a_ext, b_ext, c_ext, self_a, self_b, self_c));
    }

    // Check for single-row 64-bit / 32-bit carry-chain addition recurrence.
    let single_sll1 = |v: &[FlatTerm]| v.len() == 1 && v[0].op_tag == TAG_SLL && v[0].arg == 1;
    let single_sll32_1 = |v: &[FlatTerm]| v.len() == 1 && v[0].op_tag == TAG_SLL32 && v[0].arg == 1;

    if alias.is_none() && single_sll1(&self_a) && single_sll1(&self_b) && single_sll1(&self_c) {
        return Some((dst, StepKind::Add64Recur, a_ext, b_ext, c_ext, Vec::new(), Vec::new(), Vec::new()));
    }
    if alias.is_none() && single_sll32_1(&self_a) && single_sll32_1(&self_b) && single_sll32_1(&self_c) {
        return Some((dst, StepKind::Add32Recur, a_ext, b_ext, c_ext, Vec::new(), Vec::new(), Vec::new()));
    }

    // General strictly-upward shift recurrence (`Sll(s >= 1)` or `Sll32(s >= 1)`).
    let all_up64 = self_a
        .iter()
        .chain(&self_b)
        .chain(&self_c)
        .all(|t| {
            let packed = (t.op_tag as u32) | ((t.arg as u32) << 8) | ((t.flags as u32) << 16);
            ShiftOp::unpack(packed).is_some_and(is_strict_upward_64)
        });
    let all_up32 = self_a
        .iter()
        .chain(&self_b)
        .chain(&self_c)
        .all(|t| {
            let packed = (t.op_tag as u32) | ((t.arg as u32) << 8) | ((t.flags as u32) << 16);
            ShiftOp::unpack(packed).is_some_and(is_strict_upward_32)
        });
    if all_up64 || all_up32 {
        let kind = StepKind::GeneralBitRecur {
            is_32bit: all_up32 && !all_up64,
            self_mask: alias.map_or(u64::MAX, |(_, k)| k),
            self_a_off: 0,
            self_a_len: 0,
            self_b_off: 0,
            self_b_len: 0,
            self_c_off: 0,
            self_c_len: 0,
        };
        return Some((dst, kind, a_ext, b_ext, c_ext, self_a, self_b, self_c));
    }

    None
}

/// For each word `m`, the word `c` and constant `K` of a row `m = c & K` (`A` the word `c`, `B`
/// the constant `K`, `C` the word `m`), if there is one: the lane-local carries of a packed adder
/// (Lean `PanZk.Solana.LatticePack.laneRows`), solved with the carry row that reads them.
fn mask_rows(sys: &WordSystem) -> Vec<Option<(usize, u64)>> {
    let mut out = vec![None; sys.word_count];
    let id_packed = ShiftOp::Id.pack();
    for row in 0..sys.num_rows() {
        let (ta, tb, tc) = (sys.row_terms(row, 0), sys.row_terms(row, 1), sys.row_terms(row, 2));
        let [ca, cb, cc] = sys.consts[row];
        if let ([a], [], [m]) = (ta, tb, tc) {
            let (c, m) = (a.word_index(), m.word_index());
            if a.op == id_packed && tc[0].op == id_packed && ca == 0 && cc == 0 && c != m && out[m].is_none() {
                out[m] = Some((c, cb));
            }
        }
    }
    out
}

impl CompiledWordWitness {
    /// Compile a flat CSR [`WordSystem`] with explicit `input_words` into a cache-linear 1-pass
    /// SIMD witness schedule.
    ///
    /// Every non-input word in `0..sys.word_count` must be uniquely determined by a topological
    /// ordering of the rows of `sys`.
    pub fn compile(sys: &WordSystem, input_words: &[usize]) -> Result<Self, SimdJitError> {
        Self::compile_staged(sys, &[input_words], &[], &[])
    }

    /// Compile with inputs that become known in stages: `stages[s]` are known from stage `s` on
    /// (stage `s > 0` follows whatever produced them, such as an effect of a semantic-VM region).
    /// The schedule solves, in stage `s`, every row solvable from the inputs of stages `0..=s`, so
    /// [`Self::eval_stage`] can run a lane one stage at a time; `needs[s]` must be solved by the
    /// end of stage `s`. The inputs of [`Self::eval_1`] and [`Self::eval_batch`] are the stages'
    /// words in order, and the schedule as a whole is the same topological order `compile` builds.
    /// `zeros` are words no row determines that hold `0` (a field slot's tail words); the
    /// schedule leaves them as the lane buffer has them, zero.
    pub fn compile_staged(
        sys: &WordSystem,
        stages: &[&[usize]],
        needs: &[&[usize]],
        zeros: &[usize],
    ) -> Result<Self, SimdJitError> {
        sys.validate().map_err(|_| SimdJitError::InvalidSystem)?;
        let wc = sys.word_count;
        let mut defined = vec![false; wc];
        for &w in zeros {
            if w >= wc || core::mem::replace(&mut defined[w], true) {
                return Err(SimdJitError::InputOutOfRange { word: w, word_count: wc });
            }
        }
        let input_count: usize = stages.iter().map(|s| s.len()).sum();
        let mut inputs_u32 = Vec::with_capacity(input_count);

        let m = sys.num_rows();
        let masks = mask_rows(sys);
        let mut row_used = vec![false; m];
        let mut ready = ReadyRows::new(sys, &defined);
        let mut steps = Vec::with_capacity(wc.saturating_sub(input_count));
        let mut stage_ends = Vec::with_capacity(stages.len());
        let mut terms = Vec::with_capacity(sys.num_terms());
        let mut self_terms = Vec::new();

        for (stage, stage_inputs) in stages.iter().enumerate() {
            for &w in *stage_inputs {
                if w >= wc {
                    return Err(SimdJitError::InputOutOfRange { word: w, word_count: wc });
                }
                if defined[w] {
                    return Err(SimdJitError::DuplicateInput(w));
                }
                defined[w] = true;
                ready.define(w, 0);
                inputs_u32.push(w as u32);
            }

            // Every row in order, again and again until none can be solved: only rows of which a word became
            // known since they were last looked at can have become solvable.
            loop {
                while let Some(row) = ready.next() {
                    if row_used[row] {
                        continue;
                    }
                    if let Some((dst, mut kind, a_ext, b_ext, c_ext, sa, sb, sc)) =
                        classify_row(sys, row, &defined, &masks)
                    {
                        let a_off = terms.len() as u32;
                        let a_len = u16::try_from(a_ext.len()).map_err(|_| SimdJitError::InvalidSystem)?;
                        terms.extend_from_slice(&a_ext);
                        let b_off = terms.len() as u32;
                        let b_len = u16::try_from(b_ext.len()).map_err(|_| SimdJitError::InvalidSystem)?;
                        terms.extend_from_slice(&b_ext);
                        let c_off = terms.len() as u32;
                        let c_len = u16::try_from(c_ext.len()).map_err(|_| SimdJitError::InvalidSystem)?;
                        terms.extend_from_slice(&c_ext);

                        if let StepKind::GeneralBitRecur {
                            self_a_off,
                            self_a_len,
                            self_b_off,
                            self_b_len,
                            self_c_off,
                            self_c_len,
                            ..
                        } = &mut kind
                        {
                            *self_a_off = self_terms.len() as u32;
                            *self_a_len = u16::try_from(sa.len()).map_err(|_| SimdJitError::InvalidSystem)?;
                            self_terms.extend_from_slice(&sa);
                            *self_b_off = self_terms.len() as u32;
                            *self_b_len = u16::try_from(sb.len()).map_err(|_| SimdJitError::InvalidSystem)?;
                            self_terms.extend_from_slice(&sb);
                            *self_c_off = self_terms.len() as u32;
                            *self_c_len = u16::try_from(sc.len()).map_err(|_| SimdJitError::InvalidSystem)?;
                            self_terms.extend_from_slice(&sc);
                        }

                        let [const_a, const_b, const_c] = sys.consts[row];
                        steps.push(CompiledStep {
                            dst: dst as u32,
                            kind,
                            a_off,
                            a_len,
                            b_off,
                            b_len,
                            c_off,
                            c_len,
                            const_a,
                            const_b,
                            const_c,
                        });
                        defined[dst] = true;
                        ready.define(dst, row + 1);
                        row_used[row] = true;
                    }
                }
                if !ready.again() {
                    break;
                }
            }
            stage_ends.push(steps.len());
            if let Some(&need) = needs.get(stage) {
                if let Some(&word) = need.iter().find(|&&w| w >= wc || !defined[w]) {
                    return Err(SimdJitError::UnsolvedAtStage { stage, word });
                }
            }
        }

        let remaining_words = defined.iter().filter(|&&d| !d).count();
        if remaining_words != 0 {
            return Err(SimdJitError::UnresolvableWords { remaining_words });
        }

        let word_vars = sys.transparent_word_vars();
        let lane_stride = 1usize << word_vars;
        Ok(Self {
            word_count: wc,
            word_vars,
            lane_stride,
            input_words: inputs_u32,
            steps,
            stage_ends,
            terms,
            self_terms,
        })
    }

    /// Compile a [`WordSystem`] by inferring its input words automatically: any word in
    /// `0..sys.word_count` that is never the highest-index `ShiftOp::Id` destination of any row
    /// is treated as an input word (in ascending index order).
    pub fn compile_auto(sys: &WordSystem) -> Result<Self, SimdJitError> {
        sys.validate().map_err(|_| SimdJitError::InvalidSystem)?;
        let wc = sys.word_count;
        let mut is_written = vec![false; wc];
        let id_packed = ShiftOp::Id.pack();
        for i in 0..sys.num_rows() {
            let ta = sys.row_terms(i, 0);
            let tb = sys.row_terms(i, 1);
            let tc = sys.row_terms(i, 2);
            let mut max_c_id: Option<usize> = None;
            for &t in tc {
                if t.op == id_packed {
                    let w = t.word_index();
                    max_c_id = Some(max_c_id.map_or(w, |p| p.max(w)));
                }
            }
            if let Some(dst) = max_c_id {
                let all_le_or_up = ta
                    .iter()
                    .chain(tb)
                    .chain(tc)
                    .all(|&t| t.word_index() <= dst);
                if all_le_or_up {
                    is_written[dst] = true;
                }
            }
        }
        let inputs: Vec<usize> = (0..wc).filter(|&w| !is_written[w]).collect();
        Self::compile(sys, &inputs)
    }

    #[inline]
    pub fn word_count(&self) -> usize {
        self.word_count
    }

    #[inline]
    pub fn word_vars(&self) -> usize {
        self.word_vars
    }

    #[inline]
    pub fn lane_stride(&self) -> usize {
        self.lane_stride
    }

    #[inline]
    pub fn input_words(&self) -> &[u32] {
        &self.input_words
    }

    #[inline]
    pub fn num_steps(&self) -> usize {
        self.steps.len()
    }

    /// Unique solution of d = g XOR (p AND (d << 1)). Squaring the
    /// affine map doubles its shift. At 64 bits it is constant. See
    /// PanZk.Native.Feedback for the fixed-point and row identities.
    #[inline(always)]
    fn feedback64(mut g: u64, mut p: u64) -> u64 {
        for shift in [1, 2, 4, 8, 16, 32] {
            g ^= p & (g << shift);
            p &= p << shift;
        }
        g
    }

    /// Solve a single-lane 64-bit `Add64Recur` step using the exact carry-chain identity.
    #[inline(always)]
    fn solve_add64_scalar(a: u64, b: u64, c: u64) -> u64 {
        let p = c ^ a ^ b;
        let x = b >> 1;
        let y = a >> 1;
        let diff = p ^ x ^ y;
        if (a & 1) == 0 && (b & 1) == 0 && (diff & 0x7FFF_FFFF_FFFF_FFFE) == 0 {
            let cin = diff & 1;
            let top = p & (1u64 << 63);
            x.wrapping_add(y).wrapping_add(cin) ^ top
        } else {
            Self::feedback64((a & b) ^ c, a ^ b)
        }
    }

    /// Solve a single-lane parallel 32-bit `Add32Recur` step using the exact carry-chain identity.
    #[inline(always)]
    fn solve_add32_scalar(a: u64, b: u64, c: u64) -> u64 {
        let p = c ^ a ^ b;
        let x = ((b as u32) >> 1) as u64 | ((((b >> 32) as u32) >> 1) as u64) << 32;
        let y = ((a as u32) >> 1) as u64 | ((((a >> 32) as u32) >> 1) as u64) << 32;
        let diff = p ^ x ^ y;
        const MASK_MID32: u64 = 0x7FFF_FFFE_7FFF_FFFE;
        const MASK_LOW32: u64 = 0x0000_0001_0000_0001;
        if ((a | b) & MASK_LOW32) == 0 && (diff & MASK_MID32) == 0 {
            let cin_lo = (diff & 1) as u32;
            let cin_hi = ((diff >> 32) & 1) as u32;
            let top_lo = (p as u32) & 0x8000_0000;
            let top_hi = ((p >> 32) as u32) & 0x8000_0000;
            let lo = (x as u32).wrapping_add(y as u32).wrapping_add(cin_lo) ^ top_lo;
            let hi = ((x >> 32) as u32).wrapping_add((y >> 32) as u32).wrapping_add(cin_hi) ^ top_hi;
            (lo as u64) | ((hi as u64) << 32)
        } else {
            let mut d = 0u64;
            for bit in 0..32u32 {
                let sh = (((d as u32) << 1) as u64) | ((((d >> 32) as u32) << 1) as u64) << 32;
                let v = ((a ^ sh) & (b ^ sh)) ^ c ^ sh;
                let mask = (1u64 << bit) | (1u64 << (bit + 32));
                d |= v & mask;
            }
            d
        }
    }

    #[inline(always)]
    fn solve_general_bit_recur_scalar(
        &self,
        a_ext: u64,
        b_ext: u64,
        c_ext: u64,
        is_32bit: bool,
        self_mask: u64,
        sa: &[FlatTerm],
        sb: &[FlatTerm],
        sc: &[FlatTerm],
    ) -> u64 {
        // The common comparison row has a single shifted self-term in
        // one operand and in C. Never propagate across packed 32-bit lanes.
        let shift_one = |xs: &[FlatTerm]| matches!(xs, [t] if t.op_tag == TAG_SLL && t.arg == 1);
        if !is_32bit && self_mask == u64::MAX && shift_one(sc) {
            if sa.is_empty() && shift_one(sb) {
                return Self::feedback64((a_ext & b_ext) ^ c_ext, !a_ext);
            }
            if sb.is_empty() && shift_one(sa) {
                return Self::feedback64((a_ext & b_ext) ^ c_ext, !b_ext);
            }
        }
        let mut d = 0u64;
        if is_32bit {
            for bit in 0..32u32 {
                let mut va = a_ext;
                for &t in sa {
                    va ^= t.apply_scalar(d & self_mask);
                }
                let mut vb = b_ext;
                for &t in sb {
                    vb ^= t.apply_scalar(d & self_mask);
                }
                let mut vc = c_ext;
                for &t in sc {
                    vc ^= t.apply_scalar(d & self_mask);
                }
                let v = (va & vb) ^ vc;
                let mask = (1u64 << bit) | (1u64 << (bit + 32));
                d |= v & mask;
            }
        } else {
            for bit in 0..64u32 {
                let mut va = a_ext;
                for &t in sa {
                    va ^= t.apply_scalar(d & self_mask);
                }
                let mut vb = b_ext;
                for &t in sb {
                    vb ^= t.apply_scalar(d & self_mask);
                }
                let mut vc = c_ext;
                for &t in sc {
                    vc ^= t.apply_scalar(d & self_mask);
                }
                let v = (va & vb) ^ vc;
                d |= v & (1u64 << bit);
            }
        }
        d
    }

    /// Evaluate a single witness lane in 1 cache-linear pass directly into `out_words[..word_count]`.
    pub fn eval_1(&self, inputs: &[u64], out_words: &mut [u64]) {
        assert_eq!(inputs.len(), self.input_words.len(), "input count mismatch");
        assert!(out_words.len() >= self.word_count, "output buffer shorter than word_count");
        for (&w_idx, &val) in self.input_words.iter().zip(inputs) {
            out_words[w_idx as usize] = val;
        }
        self.eval_steps(&self.steps, out_words);
    }

    /// The number of stages of a [`Self::compile_staged`] schedule.
    pub fn num_stages(&self) -> usize {
        self.stage_ends.len()
    }

    /// Stable-partition each stage by the transitive dependencies of its
    /// observable words. Each word is defined once. A needed step therefore
    /// depends only on inputs and other needed steps, and can move ahead of
    /// skipped steps within its stage. Both subsequences retain their order.
    /// The complete schedule still materializes every proof witness word.
    pub(crate) fn execution_prefixes(&mut self, roots: impl Iterator<Item = usize>) -> Vec<usize> {
        let mut needed = vec![false; self.word_count];
        for i in roots {
            needed[i] = true;
        }
        for step in self.steps.iter().rev() {
            if needed[step.dst as usize] {
                // Recurrence self-terms refer only to dst.
                for (at, n) in [(step.a_off, step.a_len), (step.b_off, step.b_len), (step.c_off, step.c_len)] {
                    for term in &self.terms[at as usize..at as usize + n as usize] {
                        needed[term.word_idx as usize] = true;
                    }
                }
            }
        }
        let mut deferred = Vec::new();
        let mut start = 0;
        self.stage_ends.iter().map(|&end| {
            let mut dst = start;
            for i in start..end {
                let step = self.steps[i];
                if needed[step.dst as usize] {
                    self.steps[dst] = step;
                    dst += 1;
                } else {
                    deferred.push(step);
                }
            }
            self.steps[dst..end].copy_from_slice(&deferred);
            deferred.clear();
            start = end;
            dst
        }).collect()
    }

    #[cfg(test)]
    pub(crate) fn prefix_step_count(&self, ends: &[usize]) -> usize {
        ends.iter().zip(core::iter::once(&0).chain(&self.stage_ends)).map(|(end, start)| end - start).sum()
    }

    pub(crate) fn eval_prefix(&self, stage: usize, end: usize, words: &mut [u64]) {
        let start = if stage == 0 { 0 } else { self.stage_ends[stage - 1] };
        debug_assert!(end <= self.stage_ends[stage]);
        self.eval_steps(&self.steps[start..end], words);
    }

    /// Run stage `stage` of the schedule on one lane: the steps solvable once the inputs of stages
    /// `0..=stage` are in `out_words` (the caller writes each stage's inputs before running it).
    pub fn eval_stage(&self, stage: usize, out_words: &mut [u64]) {
        assert!(out_words.len() >= self.word_count, "output buffer shorter than word_count");
        self.eval_prefix(stage, self.stage_ends[stage], out_words);
    }

    fn eval_steps(&self, steps: &[CompiledStep], out_words: &mut [u64]) {
        let terms = &self.terms;
        for step in steps {
            let mut vc = step.const_c;
            let c_slice = &terms[step.c_off as usize..step.c_off as usize + step.c_len as usize];
            for &t in c_slice {
                vc ^= t.apply_scalar(out_words[t.word_idx as usize]);
            }
            let val = match step.kind {
                StepKind::XorLinear => vc,
                StepKind::BitAndXor => {
                    let mut va = step.const_a;
                    for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                        va ^= t.apply_scalar(out_words[t.word_idx as usize]);
                    }
                    let mut vb = step.const_b;
                    for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                        vb ^= t.apply_scalar(out_words[t.word_idx as usize]);
                    }
                    (va & vb) ^ vc
                }
                StepKind::Add64Recur => {
                    let mut va = step.const_a;
                    for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                        va ^= t.apply_scalar(out_words[t.word_idx as usize]);
                    }
                    let mut vb = step.const_b;
                    for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                        vb ^= t.apply_scalar(out_words[t.word_idx as usize]);
                    }
                    Self::solve_add64_scalar(va, vb, vc)
                }
                StepKind::Add32Recur => {
                    let mut va = step.const_a;
                    for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                        va ^= t.apply_scalar(out_words[t.word_idx as usize]);
                    }
                    let mut vb = step.const_b;
                    for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                        vb ^= t.apply_scalar(out_words[t.word_idx as usize]);
                    }
                    Self::solve_add32_scalar(va, vb, vc)
                }
                StepKind::GeneralBitRecur {
                    is_32bit,
                    self_mask,
                    self_a_off,
                    self_a_len,
                    self_b_off,
                    self_b_len,
                    self_c_off,
                    self_c_len,
                } => {
                    let mut va = step.const_a;
                    for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                        va ^= t.apply_scalar(out_words[t.word_idx as usize]);
                    }
                    let mut vb = step.const_b;
                    for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                        vb ^= t.apply_scalar(out_words[t.word_idx as usize]);
                    }
                    let sa = &self.self_terms[self_a_off as usize..self_a_off as usize + self_a_len as usize];
                    let sb = &self.self_terms[self_b_off as usize..self_b_off as usize + self_b_len as usize];
                    let sc = &self.self_terms[self_c_off as usize..self_c_off as usize + self_c_len as usize];
                    self.solve_general_bit_recur_scalar(va, vb, vc, is_32bit, self_mask, sa, sb, sc)
                }
            };
            out_words[step.dst as usize] = val;
        }
    }

    /// Convenience wrapper around [`Self::eval_1`] returning an owned `Vec<u64>`.
    pub fn eval_1_vec(&self, inputs: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; self.word_count];
        self.eval_1(inputs, &mut out);
        out
    }

    /// Evaluate a batch of witness lanes directly into a [`dsig_slab::word_ops::SimdWordAndCo`]
    /// segment word buffer (`out_segment_words.len() >= inputs_by_lane.len() * lane_stride`).
    ///
    /// Lane `l` is written to `out_segment_words[l * lane_stride .. l * lane_stride + word_count]`,
    /// with padding words `word_count..lane_stride` zeroed. Uses explicit AVX2 4x64-bit on
    /// `x86_64`, ARM64 2x64-bit on `aarch64`, and a portable 4-lane SoA fallback elsewhere.
    /// The lanes are independent: runs of whole 4-lane groups go to the worker pool.
    pub fn eval_batch(&self, inputs_by_lane: &[&[u64]], out_segment_words: &mut [u64]) {
        let num_lanes = inputs_by_lane.len();
        let stride = self.lane_stride;
        assert!(
            out_segment_words.len() >= num_lanes.wrapping_mul(stride),
            "out_segment_words shorter than num_lanes * lane_stride"
        );
        if num_lanes == 0 {
            return;
        }
        // At least 64 lanes per task.
        dsig_field::par::for_each_aligned_chunk_mut(&mut out_segment_words[..num_lanes * stride], 4 * stride, 16, |off, out| {
            let l0 = off / stride;
            self.eval_batch_on_thread(&inputs_by_lane[l0..l0 + out.len() / stride], out);
        });
    }

    /// [`Self::eval_batch`] on the calling thread alone.
    fn eval_batch_on_thread(&self, inputs_by_lane: &[&[u64]], out_segment_words: &mut [u64]) {
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx2") {
                // SAFETY: AVX2 support verified at runtime via `is_x86_feature_detected!`.
                unsafe {
                    self.eval_batch_avx2(inputs_by_lane, out_segment_words);
                }
                return;
            }
        }
        #[cfg(target_arch = "aarch64")]
        {
            self.eval_batch_aarch64(inputs_by_lane, out_segment_words);
            return;
        }
        #[allow(unreachable_code)]
        self.eval_batch_portable(inputs_by_lane, out_segment_words);
    }

    /// Portable 4-lane SoA batch evaluator (also exposed for differential verification against
    /// native SIMD backends).
    pub fn eval_batch_portable(&self, inputs_by_lane: &[&[u64]], out_segment_words: &mut [u64]) {
        let num_lanes = inputs_by_lane.len();
        let wc = self.word_count;
        let stride = self.lane_stride;
        assert!(out_segment_words.len() >= num_lanes.wrapping_mul(stride));

        let mut tile = vec![[0u64; 4]; wc];
        let mut l0 = 0usize;
        while l0 + 4 <= num_lanes {
            for k in 0..4 {
                assert_eq!(inputs_by_lane[l0 + k].len(), self.input_words.len());
            }
            for (pos, &w_idx) in self.input_words.iter().enumerate() {
                tile[w_idx as usize] = [
                    inputs_by_lane[l0][pos],
                    inputs_by_lane[l0 + 1][pos],
                    inputs_by_lane[l0 + 2][pos],
                    inputs_by_lane[l0 + 3][pos],
                ];
            }
            let terms = &self.terms;
            for step in &self.steps {
                let mut vc = [step.const_c; 4];
                for &t in &terms[step.c_off as usize..step.c_off as usize + step.c_len as usize] {
                    let src = tile[t.word_idx as usize];
                    vc[0] ^= t.apply_scalar(src[0]);
                    vc[1] ^= t.apply_scalar(src[1]);
                    vc[2] ^= t.apply_scalar(src[2]);
                    vc[3] ^= t.apply_scalar(src[3]);
                }
                let res = match step.kind {
                    StepKind::XorLinear => vc,
                    StepKind::BitAndXor => {
                        let mut va = [step.const_a; 4];
                        for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                            let src = tile[t.word_idx as usize];
                            va[0] ^= t.apply_scalar(src[0]);
                            va[1] ^= t.apply_scalar(src[1]);
                            va[2] ^= t.apply_scalar(src[2]);
                            va[3] ^= t.apply_scalar(src[3]);
                        }
                        let mut vb = [step.const_b; 4];
                        for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                            let src = tile[t.word_idx as usize];
                            vb[0] ^= t.apply_scalar(src[0]);
                            vb[1] ^= t.apply_scalar(src[1]);
                            vb[2] ^= t.apply_scalar(src[2]);
                            vb[3] ^= t.apply_scalar(src[3]);
                        }
                        [
                            (va[0] & vb[0]) ^ vc[0],
                            (va[1] & vb[1]) ^ vc[1],
                            (va[2] & vb[2]) ^ vc[2],
                            (va[3] & vb[3]) ^ vc[3],
                        ]
                    }
                    StepKind::Add64Recur => {
                        let mut va = [step.const_a; 4];
                        for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                            let src = tile[t.word_idx as usize];
                            for lane in 0..4 {
                                va[lane] ^= t.apply_scalar(src[lane]);
                            }
                        }
                        let mut vb = [step.const_b; 4];
                        for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                            let src = tile[t.word_idx as usize];
                            for lane in 0..4 {
                                vb[lane] ^= t.apply_scalar(src[lane]);
                            }
                        }
                        [
                            Self::solve_add64_scalar(va[0], vb[0], vc[0]),
                            Self::solve_add64_scalar(va[1], vb[1], vc[1]),
                            Self::solve_add64_scalar(va[2], vb[2], vc[2]),
                            Self::solve_add64_scalar(va[3], vb[3], vc[3]),
                        ]
                    }
                    StepKind::Add32Recur => {
                        let mut va = [step.const_a; 4];
                        for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                            let src = tile[t.word_idx as usize];
                            for lane in 0..4 {
                                va[lane] ^= t.apply_scalar(src[lane]);
                            }
                        }
                        let mut vb = [step.const_b; 4];
                        for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                            let src = tile[t.word_idx as usize];
                            for lane in 0..4 {
                                vb[lane] ^= t.apply_scalar(src[lane]);
                            }
                        }
                        [
                            Self::solve_add32_scalar(va[0], vb[0], vc[0]),
                            Self::solve_add32_scalar(va[1], vb[1], vc[1]),
                            Self::solve_add32_scalar(va[2], vb[2], vc[2]),
                            Self::solve_add32_scalar(va[3], vb[3], vc[3]),
                        ]
                    }
                    StepKind::GeneralBitRecur {
                        is_32bit,
                        self_mask,
                        self_a_off,
                        self_a_len,
                        self_b_off,
                        self_b_len,
                        self_c_off,
                        self_c_len,
                    } => {
                        let mut va = [step.const_a; 4];
                        for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                            let src = tile[t.word_idx as usize];
                            for lane in 0..4 {
                                va[lane] ^= t.apply_scalar(src[lane]);
                            }
                        }
                        let mut vb = [step.const_b; 4];
                        for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                            let src = tile[t.word_idx as usize];
                            for lane in 0..4 {
                                vb[lane] ^= t.apply_scalar(src[lane]);
                            }
                        }
                        let sa = &self.self_terms[self_a_off as usize..self_a_off as usize + self_a_len as usize];
                        let sb = &self.self_terms[self_b_off as usize..self_b_off as usize + self_b_len as usize];
                        let sc = &self.self_terms[self_c_off as usize..self_c_off as usize + self_c_len as usize];
                        [
                            self.solve_general_bit_recur_scalar(va[0], vb[0], vc[0], is_32bit, self_mask, sa, sb, sc),
                            self.solve_general_bit_recur_scalar(va[1], vb[1], vc[1], is_32bit, self_mask, sa, sb, sc),
                            self.solve_general_bit_recur_scalar(va[2], vb[2], vc[2], is_32bit, self_mask, sa, sb, sc),
                            self.solve_general_bit_recur_scalar(va[3], vb[3], vc[3], is_32bit, self_mask, sa, sb, sc),
                        ]
                    }
                };
                tile[step.dst as usize] = res;
            }
            for k in 0..4 {
                let dst_base = (l0 + k).wrapping_mul(stride);
                let lane_slice = &mut out_segment_words[dst_base..dst_base + stride];
                for (w, row) in tile.iter().enumerate() {
                    lane_slice[w] = row[k];
                }
                lane_slice[wc..stride].fill(0);
            }
            l0 += 4;
        }
        while l0 < num_lanes {
            let dst_base = l0.wrapping_mul(stride);
            let lane_slice = &mut out_segment_words[dst_base..dst_base + stride];
            self.eval_1(inputs_by_lane[l0], lane_slice);
            lane_slice[wc..stride].fill(0);
            l0 += 1;
        }
    }

    /// Explicit AVX2 4x64-bit SIMD 1-pass batch evaluator (`x86_64`).
    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    unsafe fn eval_batch_avx2(&self, inputs_by_lane: &[&[u64]], out_segment_words: &mut [u64]) {
        use core::arch::x86_64::*;

        #[inline]
        #[target_feature(enable = "avx2")]
        fn apply_avx2(t: FlatTerm, v: __m256i) -> __m256i {
            match t.op_tag {
                TAG_ID => v,
                TAG_SLL => {
                    if t.arg >= 64 {
                        _mm256_setzero_si256()
                    } else {
                        _mm256_sll_epi64(v, _mm_cvtsi32_si128(t.arg as i32))
                    }
                }
                TAG_SRL => {
                    if t.arg >= 64 {
                        _mm256_setzero_si256()
                    } else {
                        _mm256_srl_epi64(v, _mm_cvtsi32_si128(t.arg as i32))
                    }
                }
                TAG_SAR => {
                    let s = t.arg.min(63) as i32;
                    if s == 0 {
                        v
                    } else {
                        let shifted = _mm256_srl_epi64(v, _mm_cvtsi32_si128(s));
                        let sign_bit = _mm256_srl_epi64(v, _mm_cvtsi32_si128(63));
                        let sign_mask = _mm256_sub_epi64(_mm256_setzero_si256(), sign_bit);
                        let fill = _mm256_sll_epi64(sign_mask, _mm_cvtsi32_si128(64 - s));
                        _mm256_or_si256(shifted, fill)
                    }
                }
                TAG_ROTR32 => {
                    let r = (t.arg & 31) as i32;
                    if r == 0 {
                        v
                    } else {
                        let lo = _mm256_srl_epi32(v, _mm_cvtsi32_si128(r));
                        let hi = _mm256_sll_epi32(v, _mm_cvtsi32_si128(32 - r));
                        _mm256_or_si256(lo, hi)
                    }
                }
                TAG_ROTR64 => {
                    let r = (t.arg & 63) as i32;
                    if r == 0 {
                        v
                    } else {
                        let lo = _mm256_srl_epi64(v, _mm_cvtsi32_si128(r));
                        let hi = _mm256_sll_epi64(v, _mm_cvtsi32_si128(64 - r));
                        _mm256_or_si256(lo, hi)
                    }
                }
                TAG_SLL32 => {
                    if t.arg >= 32 {
                        _mm256_setzero_si256()
                    } else {
                        _mm256_sll_epi32(v, _mm_cvtsi32_si128(t.arg as i32))
                    }
                }
                TAG_SRL32 => {
                    if t.arg >= 32 {
                        _mm256_setzero_si256()
                    } else {
                        _mm256_srl_epi32(v, _mm_cvtsi32_si128(t.arg as i32))
                    }
                }
                TAG_LANE_ROT32 => {
                    let src_hi = (t.flags & 1) != 0;
                    let dst_hi = (t.flags & 2) != 0;
                    let sll1 = (t.flags & 4) != 0;
                    // Isolate selected 32-bit half into the low 32 bits of each 64-bit lane.
                    let mask_lo32 = _mm256_set1_epi64x(0x0000_0000_FFFF_FFFFu64 as i64);
                    let mut lane = if src_hi {
                        _mm256_srl_epi64(v, _mm_cvtsi32_si128(32))
                    } else {
                        _mm256_and_si256(v, mask_lo32)
                    };
                    let r = (t.arg & 31) as i32;
                    if r != 0 {
                        let rlo = _mm256_srl_epi32(lane, _mm_cvtsi32_si128(r));
                        let rhi = _mm256_sll_epi32(lane, _mm_cvtsi32_si128(32 - r));
                        lane = _mm256_or_si256(rlo, rhi);
                    }
                    if sll1 {
                        lane = _mm256_sll_epi32(lane, _mm_cvtsi32_si128(1));
                    }
                    if dst_hi {
                        _mm256_sll_epi64(lane, _mm_cvtsi32_si128(32))
                    } else {
                        lane
                    }
                }
                _ => unreachable!("validated FlatTerm op_tag"),
            }
        }

        unsafe {
        let num_lanes = inputs_by_lane.len();
        let wc = self.word_count;
        let stride = self.lane_stride;
        let mut tile = vec![_mm256_setzero_si256(); wc];

        let mask_mid64 = _mm256_set1_epi64x(0x7FFF_FFFF_FFFF_FFFEu64 as i64);
        let mask_low64 = _mm256_set1_epi64x(1);
        let mask_top64 = _mm256_set1_epi64x((1u64 << 63) as i64);
        let mask_mid32 = _mm256_set1_epi64x(0x7FFF_FFFE_7FFF_FFFEu64 as i64);
        let mask_low32 = _mm256_set1_epi64x(0x0000_0001_0000_0001u64 as i64);
        let mask_top32 = _mm256_set1_epi64x(0x8000_0000_8000_0000u64 as i64);

        let mut l0 = 0usize;
        while l0 + 4 <= num_lanes {
            for k in 0..4 {
                assert_eq!(inputs_by_lane[l0 + k].len(), self.input_words.len());
            }
            for (pos, &w_idx) in self.input_words.iter().enumerate() {
                tile[w_idx as usize] = _mm256_set_epi64x(
                    inputs_by_lane[l0 + 3][pos] as i64,
                    inputs_by_lane[l0 + 2][pos] as i64,
                    inputs_by_lane[l0 + 1][pos] as i64,
                    inputs_by_lane[l0][pos] as i64,
                );
            }
            let terms = &self.terms;
            for step in &self.steps {
                let mut vc = _mm256_set1_epi64x(step.const_c as i64);
                for &t in &terms[step.c_off as usize..step.c_off as usize + step.c_len as usize] {
                    vc = _mm256_xor_si256(vc, apply_avx2(t, tile[t.word_idx as usize]));
                }
                let res = match step.kind {
                    StepKind::XorLinear => vc,
                    StepKind::BitAndXor => {
                        let mut va = _mm256_set1_epi64x(step.const_a as i64);
                        for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                            va = _mm256_xor_si256(va, apply_avx2(t, tile[t.word_idx as usize]));
                        }
                        let mut vb = _mm256_set1_epi64x(step.const_b as i64);
                        for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                            vb = _mm256_xor_si256(vb, apply_avx2(t, tile[t.word_idx as usize]));
                        }
                        _mm256_xor_si256(_mm256_and_si256(va, vb), vc)
                    }
                    StepKind::Add64Recur => {
                        let mut va = _mm256_set1_epi64x(step.const_a as i64);
                        for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                            va = _mm256_xor_si256(va, apply_avx2(t, tile[t.word_idx as usize]));
                        }
                        let mut vb = _mm256_set1_epi64x(step.const_b as i64);
                        for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                            vb = _mm256_xor_si256(vb, apply_avx2(t, tile[t.word_idx as usize]));
                        }
                        let p = _mm256_xor_si256(_mm256_xor_si256(vc, va), vb);
                        let x = _mm256_srli_epi64(vb, 1);
                        let y = _mm256_srli_epi64(va, 1);
                        let diff = _mm256_xor_si256(_mm256_xor_si256(p, x), y);
                        let bad = _mm256_or_si256(
                            _mm256_and_si256(_mm256_or_si256(va, vb), mask_low64),
                            _mm256_and_si256(diff, mask_mid64),
                        );
                        if _mm256_testz_si256(bad, bad) != 0 {
                            let cin = _mm256_and_si256(diff, mask_low64);
                            let top = _mm256_and_si256(p, mask_top64);
                            let sum = _mm256_add_epi64(_mm256_add_epi64(x, y), cin);
                            _mm256_xor_si256(sum, top)
                        } else {
                            let mut a_arr = [0u64; 4];
                            let mut b_arr = [0u64; 4];
                            let mut c_arr = [0u64; 4];
                            _mm256_storeu_si256(a_arr.as_mut_ptr() as *mut __m256i, va);
                            _mm256_storeu_si256(b_arr.as_mut_ptr() as *mut __m256i, vb);
                            _mm256_storeu_si256(c_arr.as_mut_ptr() as *mut __m256i, vc);
                            let out = [
                                Self::solve_add64_scalar(a_arr[0], b_arr[0], c_arr[0]),
                                Self::solve_add64_scalar(a_arr[1], b_arr[1], c_arr[1]),
                                Self::solve_add64_scalar(a_arr[2], b_arr[2], c_arr[2]),
                                Self::solve_add64_scalar(a_arr[3], b_arr[3], c_arr[3]),
                            ];
                            _mm256_loadu_si256(out.as_ptr() as *const __m256i)
                        }
                    }
                    StepKind::Add32Recur => {
                        let mut va = _mm256_set1_epi64x(step.const_a as i64);
                        for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                            va = _mm256_xor_si256(va, apply_avx2(t, tile[t.word_idx as usize]));
                        }
                        let mut vb = _mm256_set1_epi64x(step.const_b as i64);
                        for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                            vb = _mm256_xor_si256(vb, apply_avx2(t, tile[t.word_idx as usize]));
                        }
                        let p = _mm256_xor_si256(_mm256_xor_si256(vc, va), vb);
                        let x = _mm256_srli_epi32(vb, 1);
                        let y = _mm256_srli_epi32(va, 1);
                        let diff = _mm256_xor_si256(_mm256_xor_si256(p, x), y);
                        let bad = _mm256_or_si256(
                            _mm256_and_si256(_mm256_or_si256(va, vb), mask_low32),
                            _mm256_and_si256(diff, mask_mid32),
                        );
                        if _mm256_testz_si256(bad, bad) != 0 {
                            let cin = _mm256_and_si256(diff, mask_low32);
                            let top = _mm256_and_si256(p, mask_top32);
                            let sum = _mm256_add_epi32(_mm256_add_epi32(x, y), cin);
                            _mm256_xor_si256(sum, top)
                        } else {
                            let mut a_arr = [0u64; 4];
                            let mut b_arr = [0u64; 4];
                            let mut c_arr = [0u64; 4];
                            _mm256_storeu_si256(a_arr.as_mut_ptr() as *mut __m256i, va);
                            _mm256_storeu_si256(b_arr.as_mut_ptr() as *mut __m256i, vb);
                            _mm256_storeu_si256(c_arr.as_mut_ptr() as *mut __m256i, vc);
                            let out = [
                                Self::solve_add32_scalar(a_arr[0], b_arr[0], c_arr[0]),
                                Self::solve_add32_scalar(a_arr[1], b_arr[1], c_arr[1]),
                                Self::solve_add32_scalar(a_arr[2], b_arr[2], c_arr[2]),
                                Self::solve_add32_scalar(a_arr[3], b_arr[3], c_arr[3]),
                            ];
                            _mm256_loadu_si256(out.as_ptr() as *const __m256i)
                        }
                    }
                    StepKind::GeneralBitRecur {
                        is_32bit,
                        self_mask,
                        self_a_off,
                        self_a_len,
                        self_b_off,
                        self_b_len,
                        self_c_off,
                        self_c_len,
                    } => {
                        let mut va = _mm256_set1_epi64x(step.const_a as i64);
                        for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                            va = _mm256_xor_si256(va, apply_avx2(t, tile[t.word_idx as usize]));
                        }
                        let mut vb = _mm256_set1_epi64x(step.const_b as i64);
                        for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                            vb = _mm256_xor_si256(vb, apply_avx2(t, tile[t.word_idx as usize]));
                        }
                        let mut a_arr = [0u64; 4];
                        let mut b_arr = [0u64; 4];
                        let mut c_arr = [0u64; 4];
                        _mm256_storeu_si256(a_arr.as_mut_ptr() as *mut __m256i, va);
                        _mm256_storeu_si256(b_arr.as_mut_ptr() as *mut __m256i, vb);
                        _mm256_storeu_si256(c_arr.as_mut_ptr() as *mut __m256i, vc);
                        let sa = &self.self_terms[self_a_off as usize..self_a_off as usize + self_a_len as usize];
                        let sb = &self.self_terms[self_b_off as usize..self_b_off as usize + self_b_len as usize];
                        let sc = &self.self_terms[self_c_off as usize..self_c_off as usize + self_c_len as usize];
                        let out = [
                            self.solve_general_bit_recur_scalar(a_arr[0], b_arr[0], c_arr[0], is_32bit, self_mask, sa, sb, sc),
                            self.solve_general_bit_recur_scalar(a_arr[1], b_arr[1], c_arr[1], is_32bit, self_mask, sa, sb, sc),
                            self.solve_general_bit_recur_scalar(a_arr[2], b_arr[2], c_arr[2], is_32bit, self_mask, sa, sb, sc),
                            self.solve_general_bit_recur_scalar(a_arr[3], b_arr[3], c_arr[3], is_32bit, self_mask, sa, sb, sc),
                        ];
                        _mm256_loadu_si256(out.as_ptr() as *const __m256i)
                    }
                };
                tile[step.dst as usize] = res;
            }
            // Scatter 4-lane vector tile into `SimdWordAndCo` lane-major layout.
            let mut lanes = [0u64; 4];
            let base0 = l0.wrapping_mul(stride);
            let base1 = (l0 + 1).wrapping_mul(stride);
            let base2 = (l0 + 2).wrapping_mul(stride);
            let base3 = (l0 + 3).wrapping_mul(stride);
            for (w, &vec_w) in tile.iter().enumerate() {
                _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, vec_w);
                out_segment_words[base0 + w] = lanes[0];
                out_segment_words[base1 + w] = lanes[1];
                out_segment_words[base2 + w] = lanes[2];
                out_segment_words[base3 + w] = lanes[3];
            }
            if wc < stride {
                out_segment_words[base0 + wc..base0 + stride].fill(0);
                out_segment_words[base1 + wc..base1 + stride].fill(0);
                out_segment_words[base2 + wc..base2 + stride].fill(0);
                out_segment_words[base3 + wc..base3 + stride].fill(0);
            }
            l0 += 4;
        }
        while l0 < num_lanes {
            let dst_base = l0.wrapping_mul(stride);
            let lane_slice = &mut out_segment_words[dst_base..dst_base + stride];
            self.eval_1(inputs_by_lane[l0], lane_slice);
            lane_slice[wc..stride].fill(0);
            l0 += 1;
        }
        }
    }

    /// Explicit ARM64 2x64-bit SIMD 1-pass batch evaluator (`aarch64`).
    #[cfg(target_arch = "aarch64")]
    fn eval_batch_aarch64(&self, inputs_by_lane: &[&[u64]], out_segment_words: &mut [u64]) {
        use core::arch::aarch64::*;

        #[inline(always)]
        #[allow(unused_unsafe)]
        unsafe fn apply_v2(t: FlatTerm, v: uint64x2_t) -> uint64x2_t {
            unsafe { match t.op_tag {
                TAG_ID => v,
                TAG_SLL => {
                    if t.arg >= 64 {
                        vdupq_n_u64(0)
                    } else {
                        vshlq_u64(v, vdupq_n_s64(t.arg as i64))
                    }
                }
                TAG_SRL => {
                    if t.arg >= 64 {
                        vdupq_n_u64(0)
                    } else {
                        vshlq_u64(v, vdupq_n_s64(-(t.arg as i64)))
                    }
                }
                TAG_SAR => {
                    let s = t.arg.min(63) as i64;
                    vreinterpretq_u64_s64(vshlq_s64(vreinterpretq_s64_u64(v), vdupq_n_s64(-s)))
                }
                TAG_ROTR32 => {
                    let r = (t.arg & 31) as i32;
                    if r == 0 {
                        v
                    } else {
                        let v32 = vreinterpretq_u32_u64(v);
                        let lo = vshlq_u32(v32, vdupq_n_s32(-r));
                        let hi = vshlq_u32(v32, vdupq_n_s32(32 - r));
                        vreinterpretq_u64_u32(vorrq_u32(lo, hi))
                    }
                }
                TAG_ROTR64 => {
                    let r = (t.arg & 63) as i64;
                    if r == 0 {
                        v
                    } else {
                        let lo = vshlq_u64(v, vdupq_n_s64(-r));
                        let hi = vshlq_u64(v, vdupq_n_s64(64 - r));
                        vorrq_u64(lo, hi)
                    }
                }
                TAG_SLL32 => {
                    if t.arg >= 32 {
                        vdupq_n_u64(0)
                    } else {
                        vreinterpretq_u64_u32(vshlq_u32(vreinterpretq_u32_u64(v), vdupq_n_s32(t.arg as i32)))
                    }
                }
                TAG_SRL32 => {
                    if t.arg >= 32 {
                        vdupq_n_u64(0)
                    } else {
                        vreinterpretq_u64_u32(vshlq_u32(vreinterpretq_u32_u64(v), vdupq_n_s32(-(t.arg as i32))))
                    }
                }
                TAG_LANE_ROT32 => {
                    let src_hi = (t.flags & 1) != 0;
                    let dst_hi = (t.flags & 2) != 0;
                    let sll1 = (t.flags & 4) != 0;
                    let mut lane = if src_hi {
                        vshrq_n_u64::<32>(v)
                    } else {
                        vandq_u64(v, vdupq_n_u64(0x0000_0000_FFFF_FFFF))
                    };
                    let r = (t.arg & 31) as i32;
                    if r != 0 {
                        let l32 = vreinterpretq_u32_u64(lane);
                        let rlo = vshlq_u32(l32, vdupq_n_s32(-r));
                        let rhi = vshlq_u32(l32, vdupq_n_s32(32 - r));
                        lane = vreinterpretq_u64_u32(vorrq_u32(rlo, rhi));
                    }
                    if sll1 {
                        lane = vreinterpretq_u64_u32(vshlq_n_u32::<1>(vreinterpretq_u32_u64(lane)));
                    }
                    if dst_hi {
                        vshlq_n_u64::<32>(lane)
                    } else {
                        lane
                    }
                }
                _ => unreachable!("validated FlatTerm op_tag"),
            } }
        }

        // SAFETY: ARM64 AdvSIMD is baseline on all `aarch64` targets.
        unsafe {
            let num_lanes = inputs_by_lane.len();
            let wc = self.word_count;
            let stride = self.lane_stride;
            let mut tile = vec![vdupq_n_u64(0); wc];
            let mask_mid64 = vdupq_n_u64(0x7FFF_FFFF_FFFF_FFFE);
            let mask_low64 = vdupq_n_u64(1);
            let mask_top64 = vdupq_n_u64(1u64 << 63);
            let mask_mid32 = vdupq_n_u64(0x7FFF_FFFE_7FFF_FFFE);
            let mask_low32 = vdupq_n_u64(0x0000_0001_0000_0001);
            let mask_top32 = vdupq_n_u64(0x8000_0000_8000_0000);

            let mut l0 = 0usize;
            while l0 + 2 <= num_lanes {
                assert_eq!(inputs_by_lane[l0].len(), self.input_words.len());
                assert_eq!(inputs_by_lane[l0 + 1].len(), self.input_words.len());
                for (pos, &w_idx) in self.input_words.iter().enumerate() {
                    let pair = [inputs_by_lane[l0][pos], inputs_by_lane[l0 + 1][pos]];
                    tile[w_idx as usize] = vld1q_u64(pair.as_ptr());
                }
                let terms = &self.terms;
                for step in &self.steps {
                    let mut vc = vdupq_n_u64(step.const_c);
                    for &t in &terms[step.c_off as usize..step.c_off as usize + step.c_len as usize] {
                        vc = veorq_u64(vc, apply_v2(t, tile[t.word_idx as usize]));
                    }
                    let res = match step.kind {
                        StepKind::XorLinear => vc,
                        StepKind::BitAndXor => {
                            let mut va = vdupq_n_u64(step.const_a);
                            for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                                va = veorq_u64(va, apply_v2(t, tile[t.word_idx as usize]));
                            }
                            let mut vb = vdupq_n_u64(step.const_b);
                            for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                                vb = veorq_u64(vb, apply_v2(t, tile[t.word_idx as usize]));
                            }
                            veorq_u64(vandq_u64(va, vb), vc)
                        }
                        StepKind::Add64Recur => {
                            let mut va = vdupq_n_u64(step.const_a);
                            for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                                va = veorq_u64(va, apply_v2(t, tile[t.word_idx as usize]));
                            }
                            let mut vb = vdupq_n_u64(step.const_b);
                            for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                                vb = veorq_u64(vb, apply_v2(t, tile[t.word_idx as usize]));
                            }
                            let p = veorq_u64(veorq_u64(vc, va), vb);
                            let x = vshrq_n_u64::<1>(vb);
                            let y = vshrq_n_u64::<1>(va);
                            let diff = veorq_u64(veorq_u64(p, x), y);
                            let bad = vorrq_u64(
                                vandq_u64(vorrq_u64(va, vb), mask_low64),
                                vandq_u64(diff, mask_mid64),
                            );
                            let mut bad_arr = [0u64; 2];
                            vst1q_u64(bad_arr.as_mut_ptr(), bad);
                            if (bad_arr[0] | bad_arr[1]) == 0 {
                                let cin = vandq_u64(diff, mask_low64);
                                let top = vandq_u64(p, mask_top64);
                                veorq_u64(vaddq_u64(vaddq_u64(x, y), cin), top)
                            } else {
                                let mut a_arr = [0u64; 2];
                                let mut b_arr = [0u64; 2];
                                let mut c_arr = [0u64; 2];
                                vst1q_u64(a_arr.as_mut_ptr(), va);
                                vst1q_u64(b_arr.as_mut_ptr(), vb);
                                vst1q_u64(c_arr.as_mut_ptr(), vc);
                                let out = [
                                    Self::solve_add64_scalar(a_arr[0], b_arr[0], c_arr[0]),
                                    Self::solve_add64_scalar(a_arr[1], b_arr[1], c_arr[1]),
                                ];
                                vld1q_u64(out.as_ptr())
                            }
                        }
                        StepKind::Add32Recur => {
                            let mut va = vdupq_n_u64(step.const_a);
                            for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                                va = veorq_u64(va, apply_v2(t, tile[t.word_idx as usize]));
                            }
                            let mut vb = vdupq_n_u64(step.const_b);
                            for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                                vb = veorq_u64(vb, apply_v2(t, tile[t.word_idx as usize]));
                            }
                            let p = veorq_u64(veorq_u64(vc, va), vb);
                            let x = vreinterpretq_u64_u32(vshrq_n_u32::<1>(vreinterpretq_u32_u64(vb)));
                            let y = vreinterpretq_u64_u32(vshrq_n_u32::<1>(vreinterpretq_u32_u64(va)));
                            let diff = veorq_u64(veorq_u64(p, x), y);
                            let bad = vorrq_u64(
                                vandq_u64(vorrq_u64(va, vb), mask_low32),
                                vandq_u64(diff, mask_mid32),
                            );
                            let mut bad_arr = [0u64; 2];
                            vst1q_u64(bad_arr.as_mut_ptr(), bad);
                            if (bad_arr[0] | bad_arr[1]) == 0 {
                                let cin = vandq_u64(diff, mask_low32);
                                let top = vandq_u64(p, mask_top32);
                                let sum = vreinterpretq_u64_u32(vaddq_u32(
                                    vaddq_u32(vreinterpretq_u32_u64(x), vreinterpretq_u32_u64(y)),
                                    vreinterpretq_u32_u64(cin),
                                ));
                                veorq_u64(sum, top)
                            } else {
                                let mut a_arr = [0u64; 2];
                                let mut b_arr = [0u64; 2];
                                let mut c_arr = [0u64; 2];
                                vst1q_u64(a_arr.as_mut_ptr(), va);
                                vst1q_u64(b_arr.as_mut_ptr(), vb);
                                vst1q_u64(c_arr.as_mut_ptr(), vc);
                                let out = [
                                    Self::solve_add32_scalar(a_arr[0], b_arr[0], c_arr[0]),
                                    Self::solve_add32_scalar(a_arr[1], b_arr[1], c_arr[1]),
                                ];
                                vld1q_u64(out.as_ptr())
                            }
                        }
                        StepKind::GeneralBitRecur {
                            is_32bit,
                            self_mask,
                            self_a_off,
                            self_a_len,
                            self_b_off,
                            self_b_len,
                            self_c_off,
                            self_c_len,
                        } => {
                            let mut va = vdupq_n_u64(step.const_a);
                            for &t in &terms[step.a_off as usize..step.a_off as usize + step.a_len as usize] {
                                va = veorq_u64(va, apply_v2(t, tile[t.word_idx as usize]));
                            }
                            let mut vb = vdupq_n_u64(step.const_b);
                            for &t in &terms[step.b_off as usize..step.b_off as usize + step.b_len as usize] {
                                vb = veorq_u64(vb, apply_v2(t, tile[t.word_idx as usize]));
                            }
                            let mut a_arr = [0u64; 2];
                            let mut b_arr = [0u64; 2];
                            let mut c_arr = [0u64; 2];
                            vst1q_u64(a_arr.as_mut_ptr(), va);
                            vst1q_u64(b_arr.as_mut_ptr(), vb);
                            vst1q_u64(c_arr.as_mut_ptr(), vc);
                            let sa = &self.self_terms[self_a_off as usize..self_a_off as usize + self_a_len as usize];
                            let sb = &self.self_terms[self_b_off as usize..self_b_off as usize + self_b_len as usize];
                            let sc = &self.self_terms[self_c_off as usize..self_c_off as usize + self_c_len as usize];
                            let out = [
                                self.solve_general_bit_recur_scalar(a_arr[0], b_arr[0], c_arr[0], is_32bit, self_mask, sa, sb, sc),
                                self.solve_general_bit_recur_scalar(a_arr[1], b_arr[1], c_arr[1], is_32bit, self_mask, sa, sb, sc),
                            ];
                            vld1q_u64(out.as_ptr())
                        }
                    };
                    tile[step.dst as usize] = res;
                }
                let mut pair = [0u64; 2];
                let base0 = l0.wrapping_mul(stride);
                let base1 = (l0 + 1).wrapping_mul(stride);
                for (w, &vec_w) in tile.iter().enumerate() {
                    vst1q_u64(pair.as_mut_ptr(), vec_w);
                    out_segment_words[base0 + w] = pair[0];
                    out_segment_words[base1 + w] = pair[1];
                }
                if wc < stride {
                    out_segment_words[base0 + wc..base0 + stride].fill(0);
                    out_segment_words[base1 + wc..base1 + stride].fill(0);
                }
                l0 += 2;
            }
            while l0 < num_lanes {
                let dst_base = l0.wrapping_mul(stride);
                let lane_slice = &mut out_segment_words[dst_base..dst_base + stride];
                self.eval_1(inputs_by_lane[l0], lane_slice);
                lane_slice[wc..stride].fill(0);
                l0 += 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{BinTarget, BinTranscript};
    use dsig_field::rng::XofRng;
    use dsig_slab::word_ops::{BitAndEntry, SimdWordAndCo, WordLin, fill_chacha20_witness};
    use dsig_slab::{Layout, SlabProver, SlabVerifier};

    #[test]
    fn feedback_matches_serial_rows() {
        let mut rng = XofRng::from_seed([19; 32]);
        for (a,b,c) in [(0,0,1), (u64::MAX,0,1), (0,u64::MAX,u64::MAX), (1,1,0)]
            .into_iter().chain((0..4096).map(|_| (rng.next_u64(),rng.next_u64(),rng.next_u64())))
        {
            for (left,right,p) in [(true,false,!b), (false,true,!a), (true,true,a ^ b)] {
                let mut d = 0;
                for bit in 0..64 {
                    let sh = d << 1;
                    let x = if left { a ^ sh } else { a };
                    let y = if right { b ^ sh } else { b };
                    d |= ((x & y) ^ c ^ sh) & (1u64 << bit);
                }
                assert_eq!(CompiledWordWitness::feedback64((a & b) ^ c, p), d);
                if left && right {
                    assert_eq!(CompiledWordWitness::solve_add64_scalar(a,b,c), d);
                }
            }
        }
    }

    /// The packed adder of Lean `PanZk.Solana.LatticePack.laneRows`: `c` the carries of `a + X +
    /// cin` within 16-bit lanes (`X = x` or `!x`, `cin` one at every lane's first bit to subtract),
    /// `m = c & 0x7FFF..` its lane-local part, `s = X ^ a ^ ((m << 1) ^ cin)`. The solver takes
    /// `c` and `m` together (`mask_rows`); each lane of `s` is `a + x` or `a - x` modulo `2^16`.
    #[test]
    fn packed_lane_adder_solves_lane_by_lane() {
        const MASK: u64 = 0x7FFF_7FFF_7FFF_7FFF;
        const ONES: u64 = 0x0001_0001_0001_0001;
        let mut sys = WordSystem::new(8);
        for (add, c, m, s) in [(true, 2usize, 3usize, 4usize), (false, 5, 6, 7)] {
            let cin = WordLin::from_const(if add { 0 } else { ONES });
            let x = if add { WordLin::word(1) } else { WordLin::word(1).xor_with(&WordLin::from_const(!0u64)) };
            let l = WordLin::shifted(m, ShiftOp::Sll(1)).xor_with(&cin);
            sys.push_lin(&WordLin::word(c), &WordLin::from_const(MASK), &WordLin::word(m));
            sys.push_lin(&x.xor_with(&l), &WordLin::word(0).xor_with(&l), &WordLin::word(c).xor_with(&l));
            sys.push_lin(&WordLin::zero(), &WordLin::zero(), &WordLin::word(s).xor_with(&x.xor_with(&WordLin::word(0)).xor_with(&l)));
        }
        let jit = CompiledWordWitness::compile(&sys, &[0, 1]).unwrap();
        let mut rng = XofRng::from_seed([23; 32]);
        let lanes = |v: u64| -> [u64; 4] { core::array::from_fn(|k| (v >> (16 * k)) & 0xFFFF) };
        let cases: Vec<[u64; 2]> = [[0, 0], [u64::MAX, 1], [0x8000_8000_8000_8000, 0x8000_8000_8000_8000], [0, u64::MAX]]
            .into_iter()
            .chain((0..512).map(|_| [rng.next_u64(), rng.next_u64()]))
            .collect();
        let refs: Vec<&[u64]> = cases.iter().map(|x| x.as_slice()).collect();
        let mut seg = vec![0u64; cases.len() * jit.lane_stride()];
        jit.eval_batch(&refs, &mut seg);
        for (i, [a, x]) in cases.iter().enumerate() {
            let w = jit.eval_1_vec(&[*a, *x]);
            assert_eq!(&seg[i * jit.lane_stride()..i * jit.lane_stride() + 8], w.as_slice());
            assert!(sys.eval_check(&w), "case {i} satisfies every row");
            let (la, lx, ls, ld) = (lanes(*a), lanes(*x), lanes(w[4]), lanes(w[7]));
            for k in 0..4 {
                assert_eq!(ls[k], (la[k] + lx[k]) & 0xFFFF, "sum lane {k} of case {i}");
                assert_eq!(ld[k], la[k].wrapping_sub(lx[k]) & 0xFFFF, "difference lane {k} of case {i}");
            }
        }
    }

    /// The schedule is the one a scan of every row makes, repeated in each stage until it solves none: on systems
    /// whose rows stand in any order, with words that become known in several stages.
    #[test]
    fn staged_schedule_is_the_repeated_scans() {
        let mut rng = XofRng::from_seed([29; 32]);
        for case in 0..40 {
            let (inputs, words) = (8, 120);
            let mut below = |n: usize| (rng.next_u64() % n as u64) as usize;
            // Word `w` is a function of earlier ones; now and then of its own lower bits.
            let mut rows: Vec<_> = (inputs..words)
                .map(|w| {
                    let own = if below(4) == 0 { WordLin::shifted(w, ShiftOp::Sll(1)) } else { WordLin::zero() };
                    let (a, b, c) = (WordLin::word(below(w)).xor_with(&own), WordLin::word(below(w)), WordLin::word(below(w)));
                    (a, b, c.xor_with(&WordLin::word(w)))
                })
                .collect();
            (1..rows.len()).rev().for_each(|i| rows.swap(i, below(i + 1)));
            let mut sys = WordSystem::new(words);
            rows.iter().for_each(|(a, b, c)| sys.push_lin(a, b, c));
            let stages: [&[usize]; 3] = [&[0, 1, 2], &[3, 4], &[5, 6, 7]];
            let jit = CompiledWordWitness::compile_staged(&sys, &stages, &[], &[]).unwrap();

            let (masks, mut defined, mut used) = (mask_rows(&sys), vec![false; words], vec![false; sys.num_rows()]);
            let (mut order, mut ends) = (Vec::new(), Vec::new());
            for stage in stages {
                stage.iter().for_each(|&w| defined[w] = true);
                loop {
                    let before = order.len();
                    for row in 0..sys.num_rows() {
                        if used[row] {
                            continue;
                        }
                        if let Some((dst, ..)) = classify_row(&sys, row, &defined, &masks) {
                            order.push(dst as u32);
                            (defined[dst], used[row]) = (true, true);
                        }
                    }
                    if order.len() == before {
                        break;
                    }
                }
                ends.push(order.len());
            }
            assert_eq!(jit.steps.iter().map(|s| s.dst).collect::<Vec<_>>(), order, "case {case}");
            assert_eq!(jit.stage_ends, ends, "case {case}");
        }
    }

    fn add64_row(x: &WordLin, y: &WordLin, sum_word: usize, carry_in: bool) -> BitAndEntry {
        let s = WordLin::word(sum_word);
        let shift1 = |lin: &WordLin| -> WordLin {
            let mut out = WordLin {
                terms: Vec::with_capacity(lin.terms.len()),
                constant: lin.constant << 1,
            };
            for &(w, op) in &lin.terms {
                assert_eq!(op, ShiftOp::Id);
                out.terms.push((w, ShiftOp::Sll(1)));
            }
            out
        };
        let xy = x.xor_with(y);
        let xys = xy.xor_with(&s);
        let cin_const = WordLin::from_const(u64::from(carry_in));
        BitAndEntry {
            a: shift1(&y.xor_with(&s)),
            b: shift1(&x.xor_with(&s)),
            c: xys.xor_with(&cin_const).xor_with(&shift1(&xys)),
        }
    }

    #[test]
    fn simd_jit_all_shift_ops_add64_and_chacha20_match_portable_and_simd_co() {
        // 1. Exercise EVERY ShiftOp + BitAndXor + XorLinear + 64-bit Add + 64-bit Sub.
        let mut sys = WordSystem::new(16);
        let ops = [
            ShiftOp::Id,
            ShiftOp::Sll(7),
            ShiftOp::Srl(13),
            ShiftOp::Sar(5),
            ShiftOp::Rotr32(11),
            ShiftOp::Rotr64(29),
            ShiftOp::Sll32(9),
            ShiftOp::Srl32(4),
            ShiftOp::LaneRot32 { src_hi: false, dst_hi: true, rotr: 17, sll1: true },
            ShiftOp::LaneRot32 { src_hi: true, dst_hi: false, rotr: 23, sll1: false },
        ];
        // w0, w1 are inputs; w2..w12 test each ShiftOp + BitAndXor; w12 = w0 + w1; w13 = w0 - w1;
        // w14 = Sar(63)(w13); w15 = (w14 & (w2 ^ w3)) ^ w3 (mux).
        for (idx, &op) in ops.iter().enumerate() {
            let dst = 2 + idx;
            sys.push_lin(
                &WordLin::shifted(0, op),
                &WordLin::shifted(1, ops[(idx + 3) % ops.len()]),
                &WordLin::word(dst).xor_with(&WordLin::from_const(0xA5A5_0001u64.wrapping_mul(idx as u64 + 1))),
            );
        }
        sys.push(add64_row(&WordLin::word(0), &WordLin::word(1), 12, false));
        sys.push(add64_row(&WordLin::word(0), &WordLin::word(1).xor_with(&WordLin::from_const(!0u64)), 13, true));
        sys.push_lin(&WordLin::zero(), &WordLin::zero(), &WordLin::word(14).xor_with(&WordLin::shifted(13, ShiftOp::Sar(63))));
        sys.push_lin(
            &WordLin::word(14),
            &WordLin::word(2).xor_with(&WordLin::word(3)),
            &WordLin::word(15).xor_with(&WordLin::word(3)),
        );

        let jit = CompiledWordWitness::compile(&sys, &[0, 1]).unwrap();
        assert_eq!(jit.word_count(), 16);
        assert_eq!(jit.lane_stride(), 16);

        let lane_vars = 4usize; // 16 lanes (4 AVX2 chunks) + test non-multiple tail (13 lanes)
        let num_lanes = 1usize << lane_vars;
        let mut owned_inputs: Vec<[u64; 2]> = Vec::with_capacity(num_lanes);
        for l in 0..num_lanes {
            let a = (l as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x8000_0000_0000_0003);
            let b = (l as u64).wrapping_mul(0xD1B5_4A32_D192_ED03) ^ 0xF00D_CAFE_BABE_1234;
            owned_inputs.push([a, b]);
        }
        let refs: Vec<&[u64]> = owned_inputs.iter().map(|x| x.as_slice()).collect();

        let mut seg_simd = vec![0u64; num_lanes * jit.lane_stride()];
        let mut seg_port = vec![0u64; num_lanes * jit.lane_stride()];
        jit.eval_batch(&refs, &mut seg_simd);
        jit.eval_batch_portable(&refs, &mut seg_port);
        assert_eq!(seg_simd, seg_port, "SIMD and portable batch results must be bit-identical");

        // Verify tail-lane handling (13 lanes = 3 * 4 + 1).
        let mut tail_simd = vec![0u64; 13 * jit.lane_stride()];
        let mut tail_port = vec![0u64; 13 * jit.lane_stride()];
        jit.eval_batch(&refs[..13], &mut tail_simd);
        jit.eval_batch_portable(&refs[..13], &mut tail_port);
        assert_eq!(tail_simd, tail_port);
        assert_eq!(&tail_simd[..], &seg_simd[..13 * jit.lane_stride()]);

        for l in 0..num_lanes {
            let lane = &seg_simd[l * jit.lane_stride()..l * jit.lane_stride() + jit.word_count()];
            assert!(sys.eval_check(lane), "lane {l} must satisfy every WordSystem row");
            let single = jit.eval_1_vec(&owned_inputs[l]);
            assert_eq!(lane, single.as_slice());
            assert_eq!(lane[12], owned_inputs[l][0].wrapping_add(owned_inputs[l][1]));
            assert_eq!(lane[13], owned_inputs[l][0].wrapping_sub(owned_inputs[l][1]));
        }

        // Feed `seg_simd` directly into `SimdWordAndCo` on `SlabProver` & verify!
        let layout = Layout::new(&[("jit_simd", SimdWordAndCo::segment_vars(&sys, lane_vars))]).unwrap();
        let co = SimdWordAndCo::new(&layout, "jit_simd", &sys, lane_vars).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(co.seg)].copy_from_slice(&seg_simd);
        let mut rng = XofRng::from_seed([0x71; 32]);
        let mut tp = BinTranscript::new(b"simd-jit-test");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"jit", &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"simd-jit-test");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"jit", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // 2. Full RFC 8439 ChaCha20 block (176 rows, Add32Recur + LaneRot32 + Rotr32) via compile_auto!
        let (ch_sys, ch_lay) = WordSystem::chacha20_block_system();
        let ch_jit = CompiledWordWitness::compile_auto(&ch_sys).unwrap();
        assert_eq!(ch_jit.input_words().len(), 14); // 4 key + 2 ctr_nonce + 8 plaintext

        let mut ch_in = Vec::new();
        let mut ch_expected = Vec::new();
        for blk in 0..8usize {
            let key: [u8; 32] = core::array::from_fn(|i| (i as u8).wrapping_add(blk as u8));
            let nonce: [u8; 12] = core::array::from_fn(|i| (i as u8).wrapping_mul(3).wrapping_add(blk as u8));
            let pt: [u8; 64] = core::array::from_fn(|i| (i as u8) ^ (blk as u8).wrapping_mul(17));
            let ref_w = fill_chacha20_witness(&key, blk as u32 + 1, &nonce, &pt);
            let lane_in: Vec<u64> = ch_jit.input_words().iter().map(|&w| ref_w[w as usize]).collect();
            ch_in.push(lane_in);
            ch_expected.push(ref_w);
        }
        let ch_refs: Vec<&[u64]> = ch_in.iter().map(Vec::as_slice).collect();
        let mut ch_seg = vec![0u64; 8 * ch_jit.lane_stride()];
        ch_jit.eval_batch(&ch_refs, &mut ch_seg);
        for blk in 0..8usize {
            let got = &ch_seg[blk * ch_jit.lane_stride()..blk * ch_jit.lane_stride() + ch_jit.word_count()];
            assert_eq!(got, ch_expected[blk].as_slice(), "ChaCha20 block {blk} exact witness match");
            assert_eq!(got[ch_lay.ciphertext[7]], ch_expected[blk][ch_lay.ciphertext[7]]);
        }
    }
}
