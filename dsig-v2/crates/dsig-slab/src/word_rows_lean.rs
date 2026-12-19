//! The word coprocessors' public weights and the receiver of one system's lanes, the Lean
//! definitions compiled to C (`dsig-v2/lean/Dsig/Verifier/WordRowsC.lean`, linked by `build.rs`):
//! the step weight `eval_step_weight_sides`, the constant offset `compute_const_sum_sides` and
//! the row weight `eval_i_dot` of a [`WordSystem`], in the closed forms
//! `Dsig.Verifier.WordRowsBlocks` proves equal to `Dsig.Verifier.WordRowsSpec`'s sums over the
//! system's entries (`WordSys.weight_eq_items`, `WordSys.constSum_eq_items`,
//! `WordSys.rowDot_eq_items`); and [`receive`], `WordRowsC.receive`, the whole verifier of
//! `crate::word_ops::WordAndCo` and `crate::word_ops::SimdWordAndCo` after their headers.
//!
//! The compiled code calls the operations `wr_mul`, ..., `wr_get`, `wr_add_eq_mul` and
//! `wr_stride_sum`, which is the compiled `WiringC.strideSum` (`sw_stride_sum`) on the same
//! evaluation: the carry automaton over a block's instances has one definition, proved equal to
//! `WiringSums.strideSum` by `Dsig.Verifier.WiringCSound.strideSum_eq`. They reach the evaluation
//! through `crate::wiring_lean::SwOps`, whose address the code carries: the evaluator's
//! [`crate::lean_arena::Arena`] (its contract in that module's documentation) for
//! [`WordRowsEval`], and for [`receive`] the multiplier's [`crate::intmul_lean::Arena`] in the
//! mode of an [`Algebra`] (its contract in `crate::intmul_lean`), with `coord(i)` the `i`-th
//! challenge drawn, `eq(b, n, i)` read on them, the receiver's `wr_recv`, `wr_draw`,
//! `wr_assert_zero`, `wr_node` (`Field::domain_node`) and `wr_inv` (the inverse of a public
//! value), and the labels of [`LABELS`].
//!
//! What a hiding run ([`crate::hidden::Recorder`]) carries, in order: the outer rounds (three
//! values each), the finals `fa fb fc`, the inner rounds (two each) and the segment's value.
//! One product, `fa fb`, formed in the outer check. Checks: the outer one, then the inner one;
//! the product check ([`crate::hidden`]) then adds the product, its cross term and its opened
//! value to the hidden proof and two checks.
//! A hiding run's values take the next pad slots in the order received, and the checks become
//! linear queries in the order stated; the Lean reader of hiding slab proofs
//! (`Dsig.Spine.UniformZkByteVerify`, word, wiring and claim batch) replays these orders, and the
//! pinned hiding proof bytes
//! (`tests/uniform_zk_byte_verify_kat.rs`) change when they change.
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};

use crate::hidden::Algebra;
use crate::intmul::MulField;
use crate::intmul_lean::{Arena as RecvArena, Labels};
use crate::lean_arena::Arena;
use crate::wiring_lean::{call, ops};
use crate::word_ops::{WordBlockRef, WordSystem};

unsafe extern "C" {
    fn wr_words_ok(cx: u64) -> u8;
    fn wr_row_vars(cx: u64) -> u64;
    fn wr_word_vars(cx: u64) -> u64;
    fn wr_weight(cx: u64, t: u64, rv: u64) -> u64;
    fn wr_const(cx: u64, t: u64, rv: u64) -> u64;
    #[cfg(test)]
    fn wr_row_dot(cx: u64, t: u64, rv: u64) -> u64;
    fn wr_receive(cx: u64, t: u64) -> u64;
}

#[unsafe(no_mangle)]
unsafe extern "C" fn wr_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_mul(a, b)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_add(a, b)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_is_zero(cx: u64, h: u64) -> u8 {
    unsafe { ops(cx) }.op_is_zero(h)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_zero(cx: u64) -> u64 {
    unsafe { ops(cx) }.op_zero()
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_one(cx: u64) -> u64 {
    unsafe { ops(cx) }.op_one()
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_coord(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_coord(i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_eq(cx: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_eq(b, n, i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_word(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_word(i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_push(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_push(t, h)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_get(cx: u64, t: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_get(t, i)
}
/// `a + h * eq(b, n, i)` as one value.
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_add_eq_mul(cx: u64, a: u64, h: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_add_eq_mul(a, h, b, n, i)
}
/// `WordRowsC.Ops.strideSum`: the compiled `WiringC.strideSum` on the same evaluation.
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_stride_sum(cx: u64, t: u64, zb: u64, k: u64, wb: u64, n: u64, base: u64, stride: u64, count: u64) -> u64 {
    // SAFETY: the caller's `cx` is the evaluation's, and nothing else borrows it during the call.
    crate::wiring_lean::stride_sum(unsafe { ops(cx) }, t, zb, k, wb, n, base, stride, count)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_recv(cx: u64, t: u64, tag: u64, k: u64) -> u64 {
    unsafe { ops(cx) }.op_recv(t, tag, k)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_draw(cx: u64, t: u64) -> u64 {
    unsafe { ops(cx) }.op_draw(t)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_assert_zero(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_assert_zero(t, h)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_node(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_node(i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn wr_inv(cx: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_inv(h)
}

/// The messages of `WordRowsC.receive` by tag: the outer rounds (`0`), the finals `A B C` (`1`),
/// the inner rounds `[c0, c2]` (`2`) and the segment's value (`3`), all carried by the mode
/// (padded in the hiding one).
pub(crate) const LABELS: Labels = &[
    Some((crate::word_ops::LABEL_PLAIN_OUTER, false)),
    Some((crate::word_ops::LABEL_PLAIN_FINALS, false)),
    Some((crate::word_ops::LABEL_PLAIN_INNER, false)),
    Some((crate::word_ops::LABEL_PLAIN_VAL, false)),
];

/// The same messages for `crate::word_ops::SimdWordAndCo`, under its labels.
pub(crate) const LABELS_SIMD: Labels = &[
    Some((crate::word_ops::LABEL_SIMD_OUTER, false)),
    Some((crate::word_ops::LABEL_SIMD_FINALS, false)),
    Some((crate::word_ops::LABEL_SIMD_INNER, false)),
    Some((crate::word_ops::LABEL_SIMD_VAL, false)),
];

/// Run `WordRowsC.receive` on `sys` with `lanes` lane variables and the proof's values `sent`
/// (the outer rounds, three values each, the finals, the inner rounds, two each, the segment's
/// value), drawing and absorbing on `tx` in the mode of `alg` under `labels`, after the caller
/// absorbed the header. The segment's point `rho ‖ r_lane` (the inner point, then the outer
/// point's lane coordinates) and the segment's value as the mode carries it; `None` when the
/// evaluation failed: words the code refuses, a check that did not hold, a proof of too few or
/// too many values.
pub(crate) fn receive<E: MulField, A: Algebra<E>>(
    alg: &mut A,
    tx: &mut BinTranscript,
    prod: &WordSystem,
    lin: &WordSystem,
    lanes: usize,
    labels: Labels,
    sent: &[E],
) -> Option<(Vec<E>, A::V)> {
    let words = words_lin(prod, lin, lanes);
    let mut arena = RecvArena::new(alg, tx, labels, sent, &words);
    let t = receive_raw(&mut arena, &words, 0, 0);
    if arena.failed() || !arena.all_received() || t == 0 || t != arena.scratch().len() as u64 {
        return None;
    }
    let n = 6 + prod.transparent_row_vars();
    let outer = n + lanes;
    let n_lin = lin_vars(lin);
    let point = arena.point();
    // `tau`, `r`, the linear rows' point, `gamma`, then `rho`.
    if point.len() != 2 * outer + n_lin + 1 + 6 + prod.transparent_word_vars() {
        return None;
    }
    let mut rho = point[2 * outer + n_lin + 1..].to_vec();
    rho.extend_from_slice(&point[outer + n..2 * outer]);
    let h = arena.scratch()[t as usize - 1];
    let value = arena.carried(h);
    (!arena.failed()).then_some((rho, value))
}

/// `WordRowsC.receive` (`wr_receive`) on `arena`, from an empty scratch list and point: the token
/// after it. The flat verifier's run of a word-rows coprocessor (`crate::flat_lean::Receive`).
pub(crate) fn receive_raw<A: Algebra<E>, E: MulField>(arena: &mut RecvArena<'_, A, E>, _words: &[u64], _a: u64, _b: u64) -> u64 {
    arena.set_point([]);
    // SAFETY: the compiled code reaches the arena only through the operations above, each given
    // `cx`; the arena is not otherwise used until the call returns.
    call(arena, |cx| unsafe { wr_receive(cx, 0) })
}

/// The flat rows' table in the layout `WordRowsC`'s module doc fixes: `[n, oC, oO, oT]`, the
/// constants, the `3 n + 1` term offsets, then each term as its word and its shift's index.
fn push_table(out: &mut Vec<u64>, consts: &[[u64; 3]], row_offs: &[u32], terms: &[crate::word_ops::PackedWordTerm], ops: &[u32]) -> u64 {
    let a = out.len();
    let n = consts.len();
    out.extend([n as u64, 0, 0, 0]);
    out[a + 1] = out.len() as u64;
    out.extend(consts.iter().flatten().copied());
    out[a + 2] = out.len() as u64;
    let offs: &[u32] = if row_offs.is_empty() { &[0] } else { &row_offs[..3 * n + 1] };
    out.extend(offs.iter().map(|&o| o as u64));
    out[a + 3] = out.len() as u64;
    let used = offs[offs.len() - 1] as usize;
    for t in &terms[..used] {
        let o = ops.binary_search(&t.op).expect("every shift is listed");
        out.extend([t.word_idx as u64, o as u64]);
    }
    a as u64
}

/// A block's template in the layout `WordRowsC`'s module doc fixes: `[n, oC, oG, oE]`, the
/// constants, the `codes + 1` group offsets, then the entries code by code, each its row, its side
/// and its shift's index (within a code in row, side and term order); the block's code `c` is
/// written as `code[c]`. A template with a term whose code names no reference (which
/// `WordSystem::validate` refuses) is written with `2^40` rows, which the compiled `wordsOk`
/// refuses, so such a system fails the evaluation.
fn push_template(out: &mut Vec<u64>, blk: &crate::word_ops::UniformWordBlock, code: &[usize], ops: &[u32]) -> u64 {
    let a = out.len();
    let n = blk.consts.len();
    let codes = blk.refs.len();
    let rows = if n == 0 { 0 } else { 3 * n };
    let slot = |k: usize| blk.row_offs[k] as usize;
    let terms = || (0..rows).flat_map(move |k| blk.terms[slot(k)..slot(k + 1)].iter().map(move |t| (k, t)));
    let named = terms().all(|(_, t)| (t.word_idx as usize) < codes);
    out.extend([if named { n as u64 } else { 1 << 40 }, 0, 0, 0]);
    out[a + 1] = out.len() as u64;
    out.extend(blk.consts.iter().flatten().copied());
    let mut starts = vec![0usize; codes + 1];
    for (_, t) in terms().filter(|(_, t)| (t.word_idx as usize) < codes) {
        starts[code[t.word_idx as usize] + 1] += 1;
    }
    for c in 0..codes {
        starts[c + 1] += starts[c];
    }
    out[a + 2] = out.len() as u64;
    out.extend(starts.iter().map(|&s| s as u64));
    out[a + 3] = out.len() as u64;
    let base = out.len();
    out.resize(base + 3 * starts[codes], 0);
    let mut next = starts;
    for (k, t) in terms().filter(|(_, t)| (t.word_idx as usize) < codes) {
        let o = ops.binary_search(&t.op).expect("every shift is listed");
        let c = code[t.word_idx as usize];
        let e = base + 3 * next[c];
        next[c] += 1;
        out[e..e + 3].copy_from_slice(&[(k / 3) as u64, (k % 3) as u64, o as u64]);
    }
    a as u64
}

/// The words of a word system with `lanes` lane variables (word `7`; `0` for the evaluator and
/// `crate::word_ops::WordAndCo`), in the layout of `WordRowsC`'s module doc: what the compiled
/// code reads through `wr_word`. A block's codes are renumbered with its `.index` refs first, in
/// the refs and the template alike (the compiled `wordsOk` refuses another order, and the
/// constant offset's scan of the `.index` codes stops at the first affine one); a consistent
/// renaming of a block's codes leaves every weight unchanged.
pub(crate) fn words(sys: &WordSystem, lanes: usize) -> Vec<u64> {
    let mut ops: Vec<u32> = sys.terms.iter().chain(sys.blocks.iter().flat_map(|b| b.terms.iter())).map(|t| t.op).collect();
    ops.sort_unstable();
    ops.dedup();
    // Word 8: where the linear rows' statement starts, none here ([`words_lin`]).
    let mut out =
        vec![sys.word_count as u64, ops.len() as u64, sys.consts.len() as u64, sys.blocks.len() as u64, 0, 0, 0, lanes as u64, 0];
    out[4] = out.len() as u64;
    out.extend(ops.iter().map(|&o| o as u64));
    out[5] = push_table(&mut out, &sys.consts, &sys.row_offs, &sys.terms, &ops);
    out[6] = out.len() as u64;
    let records = out.len();
    out.resize(records + 5 * sys.blocks.len(), 0);
    for (b, blk) in sys.blocks.iter().enumerate() {
        let is_index = |c: &usize| matches!(blk.refs[*c], WordBlockRef::Index);
        let order: Vec<usize> = (0..blk.refs.len()).filter(is_index).chain((0..blk.refs.len()).filter(|c| !is_index(c))).collect();
        let mut code = vec![0; blk.refs.len()];
        for (new, &old) in order.iter().enumerate() {
            code[old] = new;
        }
        let o_refs = out.len();
        for &c in &order {
            out.extend(match blk.refs[c] {
                WordBlockRef::Affine { off, stride } => [0, off as u64, stride as u64],
                WordBlockRef::Index => [1, 0, 0],
            });
        }
        let table = push_template(&mut out, blk, &code, &ops);
        let r = records + 5 * b;
        out[r..r + 5].copy_from_slice(&[blk.count as u64, blk.idx_base as u64, blk.refs.len() as u64, o_refs as u64, table]);
    }
    out
}

/// The receiver's statement for the product rows `prod` and the linear rows `lin`
/// ([`crate::word_ops::WordSystem::split_linear`]): `prod`'s words, then, when `lin` has rows,
/// `lin`'s words (their offsets their own) from word `b`, with `b` in word `8`
/// (`WordRowsC.linOf`, read through `WordRowsC.Shifted`).
pub(crate) fn words_lin(prod: &WordSystem, lin: &WordSystem, lanes: usize) -> Vec<u64> {
    let mut out = words(prod, lanes);
    if !lin.consts.is_empty() {
        let b = out.len();
        out.extend(words(lin, 0));
        out[8] = b as u64;
    }
    out
}

/// The linear rows' point: six bit coordinates and their row variables; none without them
/// (`WordRowsC.linVars`).
pub(crate) fn lin_vars(lin: &WordSystem) -> usize {
    if lin.consts.is_empty() { 0 } else { 6 + lin.transparent_row_vars() }
}

/// A word system's public weights by the compiled evaluator: the verifiers of `crate::word_ops`
/// build one per system and verification, and a `None` from any method is their refusal.
pub(crate) struct WordRowsEval<E: ChallengeField = BinExt> {
    arena: Arena<E>,
    rv: usize,
    wv: usize,
}

impl<E: ChallengeField> WordRowsEval<E> {
    /// The evaluator of `sys`; `None` when its words fail the compiled `wordsOk`
    /// (`WordRowsCWords.WordsOk`: every count and offset below `2^40`, and the word and code
    /// bounds of `WordSystem::validate`) or its rows cannot be placed (`rowVarsOf` = 255). These
    /// are the hypotheses of `WordRowsCEval`'s theorems that concern the words. The word
    /// variables are the compiled `wordVarsOf` (`WordSys.wordVars`).
    pub(crate) fn new(sys: &WordSystem) -> Option<Self> {
        let mut arena = Arena::for_statement(words(sys, 0));
        arena.reset([]);
        // SAFETY: the compiled code reaches the arena only through the operations above, each
        // given `cx`; `arena` is not otherwise used until the calls return.
        if call(&mut arena, |cx| u64::from(unsafe { wr_words_ok(cx) })) != 1 {
            return None;
        }
        // SAFETY: as above.
        let rv = call(&mut arena, |cx| unsafe { wr_row_vars(cx) });
        // SAFETY: as above.
        let wv = call(&mut arena, |cx| unsafe { wr_word_vars(cx) }) as usize;
        (rv < 64).then_some(Self { arena, rv: rv as usize, wv })
    }

    /// The row variables (`transparent_row_vars`).
    pub(crate) fn row_vars(&self) -> usize {
        self.rv
    }

    /// The word variables (`transparent_word_vars`, the compiled `wordVarsOf`).
    pub(crate) fn word_vars(&self) -> usize {
        self.wv
    }

    /// `Σ_s sides[s] W_s(r_j, r_i, ρ_j, ρ_w)` (`eval_step_weight_sides`); `None` when a point
    /// has the wrong number of coordinates or the evaluation failed.
    pub(crate) fn step_weight(&mut self, r_j: &[E], r_i: &[E], rho_j: &[E], rho_w: &[E], sides: [E; 3]) -> Option<E> {
        if r_j.len() != 6 || r_i.len() != self.rv || rho_j.len() != 6 || rho_w.len() != self.wv {
            return None;
        }
        self.arena.reset(r_j.iter().chain(r_i).chain(rho_j).chain(rho_w).chain(&sides).copied());
        let rv = self.rv as u64;
        // SAFETY: as in `new`.
        let t = call(&mut self.arena, |cx| unsafe { wr_weight(cx, 0, rv) });
        self.arena.result(t)
    }

    /// The constant offset `Σ_s sides[s] C_s(r_j, r_i)` (`compute_const_sum_sides`).
    pub(crate) fn const_sum(&mut self, r_j: &[E], r_i: &[E], sides: [E; 3]) -> Option<E> {
        if r_j.len() != 6 || r_i.len() != self.rv {
            return None;
        }
        self.arena.reset(r_j.iter().chain(r_i).chain(&sides).copied());
        let rv = self.rv as u64;
        // SAFETY: as in `new`.
        let t = call(&mut self.arena, |cx| unsafe { wr_const(cx, 0, rv) });
        self.arena.result(t)
    }

    /// The row weight `Σ_{active row i} eq(τ_i, i) · eq(r_i, i)` (`eval_i_dot`,
    /// `WordSys.rowDot`), which the receiver computes inside itself; the tests check the compiled
    /// export against the sum.
    #[cfg(test)]
    pub(crate) fn row_dot(&mut self, tau_i: &[E], r_i: &[E]) -> Option<E> {
        if tau_i.len() != self.rv || r_i.len() != self.rv {
            return None;
        }
        self.arena.reset(tau_i.iter().chain(r_i).copied());
        let rv = self.rv as u64;
        // SAFETY: as in `new`.
        let t = call(&mut self.arena, |cx| unsafe { wr_row_dot(cx, 0, rv) });
        self.arena.result(t)
    }

    #[cfg(test)]
    pub(crate) fn counts(&mut self) -> &mut crate::lean_arena::Counts {
        &mut self.arena.counts
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::word_ops::{MaskCode, ShiftOp, UniformWordBlock, WordLin, brute_word_weights};
    use dsig_binfield::GF2_64;
    use dsig_field::rng::XofRng;

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    fn rand_op(rng: &mut XofRng) -> ShiftOp {
        let s = (rng.next_u64() % 40) as u8;
        match rng.next_u64() % 11 {
            0 => ShiftOp::Id,
            1 => ShiftOp::Sll(s),
            2 => ShiftOp::Srl(s),
            3 => ShiftOp::Sar(s),
            4 => ShiftOp::Rotr32(s),
            5 => ShiftOp::Rotr64(s),
            6 => ShiftOp::Sll32(s % 33),
            7 => ShiftOp::Srl32(s % 33),
            8 => ShiftOp::LaneRot32 { src_hi: s & 1 == 1, dst_hi: s & 2 == 2, rotr: s, sll1: s & 4 == 4 },
            9 => ShiftOp::Rsm {
                rot: s % 64,
                ash: (s / 3) % 64,
                mask: MaskCode { k: s % 7, start: (s % 7) % (1 << (s % 7)), lenm1: (s / 7) % (1 << (s % 7)) },
            },
            _ => ShiftOp::Rotr64(63),
        }
    }

    fn rand_lin(rng: &mut XofRng, codes: usize) -> WordLin {
        let terms = (0..(rng.next_u64() % 4) as usize).map(|_| ((rng.next_u64() as usize) % codes, rand_op(rng))).collect();
        let constant = if rng.next_u64() % 3 == 0 { rng.next_u64() } else { 0 };
        WordLin { terms, constant }
    }

    /// A system of `flat` rows over `words` words and blocks of the given `(count, template rows,
    /// refs)`: affine refs with strides that are zero, odd, even and powers of two, and index refs.
    fn system(rng: &mut XofRng, words: usize, flat: usize, blocks: &[(usize, usize, usize)]) -> WordSystem {
        let mut sys = WordSystem::new(words);
        for &(count, rows, nrefs) in blocks {
            let refs = (0..nrefs)
                .map(|c| {
                    if c % 4 == 3 {
                        WordBlockRef::Index
                    } else {
                        let fits: Vec<usize> = [0usize, 1, 3, 4, 6, 64].into_iter().filter(|s| (count - 1) * s < words).collect();
                        let stride = fits[(rng.next_u64() as usize) % fits.len()];
                        let span = (count - 1) * stride;
                        let off = (rng.next_u64() as usize) % (words - span);
                        WordBlockRef::Affine { off, stride }
                    }
                })
                .collect();
            let mut blk = UniformWordBlock::new(count, (rng.next_u64() % 1000) as usize, refs);
            for _ in 0..rows {
                let (a, b, c) = (rand_lin(rng, nrefs), rand_lin(rng, nrefs), rand_lin(rng, nrefs));
                blk.push_lin(&a, &b, &c);
            }
            sys.push_block(blk);
        }
        for _ in 0..flat {
            let (a, b, c) = (rand_lin(rng, words), rand_lin(rng, words), rand_lin(rng, words));
            sys.push_lin(&a, &b, &c);
        }
        sys.validate().expect("a valid system");
        sys
    }

    /// The compiled row weight, constant offset and step weight against their sums over every
    /// placed row (`brute_word_weights`) on systems with flat rows only, blocks only and both;
    /// blocks whose counts and templates are and are not powers of two; every shift kind; index
    /// refs; and side weights that are general and unit.
    #[test]
    fn compiled_word_rows_match_the_written_out_sums() {
        let mut rng = XofRng::from_seed([0x77; 32]);
        let shapes: [(usize, usize, &[(usize, usize, usize)]); 7] = [
            (40, 13, &[]),
            (300, 0, &[(16, 4, 4)]),
            (300, 5, &[(7, 3, 5), (1, 2, 4), (33, 1, 8)]),
            (1000, 70, &[(64, 8, 6), (5, 5, 4)]),
            (2000, 1, &[(100, 3, 4), (3, 17, 9), (8, 1, 1)]),
            (90, 2, &[(2, 2, 4), (2, 2, 4)]),
            (5000, 0, &[(1000, 2, 3)]),
        ];
        let mut cases = 0;
        for (words, flat, blocks) in shapes {
            let sys = system(&mut rng, words, flat, blocks);
            let mut ev = WordRowsEval::new(&sys).expect("placed");
            assert_eq!(ev.row_vars(), sys.transparent_row_vars());
            for trial in 0..4 {
                let tau_i: Vec<BinExt> = (0..ev.row_vars()).map(|_| rand_ext(&mut rng)).collect();
                let r_j: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
                let r_i: Vec<BinExt> = (0..ev.row_vars()).map(|_| rand_ext(&mut rng)).collect();
                let rho_j: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
                let rho_w: Vec<BinExt> = (0..sys.transparent_word_vars()).map(|_| rand_ext(&mut rng)).collect();
                let sides = if trial == 3 { [BinExt::ZERO, BinExt::ONE, BinExt::ZERO] } else { [0; 3].map(|_| rand_ext(&mut rng)) };
                let (i_dot, konst, weight) = brute_word_weights(&sys, &tau_i, &r_i, &r_j, &rho_j, &rho_w, sides);
                assert_eq!(ev.row_dot(&tau_i, &r_i), Some(i_dot), "row dot: {words} {flat} {blocks:?}");
                assert_eq!(ev.step_weight(&r_j, &r_i, &rho_j, &rho_w, sides), Some(weight), "weight: {words} {flat} {blocks:?}");
                assert_eq!(ev.const_sum(&r_j, &r_i, sides), Some(konst), "const: {words} {flat} {blocks:?}");
                cases += 1;
            }
        }
        assert_eq!(cases, 28);
    }

    /// The words of one small system: two flat rows and a block of two instances with an affine
    /// and an index reference (written index first, as code `0`), over the shifts `Id`, `Sll(3)`,
    /// `Srl(4)` and `Rotr64(7)`.
    /// `Dsig.Verifier.WordRowsCWordsValue` holds the same literal and checks that `decode` reads it
    /// back as this system and that the compiled `wordsOk` accepts it: a check of one value.
    #[test]
    fn words_of_a_small_system_are_the_literal() {
        let lin = |terms: &[(usize, ShiftOp)], constant: u64| WordLin { terms: terms.to_vec(), constant };
        let mut sys = WordSystem::new(4);
        let mut blk = UniformWordBlock::new(2, 9, vec![WordBlockRef::Affine { off: 1, stride: 2 }, WordBlockRef::Index]);
        blk.push_lin(&lin(&[(0, ShiftOp::Srl(4))], 0), &lin(&[(1, ShiftOp::Id)], 0), &lin(&[], 1));
        sys.push_block(blk);
        sys.push_lin(&lin(&[(1, ShiftOp::Id)], 5), &lin(&[(2, ShiftOp::Sll(3))], 0), &lin(&[], 0));
        sys.push_lin(&lin(&[(0, ShiftOp::Rotr64(7))], 0), &lin(&[], 255), &lin(&[(3, ShiftOp::Id)], 0));
        sys.validate().expect("a valid system");
        #[rustfmt::skip]
        let lit: [u64; 65] = [
            4, 4, 2, 1, 9, 13, 38, 0, 0,
            0, 769, 1026, 1797,
            2, 17, 23, 30,
            5, 0, 0, 0, 255, 0,
            0, 1, 2, 2, 3, 3, 4,
            1, 0, 2, 1, 0, 3, 3, 0,
            2, 9, 2, 43, 49,
            1, 0, 0, 0, 1, 2,
            1, 53, 56, 59,
            0, 0, 1,
            0, 1, 2,
            0, 1, 0, 0, 0, 2,
        ];
        assert_eq!(words(&sys, 0), lit);
        let ev = WordRowsEval::<BinExt>::new(&sys).expect("placed");
        assert_eq!((ev.row_vars(), ev.word_vars()), (2, 2));
        // The same system with its affine reference numbered first: the compiled `wordsOk`
        // refuses the order (`WordRowsCWordsValue.affineFirst` is these words).
        let mut affine_first = lit;
        affine_first[43..49].copy_from_slice(&[0, 1, 2, 1, 0, 0]);
        affine_first[59..65].copy_from_slice(&[0, 0, 2, 0, 1, 0]);
        let mut arena = Arena::<BinExt>::for_statement(affine_first.to_vec());
        arena.reset([]);
        // SAFETY: as in `WordRowsEval::new`.
        assert_eq!(call(&mut arena, |cx| u64::from(unsafe { wr_words_ok(cx) })), 0);
    }

    /// A template term whose code names no reference of its block (a system `validate` refuses)
    /// is written so that the compiled `wordsOk` refuses the words, and the evaluator is `None`.
    #[test]
    fn a_template_code_past_its_references_is_refused() {
        let lin = |terms: &[(usize, ShiftOp)]| WordLin { terms: terms.to_vec(), constant: 0 };
        let mut sys = WordSystem::new(4);
        let mut blk = UniformWordBlock::new(2, 0, vec![WordBlockRef::Affine { off: 0, stride: 1 }]);
        blk.push_lin(&lin(&[(0, ShiftOp::Id)]), &lin(&[(1, ShiftOp::Id)]), &lin(&[]));
        sys.push_block(blk);
        assert!(sys.validate().is_err());
        assert!(WordRowsEval::<BinExt>::new(&sys).is_none());
    }

    /// A system shaped like a block-state EVM circuit's uniform blocks (300 blocks of 8 to 15
    /// instances, templates of 60 rows and about 270 terms over 200 codes, a quarter of them
    /// `.index`): the compiled step weight and constant offset against their sums over every placed
    /// row, the operations each called, the fastest of three passes of each, and the fastest of
    /// three runs of the whole receiver `WordRowsC.receive` (`WordAndCo`'s verifier after its
    /// header) on values that are not a proof, which it refuses after evaluating every check, in
    /// the transparent mode and in the hiding prover's replay (a `Recorder`), with that replay's
    /// operations on public and on carried values (run with `DSIG_THREADS=1`).
    #[test]
    #[ignore = "a timing"]
    fn uniform_blocks_word_rows_timed() {
        use crate::hidden::Plain;
        use std::time::Instant;
        let mut rng = XofRng::from_seed([0xe7; 32]);
        let shape: Vec<(usize, usize, usize)> = (0..300).map(|b| (8 + b % 8, 60, 200)).collect();
        let sys = system(&mut rng, 200_000, 0, &shape);
        let terms: usize = sys.blocks.iter().map(|b| b.terms.len()).sum();
        let refs: usize = sys.blocks.iter().map(|b| b.refs.len()).sum();
        let codes_x_terms: usize = sys.blocks.iter().map(|b| b.refs.len() * b.terms.len()).sum();
        println!(
            "uniform blocks: {} blocks, {} template terms, {} refs, sum of refs x terms {}, row vars {}, word vars {}; threads {}",
            sys.blocks.len(),
            terms,
            refs,
            codes_x_terms,
            sys.transparent_row_vars(),
            sys.transparent_word_vars(),
            dsig_field::par::threads(),
        );
        let fastest = |f: &mut dyn FnMut()| {
            (0..3)
                .map(|_| {
                    let t0 = Instant::now();
                    f();
                    t0.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min)
        };
        let mut ev = WordRowsEval::new(&sys).expect("placed");
        let r_j: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
        let r_i: Vec<BinExt> = (0..ev.row_vars()).map(|_| rand_ext(&mut rng)).collect();
        let rho_j: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
        let rho_w: Vec<BinExt> = (0..ev.word_vars()).map(|_| rand_ext(&mut rng)).collect();
        let tau_i: Vec<BinExt> = (0..ev.row_vars()).map(|_| rand_ext(&mut rng)).collect();
        let gamma = rand_ext(&mut rng);
        let sides = [BinExt::ONE, gamma, gamma * gamma];
        let (_, konst, weight) = brute_word_weights(&sys, &tau_i, &r_i, &r_j, &rho_j, &rho_w, sides);
        *ev.counts() = Default::default();
        assert_eq!(ev.step_weight(&r_j, &r_i, &rho_j, &rho_w, sides), Some(weight));
        println!("compiled step weight: {:?}", *ev.counts());
        *ev.counts() = Default::default();
        assert_eq!(ev.const_sum(&r_j, &r_i, sides), Some(konst));
        println!("compiled constant offset: {:?}", *ev.counts());
        let step = fastest(&mut || {
            std::hint::black_box(ev.step_weight(&r_j, &r_i, &rho_j, &rho_w, sides));
        });
        let konst_ms = fastest(&mut || {
            std::hint::black_box(ev.const_sum(&r_j, &r_i, sides));
        });
        let outer = 6 + ev.row_vars();
        let sent: Vec<BinExt> = (0..3 * outer + 3 + 2 * (6 + ev.word_vars()) + 1).map(|_| rand_ext(&mut rng)).collect();
        let recv = fastest(&mut || {
            let mut tx = BinTranscript::new(b"uniform-blocks-word-rows-timed");
            assert!(receive(&mut Plain, &mut tx, &sys, &WordSystem::new(sys.word_count), 0, LABELS, &sent).is_none());
        });
        // The hiding prover's replay of the same receiver: its values carried by a recorder.
        let shape = crate::hidden::HiddenShape { sends: sent.len(), products: 1 };
        let pads: Vec<BinExt> = (0..shape.slots()).map(|_| rand_ext(&mut rng)).collect();
        let words = words(&sys, 0);
        let replay = |count: bool| {
            let mut rec = crate::hidden::Recorder::prover(0, shape, &pads);
            let mut tx = BinTranscript::new(b"uniform-blocks-word-rows-timed");
            let mut arena = RecvArena::new(&mut rec, &mut tx, LABELS, &sent, &words);
            arena.set_point([]);
            // SAFETY: as in `receive`.
            std::hint::black_box(call(&mut arena, |cx| unsafe { wr_receive(cx, 0) }));
            if count {
                println!("hiding replay: {} operations on public values, {} on carried ones", arena.public_ops, arena.carried_ops);
            }
        };
        replay(true);
        let hidden = fastest(&mut || replay(false));
        println!(
            "compiled: step weight {step:.3} ms, constant offset {konst_ms:.3} ms, whole receive {recv:.3} ms, its hiding replay {hidden:.3} ms"
        );
    }

    /// A block's affine reference sum `Σ_{k < count} eq(z, k) · eq(w, base + k · stride)` as
    /// `blockRefs` takes it, the compiled carry automaton (`WiringC.strideSum`): the arena
    /// operations of the native run per reference, over 50 references at random bases, for 12, 18
    /// and 22 word variables, 1 to 16 instances and strides 1, 3, 6 and 64. The direct sum
    /// `sumEq count zb K (k ↦ eq(w, base + k · stride))` makes `count` `eq` and `count`
    /// `add_eq_mul` calls and one push by its definition; the products each records in the
    /// recording instance are in `WordRowsC`'s module doc.
    #[test]
    #[ignore = "a measurement: prints the operations per reference"]
    fn affine_ref_sum_operations() {
        let mut rng = XofRng::from_seed([0x5e; 32]);
        for wv in [12u64, 18, 22] {
            for stride in [1u64, 3, 6, 64] {
                let mut line = format!("wv {wv} stride {stride}:");
                for count in 1u64..=16 {
                    let k = if count <= 1 { 0 } else { 64 - (count - 1).leading_zeros() as u64 };
                    let mut arena = Arena::for_statement(vec![]);
                    arena.reset((0..4 + wv).map(|_| rand_ext(&mut rng)));
                    let room = (1u64 << wv) - (count - 1) * stride;
                    arena.counts = Default::default();
                    let mut t = 0;
                    for _ in 0..50 {
                        let base = rng.next_u64() % room;
                        t = crate::wiring_lean::stride_sum(&mut arena, t, 0, k, 4, wv, base, stride, count);
                    }
                    assert!(!arena.failed);
                    let c = arena.counts;
                    let ops = c.mul + c.add + c.eq + c.push + c.get + c.word + c.is_zero + c.add_eq_mul;
                    line += &format!(" {count}:{}/{}", ops / 50, c.mul / 50);
                }
                println!("{line}");
            }
        }
    }

    /// The bank step's word system (`SOLANA_STEP_DIR`, `$SOLANA_STEP_STEM.slcl`, default
    /// `solana_bank_step`): the compiled weights against their sums
    /// over every placed row at random points, the operations the compiled code called, and the
    /// fastest of five passes of each (run with `DSIG_THREADS=1`).
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
    fn bank_step_word_rows_timed() {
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
        let sys = circuit.word_system();
        let flat_terms = sys.row_offs.last().copied().unwrap_or(0);
        let block_terms: usize = sys.blocks.iter().map(|b| b.terms.len()).sum();
        let block_rows: usize = sys.blocks.iter().map(|b| b.total_rows()).sum();
        println!(
            "bank step word system: {} words, {} flat rows ({} terms), {} blocks ({} template terms, {} rows), row vars {}, word vars {}; threads {}",
            sys.word_count,
            sys.consts.len(),
            flat_terms,
            sys.blocks.len(),
            block_terms,
            block_rows,
            sys.transparent_row_vars(),
            sys.transparent_word_vars(),
            dsig_field::par::threads(),
        );
        let fastest = |f: &mut dyn FnMut()| {
            (0..5)
                .map(|_| {
                    let t0 = Instant::now();
                    f();
                    t0.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min)
        };
        let build = fastest(&mut || {
            std::hint::black_box(WordRowsEval::<BinExt>::new(sys));
        });
        let mut ev = WordRowsEval::new(sys).expect("placed");
        assert_eq!(ev.row_vars(), sys.transparent_row_vars());
        let mut rng = XofRng::from_seed([0xb5; 32]);
        let tau_i: Vec<BinExt> = (0..ev.row_vars()).map(|_| rand_ext(&mut rng)).collect();
        let r_j: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
        let r_i: Vec<BinExt> = (0..ev.row_vars()).map(|_| rand_ext(&mut rng)).collect();
        let rho_j: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
        let rho_w: Vec<BinExt> = (0..sys.transparent_word_vars()).map(|_| rand_ext(&mut rng)).collect();
        let gamma = rand_ext(&mut rng);
        let sides = [BinExt::ONE, gamma, gamma * gamma];
        let (i_dot, konst, weight) = brute_word_weights(sys, &tau_i, &r_i, &r_j, &rho_j, &rho_w, sides);
        *ev.counts() = Default::default();
        assert_eq!(ev.step_weight(&r_j, &r_i, &rho_j, &rho_w, sides), Some(weight));
        println!("compiled step weight: {:?}", *ev.counts());
        *ev.counts() = Default::default();
        assert_eq!(ev.const_sum(&r_j, &r_i, sides), Some(konst));
        println!("compiled constant offset: {:?}", *ev.counts());
        *ev.counts() = Default::default();
        assert_eq!(ev.row_dot(&tau_i, &r_i), Some(i_dot));
        println!("compiled row weight: {:?}", *ev.counts());
        let before = dsig_field::traffic::snapshot();
        ev.step_weight(&r_j, &r_i, &rho_j, &rho_w, sides);
        ev.const_sum(&r_j, &r_i, sides);
        ev.row_dot(&tau_i, &r_i);
        println!("step weight, constant offset and row weight, once: {}", dsig_field::traffic::snapshot().since(before));
        let compiled_w = fastest(&mut || {
            std::hint::black_box(ev.step_weight(&r_j, &r_i, &rho_j, &rho_w, sides));
        });
        let compiled_c = fastest(&mut || {
            std::hint::black_box(ev.const_sum(&r_j, &r_i, sides));
        });
        let compiled_d = fastest(&mut || {
            std::hint::black_box(ev.row_dot(&tau_i, &r_i));
        });
        println!(
            "compiled: evaluator built {build:.3} ms, step weight {compiled_w:.3} ms, constant offset {compiled_c:.3} ms, row weight {compiled_d:.3} ms"
        );
    }
}
