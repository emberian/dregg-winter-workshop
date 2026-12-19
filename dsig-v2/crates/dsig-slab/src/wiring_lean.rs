//! The wiring verifier: the Lean definitions compiled to C
//! (`dsig-v2/lean/Dsig/Verifier/WiringC.lean`, linked by `build.rs`). [`receive`] runs
//! `WiringC.receive`, the whole receiver after the statement's header (`Wiring::verify_bound`):
//! it draws the `mu` challenges, receives the block shares, checks the target, runs every touched
//! block's rounds and checks its final claim against `W~` at the block's point; a failed
//! evaluation is a refusal. The prover draws the same challenges through [`Arena::mu`], and the
//! tests evaluate the weight and the target alone ([`Arena::weight`], [`Arena::target`]).
//! `Dsig.Verifier.WiringCEval` proves the compiled `muOf`, target and weight equal to
//! `Dsig.Verifier.WiringSpec`'s for words that satisfy `WordsOk` and decode to a wiring with `ok`:
//! the compiled `WiringC.wordsOk` ([`words_ok`], `sw_words_ok`) decides `WordsOk`
//! (`Dsig.Verifier.WiringCWordsOk.wordsOk_iff`) and runs in `Wiring::check_evaluable` and
//! [`WiringWeight::new`]; `Wiring::validate_bounds` checks `ok`'s bounds in Rust.
//! `Dsig.Verifier.WiringCRun.receive_model` says what the receiver's verdict means (the target
//! check and every block's last claim equal to its value times `W~` at `r ‖ ρ_B ‖ bits(sel_B)`),
//! and `Dsig.Verifier.WiringCRunSound.receive_sound` bounds, over the challenges it draws, the
//! runs that accept with every returned claim true of a table the wiring fails on.
//!
//! What binds the words to the transcript today: the receiver absorbs
//! `Wiring::bind_explicit`'s byte string of the nine lists (the flat lists' bytes for a flat
//! wiring; for a generated one, the 32-byte statement key from which it derives the lists) before
//! the compiled receiver runs, and the evaluator reads [`words`], built by Rust from the same
//! `Wiring` value. Both are functions of that one value, but nothing proved relates the absorbed
//! bytes to the evaluated words. The intended end is that the transcript absorbs exactly the
//! words the evaluator reads, so that "it evaluates what it absorbed" holds by construction; that
//! changes proof bytes and the semantic VM's child-verifier book
//! (`panzk/lean/PanZk/Zkvm/TransparentWiring.lean`, `compactBytes`, and its fixture), and is that
//! lane's change.
//!
//! The compiled code works on `u64` handles and on tokens of a scratch list; this module supplies
//! the operations it calls (`sw_mul`, `sw_add`, `sw_zero`, `sw_one`, `sw_is_zero`, `sw_coord`,
//! `sw_eq`, `sw_word`, `sw_push`, `sw_get`, the fused `sw_add_eq_mul`, and the receiver's
//! `sw_recv`, `sw_draw`, `sw_assert_zero`) over one of two arenas behind the address the code
//! carries: the evaluator's [`crate::lean_arena::Arena`] (whose module documentation states what
//! the evaluator's operations must do for `Dsig.Verifier.WiringCSound`'s model to describe a run;
//! it has no transcript, and a receiver operation fails the evaluation), and for the receiver the
//! multiplier's [`crate::intmul_lean::Arena`] in the mode of an [`Algebra`], whose kernel contract
//! is `crate::intmul_lean`'s, with `coord(i)` the `i`-th challenge drawn, `eq(b, n, i)` read on
//! them and the labels of [`LABELS`].
//!
//! What a hiding run ([`crate::hidden::Recorder`]) carries, in order: the touched blocks' shares
//! (message 0, one recv of all of them), then per block in cover order its rounds' `[c0, c2]`
//! (message 1) and its value (message 2); the [`crate::wiring::WiringProof`] bytes hold the same
//! values part by part. The checks are, in order, `target + sum of shares` and then each block's
//! last claim against its value times `W~`, once every block is received. `W~` and the
//! target are public, so no product: the hidden proof's products, cross terms and opened values
//! are empty. This is the order the Rust receiver had before `WiringC.receive` replaced it (the
//! rounds between the checks record no query).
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
use crate::wiring::{CopyFamily, Wiring};

unsafe extern "C" {
    #[cfg(test)]
    fn sw_strided_side(
        cx: u64, t: u64, rkb: u64, k: u64, rbb: u64, b: u64, wb: u64, n: u64, start: u64, stride: u64, count: u64, width: u64,
    ) -> u64;
    fn sw_wiring_mu(cx: u64) -> u64;
    fn sw_words_ok(cx: u64) -> u8;
    fn sw_wiring_weight(cx: u64, t: u64, mu: u64, n: u64) -> u64;
    #[cfg(test)]
    fn sw_wiring_target(cx: u64, t: u64, mu: u64) -> u64;
    fn sw_wiring_receive(cx: u64, t: u64, bw: u64, nb: u64) -> u64;
    fn sw_stride_sum(cx: u64, t: u64, zb: u64, k: u64, wb: u64, n: u64, base: u64, stride: u64, count: u64) -> u64;
}

/// The compiled `WiringC.strideSum` on the evaluation `ops`, for another compiled module whose
/// scratch list is that evaluation's (`WordRowsC.Ops.strideSum`, over either arena): the `sw_*`
/// operations it calls take the address [`call`] makes.
#[allow(clippy::too_many_arguments)]
pub(crate) fn stride_sum(ops: &mut dyn SwOps, t: u64, zb: u64, k: u64, wb: u64, n: u64, base: u64, stride: u64, count: u64) -> u64 {
    // SAFETY: the compiled code reaches `ops` only through the `sw_*` operations, each given
    // the address `call` passes, for the duration of this call.
    call(ops, |cx| unsafe { sw_stride_sum(cx, t, zb, k, wb, n, base, stride, count) })
}

/// The messages of `WiringC.receive` by tag: the block shares (`0`), the rounds `[c0, c2]` (`1`)
/// and each block's value (`2`), all carried by the mode.
pub(crate) const LABELS: Labels = &[
    Some((crate::wiring::LABEL_PARTS, false)),
    Some((crate::wiring::LABEL_ROUND, false)),
    Some((crate::wiring::LABEL_VALUE, false)),
];

/// The operations of one evaluation, behind the address the compiled code carries: the
/// wiring's (`sw_*`) and the word rows' (`wr_*`, `crate::word_rows_lean`). `node` and `inv` are
/// the word-row receiver's (`Field::domain_node`, the inverse of a public value).
pub(crate) trait SwOps {
    fn op_mul(&mut self, a: u64, b: u64) -> u64;
    fn op_add(&mut self, a: u64, b: u64) -> u64;
    fn op_is_zero(&mut self, h: u64) -> u8;
    fn op_zero(&mut self) -> u64;
    fn op_one(&mut self) -> u64;
    fn op_coord(&mut self, i: u64) -> u64;
    fn op_eq(&mut self, b: u64, n: u64, i: u64) -> u64;
    fn op_word(&mut self, i: u64) -> u64;
    fn op_push(&mut self, tk: u64, h: u64) -> u64;
    fn op_get(&mut self, tk: u64, i: u64) -> u64;
    fn op_add_eq_mul(&mut self, a: u64, h: u64, b: u64, n: u64, i: u64) -> u64;
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64;
    fn op_draw(&mut self, tk: u64) -> u64;
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64;
    fn op_node(&mut self, i: u64) -> u64;
    fn op_inv(&mut self, h: u64) -> u64;
}

impl<E: ChallengeField> SwOps for Arena<E> {
    fn op_mul(&mut self, a: u64, b: u64) -> u64 {
        Arena::op_mul(self, a, b)
    }
    fn op_add(&mut self, a: u64, b: u64) -> u64 {
        Arena::op_add(self, a, b)
    }
    fn op_is_zero(&mut self, h: u64) -> u8 {
        Arena::op_is_zero(self, h)
    }
    fn op_zero(&mut self) -> u64 {
        Arena::op_zero(self)
    }
    fn op_one(&mut self) -> u64 {
        Arena::op_one(self)
    }
    fn op_coord(&mut self, i: u64) -> u64 {
        Arena::op_coord(self, i)
    }
    fn op_eq(&mut self, b: u64, n: u64, i: u64) -> u64 {
        Arena::op_eq(self, b, n, i)
    }
    fn op_word(&mut self, i: u64) -> u64 {
        Arena::op_word(self, i)
    }
    fn op_push(&mut self, tk: u64, h: u64) -> u64 {
        Arena::op_push(self, tk, h)
    }
    fn op_get(&mut self, tk: u64, i: u64) -> u64 {
        Arena::op_get(self, tk, i)
    }
    fn op_add_eq_mul(&mut self, a: u64, h: u64, b: u64, n: u64, i: u64) -> u64 {
        Arena::op_add_eq_mul(self, a, h, b, n, i)
    }
    fn op_recv(&mut self, tk: u64, _tag: u64, _k: u64) -> u64 {
        self.failed = true;
        tk
    }
    fn op_draw(&mut self, tk: u64) -> u64 {
        self.failed = true;
        tk
    }
    fn op_assert_zero(&mut self, tk: u64, _h: u64) -> u64 {
        self.failed = true;
        tk
    }
    fn op_node(&mut self, _i: u64) -> u64 {
        self.failed = true;
        self.op_zero()
    }
    fn op_inv(&mut self, _h: u64) -> u64 {
        self.failed = true;
        self.op_zero()
    }
}

impl<E: MulField, A: Algebra<E>> SwOps for RecvArena<'_, A, E> {
    fn op_mul(&mut self, a: u64, b: u64) -> u64 {
        self.mul(a, b)
    }
    fn op_add(&mut self, a: u64, b: u64) -> u64 {
        self.add(a, b)
    }
    fn op_is_zero(&mut self, h: u64) -> u8 {
        self.is_zero(h)
    }
    fn op_zero(&mut self) -> u64 {
        crate::intmul_lean::ZERO_H
    }
    fn op_one(&mut self) -> u64 {
        crate::intmul_lean::ONE_H
    }
    fn op_coord(&mut self, i: u64) -> u64 {
        self.coord(i)
    }
    fn op_eq(&mut self, b: u64, n: u64, i: u64) -> u64 {
        self.coord_eq(b, n, i)
    }
    fn op_word(&mut self, i: u64) -> u64 {
        self.word(i)
    }
    fn op_push(&mut self, tk: u64, h: u64) -> u64 {
        self.push(tk, h)
    }
    fn op_get(&mut self, tk: u64, i: u64) -> u64 {
        self.entry(tk, i)
    }
    fn op_add_eq_mul(&mut self, a: u64, h: u64, b: u64, n: u64, i: u64) -> u64 {
        self.add_eq_mul(a, h, b, n, i)
    }
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64 {
        self.recv(tk, tag, k)
    }
    fn op_draw(&mut self, tk: u64) -> u64 {
        self.draw(tk)
    }
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64 {
        self.assert_zero(tk, h)
    }
    fn op_node(&mut self, i: u64) -> u64 {
        self.pubv(E::domain_node(i))
    }
    fn op_inv(&mut self, h: u64) -> u64 {
        let x = self.public(h);
        self.pubv(x.inverse())
    }
}

/// Run `f` with the address the operations below take as `cx`.
pub(crate) fn call(ops: &mut dyn SwOps, f: impl FnOnce(u64) -> u64) -> u64 {
    let mut ops: &mut dyn SwOps = ops;
    let cx = &mut ops as *mut &mut dyn SwOps as usize as u64;
    f(cx)
}

/// The operations an evaluation's compiled code was given.
///
/// # Safety
/// `cx` is the address [`call`] passed for the duration of its call into the compiled code, and
/// nothing else borrows the arena meanwhile.
pub(crate) unsafe fn ops<'b>(cx: u64) -> &'b mut dyn SwOps {
    unsafe { &mut **(cx as usize as *mut &mut dyn SwOps) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_mul(a, b)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_add(a, b)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_is_zero(cx: u64, h: u64) -> u8 {
    unsafe { ops(cx) }.op_is_zero(h)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_zero(cx: u64) -> u64 {
    unsafe { ops(cx) }.op_zero()
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_one(cx: u64) -> u64 {
    unsafe { ops(cx) }.op_one()
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_coord(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_coord(i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_eq(cx: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_eq(b, n, i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_word(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_word(i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_push(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_push(t, h)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_get(cx: u64, t: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_get(t, i)
}
/// `a + h * eq(b, n, i)` (`WiringC.Ops.addEqMul`) as one value.
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_add_eq_mul(cx: u64, a: u64, h: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_add_eq_mul(a, h, b, n, i)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_recv(cx: u64, t: u64, tag: u64, k: u64) -> u64 {
    unsafe { ops(cx) }.op_recv(t, tag, k)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_draw(cx: u64, t: u64) -> u64 {
    unsafe { ops(cx) }.op_draw(t)
}
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_assert_zero(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_assert_zero(t, h)
}

/// Run `WiringC.receive` on `words` (the statement's [`words`], then from word `bw` each of the
/// `blocks` touched blocks as its offset and variables) and the proof's values `sent` (the block
/// shares, then per block its rounds' `[c0, c2]` and its value), absorbing and drawing on `tx` in
/// the mode of `alg`. The point it drew (`r`, then each block's challenges) and each block's value
/// as the mode carries it; `None` when the evaluation failed: words or blocks the code refuses, a
/// check that did not hold, a proof of too few or too many values.
pub(crate) fn receive<E: MulField, A: Algebra<E>>(
    alg: &mut A,
    tx: &mut BinTranscript,
    words: &[u64],
    bw: usize,
    blocks: usize,
    sent: &[E],
) -> Option<(Vec<E>, Vec<A::V>)> {
    receive_on(&mut RecvArena::new(alg, tx, LABELS, sent, words), bw, blocks)
}

/// [`receive`] on an arena already made of the mode, transcript, labels [`LABELS`], values and
/// words; the caller may read the arena's counts afterwards (tests).
pub(crate) fn receive_on<E: MulField, A: Algebra<E>>(arena: &mut RecvArena<'_, A, E>, bw: usize, blocks: usize) -> Option<(Vec<E>, Vec<A::V>)> {
    let t = receive_raw(arena, &[], bw as u64, blocks as u64);
    if arena.failed() || !arena.all_received() || t != arena.scratch().len() as u64 || (t as usize) < blocks {
        return None;
    }
    let handles = arena.scratch()[t as usize - blocks..].to_vec();
    let values: Vec<A::V> = handles.into_iter().map(|h| arena.carried(h)).collect();
    let point = arena.point().to_vec();
    (!arena.failed()).then_some((point, values))
}

/// `WiringC.receive t bw nb` (`sw_wiring_receive`) on `arena`, from an empty scratch list and
/// point, `bw` the statement words before the block list and `nb` the blocks: the token after it.
/// The flat verifier's run of the wiring (`crate::flat_lean::Receive`).
pub(crate) fn receive_raw<A: Algebra<E>, E: MulField>(arena: &mut RecvArena<'_, A, E>, _words: &[u64], bw: u64, nb: u64) -> u64 {
    arena.set_point([]);
    // SAFETY: the compiled code reaches the arena only through the operations above, each given
    // `cx`; the arena is not otherwise used until the call returns.
    call(arena, |cx| unsafe { sw_wiring_receive(cx, 0, bw, nb) })
}

/// `sum_{k < count} sum_{b < width} eq(r_k, k) eq(r_b, b) eq(rho, start + k stride + b)`
/// (`Dsig.Verifier.WiringSums.stridedSide`), by the compiled `WiringC.stridedSide`; `None` when
/// the point has more than 64 coordinates in `rho` or the evaluation failed.
#[cfg(test)]
pub(crate) fn strided_side(
    arena: &mut Arena,
    r_k: &[BinExt],
    count: usize,
    r_b: &[BinExt],
    width: usize,
    rho: &[BinExt],
    start: usize,
    stride: usize,
) -> Option<BinExt> {
    if rho.len() > 64 {
        return None;
    }
    arena.reset(r_k.iter().chain(r_b).chain(rho).copied());
    let (k, b, n) = (r_k.len() as u64, r_b.len() as u64, rho.len() as u64);
    // SAFETY: the compiled code reaches the arena only through the operations above, each given
    // `cx`; `arena` is not otherwise used until the call returns.
    let t = call(arena, |cx| unsafe {
        sw_strided_side(cx, 0, 0, k, k, b, k + b, n, start as u64, stride as u64, count as u64, width as u64)
    });
    arena.result(t)
}

/// The family tables a statement asks for (`Dsig.Verifier.WiringCEncode.famPairs`): per family and
/// per port whose stride is a power of two `2^e`, the pair `(6 + pv, gs + e)` (the diagonal table of
/// the index coordinates from `6 + pv` against the table point's from `gs + e`), without repeats,
/// in order of first appearance. A pair is a hint the compiled evaluator checks before it reads the
/// table (`WiringC.famPort`): no value depends on it.
pub(crate) fn fam_pairs(families: &[CopyFamily]) -> Vec<(u64, u64)> {
    let mut out: Vec<(u64, u64)> = Vec::new();
    for f in families {
        let zb = 6 + f.port_vars() as u64;
        for &(_, stride) in &f.ports {
            if stride.is_power_of_two() {
                let pair = (zb, (f.gs + stride.trailing_zeros() as usize) as u64);
                if !out.contains(&pair) {
                    out.push(pair);
                }
            }
        }
    }
    out
}

/// The words of a wiring statement, `Dsig.Verifier.WiringCEncode.encode` (`WiringC`'s module doc
/// fixes the layout): `bit_vars`, the nine counts, the records list after list, the family count,
/// the family tables' pairs ([`fam_pairs`]), the family records `[n, w, gs, gd, d0, pq, P, at]`,
/// then every slice's values and every family's ports `(off, stride)`. What the compiled evaluator
/// reads through `sw_word`, and what `Dsig.Verifier.WiringCWords.decode` reads back as the `Wiring`
/// of `Dsig.Verifier.WiringSpec` (`WiringCEncode.decode_encode`).
pub(crate) fn words(w: &Wiring, bit_vars: usize) -> Vec<u64> {
    let counts = [
        w.equal.len(),
        w.fixed.len(),
        w.word_copies.len(),
        w.fixed_words.len(),
        w.subword_copies.len(),
        w.subword_fixed.len(),
        w.strided_copies.len(),
        w.strided_zeros.len(),
        w.fixed_word_slices.len(),
    ];
    let records = 2 * (counts[0] + counts[1] + counts[2] + counts[3]) + 3 * (counts[4] + counts[5]) + 6 * counts[6] + 4 * (counts[7] + counts[8]);
    let pairs = fam_pairs(&w.families);
    let values: usize = w.fixed_word_slices.iter().map(|s| s.values.len()).sum();
    let ports: usize = w.families.iter().map(|f| 2 * f.ports.len()).sum();
    let val_start = 10 + records + 2 + 2 * pairs.len() + 8 * w.families.len();
    let mut out = Vec::with_capacity(val_start + values + ports);
    out.push(bit_vars as u64);
    out.extend(counts.iter().map(|&c| c as u64));
    out.extend(w.equal.iter().flat_map(|&(p, q)| [p as u64, q as u64]));
    out.extend(w.fixed.iter().flat_map(|&(p, c)| [p as u64, c as u64]));
    out.extend(w.word_copies.iter().flat_map(|&(p, q)| [p as u64, q as u64]));
    out.extend(w.fixed_words.iter().flat_map(|&(p, v)| [p as u64, v]));
    out.extend(w.subword_copies.iter().flat_map(|&(p, q, len)| [p as u64, q as u64, len as u64]));
    out.extend(w.subword_fixed.iter().flat_map(|&(p, v, len)| [p as u64, v, len as u64]));
    out.extend(
        w.strided_copies.iter().flat_map(|s| [s.src_bit, s.src_stride, s.dst_bit, s.dst_stride, s.count, s.bit_width].map(|x| x as u64)),
    );
    out.extend(w.strided_zeros.iter().flat_map(|s| [s.start_bit, s.stride, s.count, s.bit_width].map(|x| x as u64)));
    let mut at = val_start;
    for s in &w.fixed_word_slices {
        out.extend([s.start_bit as u64, s.stride_words as u64, s.values.len() as u64, at as u64]);
        at += s.values.len();
    }
    debug_assert_eq!(out.len(), 10 + records);
    out.extend([w.families.len() as u64, pairs.len() as u64]);
    out.extend(pairs.iter().flat_map(|&(z, x)| [z, x]));
    for f in &w.families {
        out.extend([f.n, f.w, f.gs, f.gd, f.d0, f.pq, f.ports.len(), at].map(|x| x as u64));
        at += 2 * f.ports.len();
    }
    debug_assert_eq!(out.len(), val_start);
    out.extend(w.fixed_word_slices.iter().flat_map(|s| s.values.iter().copied()));
    out.extend(w.families.iter().flat_map(|f| f.ports.iter().flat_map(|&(off, stride)| [off as u64, stride as u64])));
    out
}

/// Whether the compiled evaluator reads the statement words `words` exactly: the compiled
/// `WiringC.wordsOk`, which accepts exactly the words that satisfy `WiringCWords.WordsOk`
/// (`WiringCWordsOk.wordsOk_iff`), the hypothesis of every theorem about the compiled wiring code.
pub(crate) fn words_ok(words: Vec<u64>) -> bool {
    Arena::<BinExt>::for_statement(words).words_ok()
}

impl<E: ChallengeField> Arena<E> {
    /// The compiled `WiringC.wordsOk` on the statement's words ([`words_ok`]).
    pub(crate) fn words_ok(&mut self) -> bool {
        self.reset([]);
        // SAFETY: as in `receive`.
        let ok = call(self, |cx| u64::from(unsafe { sw_words_ok(cx) }));
        ok == 1 && !self.failed
    }

    /// The number of challenges the statement's wiring draws (`WiringC.muOf`,
    /// `WiringSpec.Wiring.mu`); `None` when its blocks cannot be placed.
    pub(crate) fn mu(&mut self) -> Option<usize> {
        self.reset([]);
        // SAFETY: as in `receive`.
        let mu = call(self, |cx| unsafe { sw_wiring_mu(cx) });
        (mu < 64).then_some(mu as usize)
    }

    /// `W~(rho)` at the constraint point `r` (`WiringC.evalAt false`,
    /// `WiringSpec.Wiring.weightAt`); `None` when `r` is not `mu` challenges, `rho` has more
    /// than 64 coordinates or the evaluation failed.
    pub(crate) fn weight(&mut self, mu: usize, r: &[E], rho: &[E]) -> Option<E> {
        if r.len() != mu || rho.len() > 64 {
            return None;
        }
        self.reset(r.iter().chain(rho).copied());
        // SAFETY: as in `receive`.
        let t = call(self, |cx| unsafe { sw_wiring_weight(cx, 0, mu as u64, rho.len() as u64) });
        self.result(t)
    }

    /// The target at the constraint point `r` (`WiringC.evalAt true`,
    /// `WiringSpec.Wiring.target`).
    #[cfg(test)]
    pub(crate) fn target(&mut self, mu: usize, r: &[E]) -> Option<E> {
        if r.len() != mu {
            return None;
        }
        self.reset(r.iter().copied());
        // SAFETY: as in `receive`.
        let t = call(self, |cx| unsafe { sw_wiring_target(cx, 0, mu as u64) });
        self.result(t)
    }
}

/// The weight `W~` of one wiring statement, the compiled evaluator `WiringC.evalAt false`
/// (`WiringC.wiringWeightC`) that the wiring's receiver checks each block's last claim with:
/// `WiringCEval.evalAt_weight_eq` makes it `WiringSpec.Wiring.weightAt` for words that satisfy
/// `WordsOk`. It is read at a whole point `r ‖ ρ`: the statement's `mu` challenges, then the
/// table's `n` coordinates (a block's challenges, then its selector bits). A verified cycle leaf
/// carries one block's evaluation as a claim, which the cycle's final receiver decides by calling
/// this (`dsig_sheetpan`'s `Deferred`).
pub struct WiringWeight {
    arena: std::sync::Mutex<Arena>,
    mu: usize,
    n: usize,
}

impl WiringWeight {
    /// The weight of the statement whose words are `words` (a [`crate::slab_circuit::ReceiverRun`]'s
    /// or [`Wiring::receiver_statement`]'s); `None` when the compiled `wordsOk` refuses its words
    /// (`WiringCWords.WordsOk`, the hypothesis of `WiringCEval.evalAt_weight_eq`), its blocks
    /// cannot be placed or its table has 64 variables or more (`WiringC.recvOk`).
    pub fn new(words: Vec<u64>) -> Option<Self> {
        let n = *words.first()?;
        let mut arena = Arena::for_statement(words);
        if !arena.words_ok() {
            return None;
        }
        let mu = arena.mu()?;
        (n < 64).then(|| Self { arena: std::sync::Mutex::new(arena), mu, n: n as usize })
    }

    /// The challenges `r` the statement draws first (`WiringC.muOf`).
    pub fn mu(&self) -> usize {
        self.mu
    }

    /// The table's variables (statement word 0).
    pub fn table_vars(&self) -> usize {
        self.n
    }

    /// `W~(r ‖ ρ)` at `point = r ‖ ρ` of `mu + n` coordinates; `None` for another length or a
    /// failed evaluation.
    pub fn at(&self, point: &[BinExt]) -> Option<BinExt> {
        if point.len() != self.mu + self.n {
            return None;
        }
        let mut arena = self.arena.lock().ok()?;
        arena.weight(self.mu, &point[..self.mu], &point[self.mu..])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::poly::{eq_at_index, eq_table};
    use dsig_field::rng::XofRng;

    fn ceil_log2(n: usize) -> usize {
        n.max(1).next_power_of_two().trailing_zeros() as usize
    }

    /// The compiled strided side against the sum it is named for, term by term, on strides with
    /// and without a power-of-two factor, runs that stay in a block and runs that cross into the
    /// next, and counts that are and are not powers of two.
    #[test]
    fn compiled_strided_side_is_the_plain_sum() {
        let mut rng = XofRng::from_seed([0x5a; 32]);
        let mut rand = |n: usize| -> Vec<BinExt> {
            (0..n).map(|_| BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())))).collect()
        };
        let mut arena = Arena::default();
        let mut cases = 0;
        for width in [1usize, 2, 3, 5, 8, 13, 16, 64, 100] {
            for stride in [0usize, 1, 3, 7, 16, 48, 64, 128, 192, 320, 1024, 3 << 9] {
                for count in [1usize, 2, 3, 5, 8, 13] {
                    for start in [0usize, 1, 7, 60, 63, 64, 100, 127, 4096 + 33] {
                        let (r_k, r_b) = (rand(ceil_log2(count)), rand(ceil_log2(width)));
                        let rho = rand(ceil_log2(start + (count - 1) * stride + width) + 1);
                        let (ek, eb) = (eq_table(&r_k), eq_table(&r_b));
                        let mut want = BinExt::ZERO;
                        for k in 0..count {
                            for b in 0..width {
                                want ^= ek[k] * eb[b] * eq_at_index(&rho, start + k * stride + b);
                            }
                        }
                        let got = strided_side(&mut arena, &r_k, count, &r_b, width, &rho, start, stride);
                        assert_eq!(got, Some(want), "width {width} stride {stride} count {count} start {start}");
                        cases += 1;
                    }
                }
            }
        }
        assert_eq!(cases, 9 * 12 * 6 * 9);
    }

    /// [`words`] is Lean's `WiringCEncode.encode` on the two keys that module pins with `#guard`:
    /// `WiringSpec.exampleKey` and `WiringCEncode.famKey` (one word copy, a slice of two values, two
    /// families with broadcast, power-of-two and unit strides).
    #[test]
    fn words_are_lean_encode() {
        use crate::wiring::{CopyFamily, FixedWordSlice, StridedCopy};
        let example = Wiring {
            equal: vec![(1, 2), (3, 4), (5, 6)],
            word_copies: vec![(1, 2)],
            strided_copies: vec![StridedCopy { src_bit: 0, src_stride: 64, dst_bit: 1024, dst_stride: 64, count: 4, bit_width: 64 }],
            ..Wiring::default()
        };
        assert_eq!(words(&example, 12), [12, 3, 0, 1, 0, 0, 0, 1, 0, 0, 1, 2, 3, 4, 5, 6, 1, 2, 0, 64, 1024, 64, 4, 64, 0, 0]);
        let fam = Wiring {
            word_copies: vec![(1, 2)],
            fixed_word_slices: vec![FixedWordSlice { start_bit: 640, stride_words: 1, values: vec![5, 7] }],
            families: vec![
                CopyFamily { n: 3, w: 32, gs: 5, gd: 6, ports: vec![(4, 0), (8, 2), (12, 4)], d0: 40, pq: 2 },
                CopyFamily { n: 2, w: 64, gs: 6, gd: 6, ports: vec![(20, 1), (30, 0)], d0: 50, pq: 1 },
            ],
            ..Wiring::default()
        };
        assert_eq!(
            words(&fam, 12),
            [
                12, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 640, 1, 2, 40, 2, 3, 8, 6, 8, 7, 7, 6, 3, 32, 5, 6, 40, 2, 3, 42, 2, 64, 6, 6, 50, 1, 2, 48,
                5, 7, 4, 0, 8, 2, 12, 4, 20, 1, 30, 0
            ]
        );
    }

    /// The compiled `wordsOk` on `WiringCEncode.famKey`'s words (which `#guard decide (WordsOk ..)`
    /// pins in Lean) and on each of them changed to one side and the other of one of `WordsOk`'s
    /// bounds: `bitVars ≤ 64`, a list count below `2^32`, the four descriptor counts below `2^16`
    /// together, fewer than `2^10` family tables, a slice's `at + count` and a family's `at + 2 P`
    /// below `2^63`, a family's instances and ports below `2^32`. Words past the end read zero, so
    /// a count that moves the records leaves zeros where they were.
    #[test]
    fn compiled_words_ok_holds_exactly_inside_the_bounds() {
        let fam: Vec<u64> = vec![
            12, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 640, 1, 2, 40, 2, 3, 8, 6, 8, 7, 7, 6, 3, 32, 5, 6, 40, 2, 3, 42, 2, 64, 6, 6, 50, 1, 2, 48, 5,
            7, 4, 0, 8, 2, 12, 4, 20, 1, 30, 0,
        ];
        assert!(words_ok(fam.clone()));
        let at = |i: usize, v: u64| {
            let mut w = fam.clone();
            w[i] = v;
            words_ok(w)
        };
        let half = 1u64 << 63;
        // (word, a value inside the bound, the first value outside it)
        let cases = [
            (0, 64, 65),                         // bitVars
            (3, (1 << 32) - 1, 1 << 32),         // the word copies' count
            (16, (1 << 16) - 2, (1 << 16) - 1),  // the family count, beside one slice
            (17, (1 << 10) - 1, 1 << 10),        // the family tables
            (15, half - 3, half - 2),            // the slice's at, two values
            (24, (1 << 32) - 1, 1 << 32),        // the first family's instances
            (30, 3, 1 << 32),                    // the first family's ports
            (31, half - 7, half - 6),            // the first family's at, three ports
        ];
        for (i, inside, outside) in cases {
            assert!(at(i, inside), "word {i} = {inside}");
            assert!(!at(i, outside), "word {i} = {outside}");
        }
    }

    /// The scratch list refuses a push through a token that is not its length and a read at or
    /// past the reader's token.
    #[test]
    fn a_stale_token_or_an_unwritten_entry_fails_the_evaluation() {
        let mut arena = Arena::default();
        let ap: *mut Arena = &mut arena;
        // SAFETY: `ops` and the reads of `arena` below go through the one pointer `ap`, and nothing
        // else uses the arena during the calls.
        let mut ops: &mut dyn SwOps = unsafe { &mut *ap };
        let cx = &mut ops as *mut &mut dyn SwOps as usize as u64;
        let fresh = |ap: *mut Arena| unsafe { (*ap).reset([BinExt::ONE]) };
        // SAFETY: as above.
        unsafe {
            fresh(ap);
            let (zero, one) = (sw_zero(cx), sw_one(cx));
            let t1 = sw_push(cx, 0, zero);
            assert_eq!((t1, (*ap).failed), (1, false));
            assert_eq!((sw_get(cx, t1, 0), (*ap).failed), (zero, false));
            sw_push(cx, 0, one);
            assert!((*ap).failed, "a second push through the token 0");

            fresh(ap);
            let t1 = sw_push(cx, 0, sw_one(cx));
            sw_get(cx, t1, 1);
            assert!((*ap).failed, "a read at the reader's token");

            fresh(ap);
            let t1 = sw_push(cx, 0, sw_one(cx));
            sw_push(cx, t1, sw_one(cx));
            sw_get(cx, 3, 1);
            assert!((*ap).failed, "a read through a token past the list");

            fresh(ap);
            sw_push(cx, 0, 1 << 40);
            assert!((*ap).failed, "a handle that names no value");
        }
    }
}
