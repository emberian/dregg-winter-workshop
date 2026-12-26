//! The claim batch's verifier: the Lean definition `Dsig.Verifier.ClaimBatchC.receive` compiled
//! to C (`dsig-v2/lean/Dsig/Verifier/ClaimBatchC.lean`, linked by `build.rs`), run over the
//! multiplier's [`Arena`] in the mode of an [`Algebra`], so one compiled receiver serves the
//! transparent verifiers ([`crate::hidden::Plain`]) and the hiding one ([`Padded`]). Every verifier
//! runs [`crate::native::flat::claim_batch`]; the compiled code is what
//! `crate::flat_lean::Receivers::Lean` runs and the tests hold that equal to.
//!
//! The kernel contract is `crate::intmul_lean`'s for the operations the two share (`mul`, `add`,
//! `is_zero`, `zero`, `one`, `word`, `push`, `get`, `recv`, `draw`, `assert_zero`), with the labels
//! of [`LABELS`]; and: `coord(i)` is coordinate `i` of the evaluation's point, which is the
//! claims' logical points followed by every challenge drawn (`Arena::coord`), a coordinate not yet
//! on it failing the evaluation; `eq(b, n, i)` is `eq` of the point's coordinates `b .. b + n` at
//! `i` (`Arena::coord_eq`); `absorb(t, tag, h)` absorbs the value of `h` as the mode binds it
//! (`Val::public_part`) and `absorb_word(t, tag, w)` the word `w`, both under `tag`'s label.
//!
//! The statement is a claim view's words (`ClaimView::shape_words` of `Layout`,
//! `ReservedLayout` and `Identity`). For words the code accepts (`cb_words_ok`),
//! `Dsig.Verifier.ClaimBatchCSound.batchWeight_eq` proves that the weight the receiver checks
//! against is `ClaimBatchSpec.Shape.batchWeight` of the layout the words decode to, `Σ_i γ^i t_i`
//! with `t_i` claim `i`'s terms (`Layout::terms`) weighed at the committed point, and
//! `batchWeight_eq_weightAt'` that this is `ClaimBatch.weightAt` of the claims' linear claims,
//! the weight `claim_batch_sound` is about. A failed evaluation has no result.
//!
//! What a hiding run ([`Padded`]) carries, in order: the claim count and each claim's public part
//! (bound, not sent), the rounds' `[c0, c2]` at the pad slots from `batch_base`, and `m~(r)` in
//! the clear. One check, the last round's claim against `m~(r)` times the weight, which is one
//! bank query; no product.
//! A hiding run's values take the next pad slots in the order received, and the checks become
//! linear queries in the order stated; the Lean reader of hiding slab proofs
//! (`Dsig.Spine.UniformZkByteVerify`, word, wiring and claim batch) replays these orders, and the
//! pinned hiding proof bytes
//! (`tests/uniform_zk_byte_verify_kat.rs`) change when they change.
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};

#[cfg(test)]
use crate::hidden::Plain;
use crate::hidden::{Algebra, Hid, lagrange_at};
use crate::intmul::MulField;
use crate::intmul_lean::{Arena, Labels, ONE_H, ZERO_H};

unsafe extern "C" {
    #[cfg(test)]
    fn cb_words_ok(cx: u64) -> u64;
    #[cfg(test)]
    fn cb_claim_weight(cx: u64, t: u64, zb: u64, rb: u64) -> u64;
    fn cb_receive(cx: u64, t: u64, k: u64, defer: u64) -> u64;
    #[cfg(test)]
    fn cb_batch_weight(cx: u64, t: u64, k: u64) -> u64;
}

/// The messages of `ClaimBatchC.receive` by tag: the claim count (`0`, a word), each claim's value
/// (`1`), the rounds `[c0, c2]` (`2`, carried by the mode: padded in the hiding one) and the
/// reduced value `m~(r)` (`3`, in the clear).
pub(crate) const LABELS: Labels = &[
    Some((crate::claim_batch::LABEL_HEAD, true)),
    Some((crate::claim_batch::LABEL_VALUE, true)),
    Some((crate::claim_batch::LABEL_ROUND, false)),
    Some((crate::claim_batch::LABEL_FINAL, true)),
];

/// Whether the compiled code takes the words `words` (`ClaimBatchC.wordsOk`), the oracle of
/// [`crate::native::flat::words_ok`].
#[cfg(test)]
pub(crate) fn words_ok(words: &[u64]) -> bool {
    let mut alg = Plain;
    let mut tx = BinTranscript::new(b"dsig-slab/claim-batch-lean/words");
    let mut arena = Arena::<Plain, BinExt>::new(&mut alg, &mut tx, LABELS, &[], words);
    // SAFETY: the compiled code reaches the arena only through the operations below, each given
    // `cx`; the arena is not otherwise used until the call returns.
    let ok = call(&mut arena, |cx| unsafe { cb_words_ok(cx) });
    ok == 1 && !arena.failed()
}

/// What the receiver hands on: the reduced claim `(point, value)` on the committed table, the
/// weight `Σ_i γ^i t_i` at `point` it checked against, and the batched claim `Σ_i γ^i v_i` it
/// started from, as the mode carries it.
pub(crate) struct Received<V, E: ChallengeField = BinExt> {
    pub point: Vec<E>,
    pub value: E,
    pub weight: E,
    pub initial: V,
}

/// Run `ClaimBatchC.receive` on the view's `words`: the claims' logical `points` and `values`
/// (as the mode carries them), the claims' tiling weights `deferred` in the deferred form, and the
/// proof's values `sent` (each round's `[c0, c2]`, then `m~(r)`), absorbing and drawing on `tx` in
/// the mode of `alg`. `None` when the evaluation failed: a point not of the view's logical
/// variables, words the code refuses, a check that did not hold, a proof of too few or too many
/// values.
pub(crate) fn receive<E: MulField, A: Algebra<E>>(
    alg: &mut A,
    tx: &mut BinTranscript,
    words: &[u64],
    points: &[&[E]],
    values: Vec<A::V>,
    deferred: Option<&[E]>,
    sent: &[E],
) -> Option<Received<A::V, E>> {
    let (n, nc) = (usize::try_from(*words.get(1)?).ok()?, usize::try_from(*words.get(2)?).ok()?);
    let k = points.len();
    if values.len() != k || points.iter().any(|z| z.len() != n) || deferred.is_some_and(|d| d.len() != k) {
        return None;
    }
    let mut arena = Arena::new(alg, tx, LABELS, sent, words);
    arena.set_point(points.iter().flat_map(|z| z.iter().copied()));
    let mut t0 = 0;
    for v in values {
        t0 = arena.push_carried(v);
    }
    for &w in deferred.unwrap_or(&[]) {
        t0 = arena.push_public(w);
    }
    // SAFETY: as in `words_ok`.
    let t = call(&mut arena, |cx| unsafe { cb_receive(cx, t0, k as u64, u64::from(deferred.is_some())) });
    let start = k * n + 1;
    if arena.failed() || !arena.all_received() || t != arena.scratch().len() as u64 || t < t0 + 2 || arena.point().len().checked_sub(start) != Some(nc) {
        return None;
    }
    let point = arena.point()[start..].to_vec();
    let (hw, he, hi) = (arena.scratch()[t as usize - 2], arena.scratch()[t as usize - 1], arena.scratch()[t0 as usize + 1]);
    let (weight, value, initial) = (arena.public(hw), arena.public(he), arena.carried(hi));
    (!arena.failed()).then_some(Received { point, value, weight, initial })
}

/// The hiding mode of the claim batch (`hiding.md` §8 item 5): the rounds' values stand for
/// `sent + bank[slot]` at the slots from `base` on, two per round; a check of a carried value is
/// a linear query on the bank, recorded in `queries`. The receiver multiplies carried values by
/// public ones only, so a product of two carried values is refused (`bad`).
pub(crate) struct Padded<E: ChallengeField = BinExt> {
    base: usize,
    next: usize,
    bad: bool,
    pub(crate) queries: Vec<SparseQuery<E>>,
}

impl<E: ChallengeField> Padded<E> {
    pub(crate) fn new(base: usize) -> Self {
        Self { base, next: 0, bad: false, queries: Vec::new() }
    }

    /// Whether the run asked for something this mode does not do.
    pub(crate) fn bad(&self) -> bool {
        self.bad
    }
}

impl<E: ChallengeField> Algebra<E> for Padded<E> {
    type V = Hid<E>;

    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<Hid<E>> {
        t.absorb_ext(label, sent);
        let at = self.base + self.next;
        self.next += sent.len();
        sent.iter().enumerate().map(|(i, &v)| Hid::padded(v, at + i)).collect()
    }

    fn mul(&mut self, a: Hid<E>, b: Hid<E>) -> Hid<E> {
        if a.is_public() {
            return b * a.c;
        }
        if b.is_public() {
            return a * b.c;
        }
        self.bad = true;
        Hid::from(E::ZERO)
    }

    fn reduce_round(&mut self, claim: Hid<E>, msg: &[Hid<E>], degree: usize, r: E) -> Option<Hid<E>> {
        if msg.len() != degree || degree == 0 {
            return None;
        }
        let w = lagrange_at(degree, r);
        let mut acc = msg[0].clone() * w[0] + (claim + msg[0].clone()) * w[1];
        for (m, &wj) in msg[1..].iter().zip(&w[2..]) {
            acc = acc + m.clone() * wj;
        }
        Some(acc)
    }

    fn zero(&mut self, x: Hid<E>) -> bool {
        if x.is_public() {
            return x.c == E::ZERO;
        }
        self.queries.push(SparseQuery { terms: x.terms, value: x.c });
        true
    }
}

/// The compiled tiling weight of one view's words, the oracle of
/// [`crate::native::flat::tiling_weights`].
#[cfg(test)]
pub(crate) struct TilingWeight {
    words: Vec<u64>,
    claim_vars: usize,
    committed_vars: usize,
}

#[cfg(test)]
impl TilingWeight {
    /// The evaluator for a view's words; `None` unless the compiled code accepts them
    /// (`ClaimBatchC.wordsOk`).
    pub(crate) fn new(words: Vec<u64>) -> Option<Self> {
        let (claim_vars, committed_vars) = (*words.get(1)? as usize, *words.get(2)? as usize);
        words_ok(&words).then_some(Self { words, claim_vars, committed_vars })
    }

    /// Each claim's tiling weight `t_i` at the committed point `rho` (`ClaimBatchC.claimWeight`,
    /// on the point `points ++ [0] ++ rho` the receiver's layout gives).
    pub(crate) fn each<E: MulField>(&mut self, rho: &[E], points: &[&[E]]) -> Option<Vec<E>> {
        if rho.len() != self.committed_vars || points.iter().any(|z| z.len() != self.claim_vars) {
            return None;
        }
        let (k, n) = (points.len() as u64, self.claim_vars as u64);
        let mut alg = Plain;
        let mut tx = BinTranscript::new(b"dsig-slab/claim-batch-lean/each");
        let mut arena = Arena::new(&mut alg, &mut tx, LABELS, &[], &self.words);
        arena.set_point(points.iter().flat_map(|z| z.iter().copied()).chain([E::ZERO]).chain(rho.iter().copied()));
        let mut t = 0;
        for i in 0..k {
            // SAFETY: as in `words_ok`.
            t = call(&mut arena, |cx| unsafe { cb_claim_weight(cx, t, i * n, k * n + 1) });
        }
        if arena.failed() || t != k {
            return None;
        }
        let hs = arena.scratch().to_vec();
        let out: Vec<E> = hs.into_iter().map(|h| arena.public(h)).collect();
        (!arena.failed()).then_some(out)
    }

    /// `Σ_i γ^i t_i` over the claims at `points` (`ClaimBatchC.batchWeight`) at `rho`.
    #[cfg(test)]
    pub(crate) fn batch(&mut self, rho: &[BinExt], gamma: BinExt, points: &[&[BinExt]]) -> Option<BinExt> {
        if rho.len() != self.committed_vars || points.iter().any(|z| z.len() != self.claim_vars) {
            return None;
        }
        let mut alg = Plain;
        let mut tx = BinTranscript::new(b"dsig-slab/claim-batch-lean/batch");
        let mut arena = Arena::new(&mut alg, &mut tx, LABELS, &[], &self.words);
        arena.set_point(points.iter().flat_map(|z| z.iter().copied()).chain([gamma]).chain(rho.iter().copied()));
        // SAFETY: as in `words_ok`.
        let t = call(&mut arena, |cx| unsafe { cb_batch_weight(cx, 0, points.len() as u64) });
        if arena.failed() || t != 1 {
            return None;
        }
        let h = arena.scratch()[0];
        let v = arena.public(h);
        (!arena.failed()).then_some(v)
    }
}

/// Run `f` with the address the operations below take as `cx`.
fn call<E: MulField, A: Algebra<E>>(arena: &mut Arena<'_, A, E>, f: impl FnOnce(u64) -> u64) -> u64 {
    let mut ops: &mut dyn CbOps = arena;
    let cx = &mut ops as *mut &mut dyn CbOps as usize as u64;
    f(cx)
}

/// The operations of one evaluation, behind the address the compiled code carries.
trait CbOps {
    fn op_mul(&mut self, a: u64, b: u64) -> u64;
    fn op_add(&mut self, a: u64, b: u64) -> u64;
    fn op_is_zero(&mut self, h: u64) -> u8;
    fn op_coord(&mut self, i: u64) -> u64;
    fn op_eq(&mut self, b: u64, n: u64, i: u64) -> u64;
    fn op_word(&mut self, i: u64) -> u64;
    fn op_push(&mut self, tk: u64, h: u64) -> u64;
    fn op_get(&mut self, tk: u64, i: u64) -> u64;
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64;
    fn op_draw(&mut self, tk: u64) -> u64;
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64;
    fn op_absorb(&mut self, tk: u64, tag: u64, h: u64) -> u64;
    fn op_absorb_word(&mut self, tk: u64, tag: u64, w: u64) -> u64;
}

impl<E: MulField, A: Algebra<E>> CbOps for Arena<'_, A, E> {
    fn op_mul(&mut self, a: u64, b: u64) -> u64 {
        self.mul(a, b)
    }
    fn op_add(&mut self, a: u64, b: u64) -> u64 {
        self.add(a, b)
    }
    fn op_is_zero(&mut self, h: u64) -> u8 {
        self.is_zero(h)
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
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64 {
        self.recv(tk, tag, k)
    }
    fn op_draw(&mut self, tk: u64) -> u64 {
        self.draw(tk)
    }
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64 {
        self.assert_zero(tk, h)
    }
    fn op_absorb(&mut self, tk: u64, tag: u64, h: u64) -> u64 {
        self.absorb(tk, tag, h)
    }
    fn op_absorb_word(&mut self, tk: u64, tag: u64, w: u64) -> u64 {
        self.absorb_word(tk, tag, w)
    }
}

/// The operations an evaluation's compiled code was given.
///
/// # Safety
/// `cx` is the address [`call`] passed for the duration of its call into the compiled code, and
/// nothing else borrows the arena meanwhile.
unsafe fn ops<'b>(cx: u64) -> &'b mut dyn CbOps {
    unsafe { &mut **(cx as usize as *mut &mut dyn CbOps) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_mul(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_add(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_zero(_cx: u64) -> u64 {
    ZERO_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_one(_cx: u64) -> u64 {
    ONE_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_is_zero(cx: u64, h: u64) -> u8 {
    unsafe { ops(cx) }.op_is_zero(h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_coord(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_coord(i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_eq(cx: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_eq(b, n, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_word(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_word(i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_push(cx: u64, tk: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_push(tk, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_get(cx: u64, tk: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_get(tk, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_recv(cx: u64, tk: u64, tag: u64, k: u64) -> u64 {
    unsafe { ops(cx) }.op_recv(tk, tag, k)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_draw(cx: u64, tk: u64) -> u64 {
    unsafe { ops(cx) }.op_draw(tk)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_assert_zero(cx: u64, tk: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_assert_zero(tk, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_absorb(cx: u64, tk: u64, tag: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_absorb(tk, tag, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn cb_absorb_word(cx: u64, tk: u64, tag: u64, w: u64) -> u64 {
    unsafe { ops(cx) }.op_absorb_word(tk, tag, w)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::claim_batch::{ClaimView, Identity};
    use crate::layout::{Axis, Layout, SegId};
    use dsig_binfield::GF2_64;
    use dsig_field::rng::XofRng;

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    /// `Σ_i γ^i Σ_k term_ik.weight_at(rho)`: the batch weight from the layout's terms.
    fn terms_weight<V: ClaimView + ?Sized>(view: &V, rho: &[BinExt], gamma: BinExt, points: &[Vec<BinExt>]) -> BinExt {
        let mut pw = BinExt::ONE;
        let mut acc = BinExt::ZERO;
        for z in points {
            let t = view.terms(z).iter().fold(BinExt::ZERO, |a, term| a ^ term.weight_at(rho));
            acc ^= pw * t;
            pw *= gamma;
        }
        acc
    }

    /// Claims as the coprocessors make them: random logical points, every segment's random points
    /// lifted to the table, and sub-cubes of them at Boolean selectors.
    fn claim_points(layout: &Layout, rng: &mut XofRng) -> Vec<Vec<BinExt>> {
        let mut out: Vec<Vec<BinExt>> = (0..2).map(|_| (0..layout.bit_vars()).map(|_| rand_ext(rng)).collect()).collect();
        for s in 0..layout.segments().len() {
            let id = SegId(s);
            let vars = layout.segment(id).vars;
            out.push(layout.lift(id, &(0..vars).map(|_| rand_ext(rng)).collect::<Vec<_>>()));
            if vars > 7 {
                let sub = (rng.next_u64() as usize) % (1 << 2);
                out.push(layout.lift_sub(id, &(0..vars - 2).map(|_| rand_ext(rng)).collect::<Vec<_>>(), sub));
            }
        }
        out
    }

    fn check<V: ClaimView + ?Sized>(name: &str, words: Vec<u64>, view: &V, points: &[Vec<BinExt>], rng: &mut XofRng) {
        let mut tw = TilingWeight::new(words).unwrap_or_else(|| panic!("{name}: the compiled code accepts the words"));
        let rho: Vec<BinExt> = (0..view.committed_vars()).map(|_| rand_ext(rng)).collect();
        let gamma = rand_ext(rng);
        let refs: Vec<&[BinExt]> = points.iter().map(Vec::as_slice).collect();
        assert_eq!(tw.batch(&rho, gamma, &refs), Some(terms_weight(view, &rho, gamma, points)), "{name}: batch weight");
        let each = tw.each(&rho, &refs).expect("evaluated");
        for (z, t) in points.iter().zip(&each) {
            assert_eq!(*t, view.terms(z).iter().fold(BinExt::ZERO, |a, term| a ^ term.weight_at(&rho)), "{name}: one claim");
        }
    }

    /// The compiled weight against the Rust terms' `weight_at` sum: the identity view, an untiled
    /// layout, tiled layouts with zero and repeat padding, a segment of two parts with a slot
    /// block (`Pad::Only`), and the same layouts placed around reserved blocks with a bank.
    #[test]
    fn compiled_tiling_weight_is_the_terms_weight() {
        let mut rng = XofRng::from_seed([0xcb; 32]);
        let id = Identity(14);
        let pts: Vec<Vec<BinExt>> = (0..5).map(|_| (0..14).map(|_| rand_ext(&mut rng)).collect()).collect();
        check("identity", id.shape_words(), &id, &pts, &mut rng);

        let plain = Layout::new(&[("a", 10), ("b", 7), ("c", 13), ("d", 6)]).unwrap();
        assert!(!plain.is_tiled());
        let pts = claim_points(&plain, &mut rng);
        check("untiled", plain.shape_words(), &plain, &pts, &mut rng);

        let tiled = Layout::tiled(&[
            ("lanes", &[Axis::zero(3, 5), Axis::repeat(2, 3)]),
            ("w", &[Axis::whole(4)]),
            ("pad", &[Axis::repeat(4, 11)]),
            ("tail", &[Axis::zero(5, 21), Axis::zero(1, 1)]),
            ("word", &[]),
        ])
        .unwrap();
        assert!(tiled.is_tiled());
        let pts = claim_points(&tiled, &mut rng);
        check("tiled", tiled.shape_words(), &tiled, &pts, &mut rng);

        let body: &[Axis] = &[Axis::zero(3, 3)];
        let slots: &[Axis] = &[Axis::whole(1), Axis::zero(1, 2), Axis::only(1, 1)];
        let parts = Layout::tiled_parts(&[("lane", &[body, slots]), ("other", &[&[Axis::zero(4, 9)]])]).unwrap();
        let pts = claim_points(&parts, &mut rng);
        check("parts", parts.shape_words(), &parts, &pts, &mut rng);

        for (name, layout) in [("reserved untiled", &plain), ("reserved tiled", &tiled), ("reserved parts", &parts)] {
            let reserved = layout.place_with_reserved(layout.committed_vars().max(16) + 1, &[(0, 3), (40, 8)], 10, 4).unwrap();
            let pts = claim_points(layout, &mut rng);
            check(name, reserved.shape_words(), &reserved, &pts, &mut rng);
        }
    }

    /// Words the compiled code does not evaluate exactly are refused: a segment past the table's
    /// variables, an axis of 64 variables, and an untiled table whose committed variables are not
    /// its logical ones.
    #[test]
    fn words_out_of_bounds_are_not_evaluated() {
        let tiled = Layout::tiled(&[("lanes", &[Axis::zero(3, 5), Axis::repeat(2, 3)])]).unwrap();
        let words = tiled.shape_words();
        assert!(TilingWeight::new(words.clone()).is_some());
        let mut wide = words.clone();
        wide[6 + 1] = wide[1] + 1;
        assert!(TilingWeight::new(wide).is_none(), "segment wider than the table");
        let (segs, pieces) = (words[3] as usize, words[4] as usize);
        let mut axis = words.clone();
        axis[6 + 4 * segs + 3 * pieces] = 64;
        assert!(TilingWeight::new(axis).is_none(), "axis of 64 variables");
        assert!(TilingWeight::new(vec![0, 14, 15, 0, 0, 0]).is_none(), "untiled with other committed variables");
    }

    /// The bank step's layout (`SOLANA_STEP_DIR/solana_bank_step.slcl`) with claims as its
    /// coprocessors make them (per segment four lifted points and two sub-cubes at Boolean
    /// selectors): the compiled batch weight against the Rust terms' `weight_at` sum, fastest of
    /// five passes each (run with `DSIG_THREADS=1`; count instructions with `perf stat`).
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
    fn bank_step_tiling_weight_timed() {
        use crate::slab_circuit::LoadedSlabCircuit;
        use std::time::Instant;
        let dirs = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
        let path = dirs
            .split(':')
            .map(|d| std::path::Path::new(d).join("solana_bank_step.slcl"))
            .find(|p| p.is_file())
            .expect("a directory of SOLANA_STEP_DIR holds solana_bank_step.slcl");
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&std::fs::read(path).unwrap()).unwrap();
        let io: Vec<u64> =
            (0..circuit.pub_io_words().len() as u64).map(|i| (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32).collect();
        let plan = circuit.build_plan(&io).unwrap();
        let layout = &plan.layout;
        let mut rng = XofRng::from_seed([0xba; 32]);
        let mut points = Vec::new();
        for s in 0..layout.segments().len() {
            let id = SegId(s);
            let vars = layout.segment(id).vars;
            for _ in 0..4 {
                points.push(layout.lift(id, &(0..vars).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>()));
            }
            if vars > 8 {
                for sub in 0..2 {
                    points.push(layout.lift_sub(id, &(0..vars - 2).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>(), sub));
                }
            }
        }
        let rho: Vec<BinExt> = (0..layout.committed_vars()).map(|_| rand_ext(&mut rng)).collect();
        let gamma = rand_ext(&mut rng);
        let refs: Vec<&[BinExt]> = points.iter().map(Vec::as_slice).collect();
        let pieces: usize = (0..layout.segments().len()).map(|s| layout.segment_pieces(SegId(s))).sum();
        println!(
            "bank step layout: logical 2^{}, committed 2^{}, tiled {}, {} segments, {} pieces, {} claims; threads {}",
            layout.bit_vars(),
            layout.committed_vars(),
            layout.is_tiled(),
            layout.segments().len(),
            pieces,
            points.len(),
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
        let want = terms_weight(layout, &rho, gamma, &points);
        let mut got = BinExt::ZERO;
        let compiled = fastest(&mut || {
            let mut tw = TilingWeight::new(layout.shape_words()).expect("accepted");
            got = tw.batch(&rho, gamma, &refs).expect("evaluated");
        });
        assert_eq!(got, want);
        let rust = fastest(&mut || {
            std::hint::black_box(terms_weight(layout, &rho, gamma, &points));
        });
        let terms: usize = points.iter().map(|z| layout.terms(z).len()).sum();
        println!("tiling weight: compiled (words, check, evaluation) {compiled:.3} ms, Rust terms + weight_at {rust:.3} ms ({terms} terms)");
    }
}
