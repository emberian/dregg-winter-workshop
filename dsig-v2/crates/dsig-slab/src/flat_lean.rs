//! The slab verifier's sequence compiled from Lean: `dsig-v2/lean/Dsig/Verifier/FlatC.lean`,
//! linked by `build.rs` as `dsig_flat`. `FlatC.verify` binds the statement, runs every
//! coprocessor's receiver in order on one transcript with its products checked and its claims
//! collected, and ends with the claim batch, the claims as they are, or (hiding) the hiding claim
//! batch and the bank fold, aligned for the opening; `Dsig.Verifier.FlatCModel` (`verify_spec`)
//! and `Dsig.Verifier.FlatCDraws` (`accepts_runs`) say what it computes. This module supplies its
//! operations (`fl_*`) over one evaluation, [`Flat`], in the mode of a [`Mode`] (the transparent
//! [`Plain`] or the hiding [`Recorder`]), whose address the compiled code carries:
//!
//! * `fl_word(i)`: word `i` of the flat statement ([`statement`]), zero past it;
//! * `fl_absorb_word(t, w)`, `fl_align(t)`: the transcript's `absorb_word` and `align`;
//! * `fl_run(t, k, kind, a, b, base, sends, prods)`: run `k`'s receiver, the compiled export of its
//!   kind ([`FlatRun::receive`]: `wr_receive`, `im_receive`, `ax_receive`, `sw_wiring_receive t a
//!   b`) over one [`crate::intmul_lean::Arena`] on the shared transcript, with run `k`'s statement
//!   words, proof values and labels ([`FlatRun`]), in the mode's algebra for the run
//!   ([`Mode::for_run`]: the hiding recorder of the bank block from `base` with `sends` values and
//!   `prods` products; the transparent mode takes only zeros there); a run of another kind than
//!   `kind`, a failed evaluation, a proof value left unread or a token that is not the scratch
//!   list's length fails the evaluation. The run's scratch values and drawn challenges are what
//!   `fl_claim` reads next;
//! * `fl_seal(t)`: the last run's product check ([`Mode::seal`]: `Recorder::seal_verifier`, the
//!   compiled `SealC.check`; nothing in the transparent mode), its bank queries kept in order;
//! * `fl_claim(t, j, b, n, b', n', sel, m)`: the claim whose value is the run's scratch entry `j`
//!   from the end and whose point is the `n` challenges the run drew starting `b` before its last
//!   draw, the `n'` starting `b'` before it, then the low `m` bits of `sel` (`FlatCModel.claimOf`);
//!   a read past the run's scratch list or draws fails the evaluation;
//! * `fl_batch(t)`: the claim batch's receiver (`crate::claim_batch_lean::receive`, not deferred)
//!   on every claim collected, its reduced claim kept (transparent);
//! * `fl_hbatch(t, base)`: the same receiver in the hiding mode of the bank slots from `base`
//!   (`crate::claim_batch_lean::Padded`), its one bank query kept after the runs';
//! * `fl_fold(t, nm)`: the compiled bank fold (`SealC.fold`, [`crate::seal_lean::fold`]) of every
//!   bank query kept, in order; its one query, on slots below `nm`, is what the opening proves;
//! * `fl_fail(t)`.
//!
//! A verifier runs [`crate::native`]'s receivers, product check, claim batch and bank fold, and
//! the sequence itself as [`Flat::sequence`], which does what `FlatC.verify` does on the same
//! operations ([`Receivers::Rust`]), unless its caller asks for [`Receivers::Lean`]
//! (`slab_circuit::verify_slab_circuit_by`): then it runs the compiled sequence and every compiled
//! receiver, which the End theorems are about and the Rust ones are tested against.
//!
//! No index is computed here: every count, offset, bank slot and claim descriptor is a word of the
//! flat statement, read by the compiled code. A failure is a refusal; nothing is retried.
//!
//! The flat statement's words are the Rust caller's: the binding words (transparent_binding,
//! zk::uniform_statement_words), each run's header words (its coprocessor's public header in
//! recording mode), its receiver's statement words and proof values, its bank block and shape,
//! and its claims' descriptors (each coprocessor's flat_run). That they are the plan's is a
//! precondition of the caller, as each receiver's header is.
use std::borrow::Cow;
use std::sync::Arc;

use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};

use crate::claim_batch_lean::{Padded, Received};
use crate::hidden::{Algebra, HiddenShape, Plain, Recorder};
use crate::intmul::MulField;
use crate::intmul_lean::{Arena, Labels, Store};
use crate::layout::{Layout, SegId};
use crate::lean_arena::at;
use crate::native::wiring::WiringKey;
use crate::slab::Claim;
use crate::word_ops::SplitRows;

unsafe extern "C" {
    fn fl_verify(cx: u64, t: u64) -> u64;
    fn fl_words_ok(cx: u64) -> u64;
}

/// The receiver a run calls: word `kind` of its record (`FlatC`'s `run`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// `WordRowsC.receive` (`crate::word_ops::WordAndCo`).
    WordRows = 0,
    /// `IntMulC.receive` (`crate::intmul::IntMulCo`).
    Multiplier = 1,
    /// `ArxC.receive` (`crate::arx::ArxCo`).
    Arx = 2,
    /// `WiringC.receive t a b` (`crate::wiring::Wiring`): `a` the statement words before the block
    /// list, `b` the number of blocks.
    Wiring = 3,
}

/// A claim's descriptor, the seven words `j b n b' n' sel m` of `FlatC`'s run record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ClaimAt {
    pub j: u64,
    pub b: u64,
    pub n: u64,
    pub b2: u64,
    pub n2: u64,
    pub sel: u64,
    pub m: u64,
}

impl ClaimAt {
    /// Output `j` at segment `seg`'s point in the table (`Layout::lift`), the segment's point the
    /// draws `(b, n)` then `(b2, n2)` counted back from the run's last draw.
    pub(crate) fn lifted(layout: &Layout, seg: SegId, j: usize, (b, n): (usize, usize), (b2, n2): (usize, usize)) -> Self {
        let s = layout.segment(seg);
        Self {
            j: j as u64,
            b: b as u64,
            n: n as u64,
            b2: b2 as u64,
            n2: n2 as u64,
            sel: s.offset_bits >> s.vars,
            m: (layout.bit_vars() - s.vars) as u64,
        }
    }
}

/// Who runs the sequence and the receivers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Receivers {
    /// [`crate::native`]: what a verifier runs unless asked otherwise.
    Rust,
    /// The compiled Lean definitions.
    Lean,
}

/// What a run's receiver reads.
pub(crate) enum Statement {
    /// The words of the compiled receiver.
    Words(Vec<u64>),
    /// The word rows' split system, for `2^0` lanes.
    Rows(Arc<SplitRows>),
    /// The wiring's program, the values its proof's public words fix, and the words of the compiled
    /// receiver when the run was made with them.
    Wiring { key: Arc<WiringKey>, public: Vec<(usize, u64)>, words: Option<Vec<u64>> },
}

impl Statement {
    /// The compiled receiver's words; `None` for a wiring run made without them.
    pub(crate) fn words(&self) -> Option<Cow<'_, [u64]>> {
        match self {
            Self::Words(w) => Some(Cow::Borrowed(w)),
            Self::Rows(rows) => Some(Cow::Owned(rows.words(0))),
            Self::Wiring { words, .. } => words.as_deref().map(Cow::Borrowed),
        }
    }
}

/// A receiver run on an arena of the mode `A`: the arena, the statement's words, and the record's
/// `a`, `b`; the token after it. The multiplier's and the arx programs' run in Rust on a native
/// arena ([`Arena::is_native`]) and compiled on any other; the word rows' and the wiring's are the
/// compiled ones, [`Statement`] holding what the Rust ones read.
pub(crate) type Receive<A, E = BinExt> = fn(&mut Arena<'_, A, E>, &[u64], u64, u64) -> u64;

/// A hiding run's bank block and the proof's values of its product check: the record's `base`,
/// `sends`, `prods`, and the padded products, cross terms and opened values (`HiddenProof`). All
/// zero and empty in the transparent mode.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct HidRun<'p, E: ChallengeField = BinExt> {
    pub base: usize,
    pub sends: usize,
    pub prods: usize,
    pub products: &'p [E],
    pub cross: &'p [E],
    pub opened: &'p [E],
}

impl<'p, E: ChallengeField> HidRun<'p, E> {
    /// The run's shape, and its products' messages, from the coprocessor's shape and its proof.
    pub(crate) fn new(shape: HiddenShape, products: &'p [E], cross: &'p [E], opened: &'p [E]) -> Self {
        Self { base: 0, sends: shape.sends, prods: shape.products, products, cross, opened }
    }

    /// The bank blocks the run takes ([`HiddenShape::mask_shape`]).
    pub(crate) fn mask_shape(&self) -> Vec<Vec<usize>> {
        HiddenShape { sends: self.sends, products: self.prods }.mask_shape()
    }
}

/// One coprocessor run of the flat statement: its record's words (kind, `a`, `b`, its bank block,
/// the header words its public header absorbs, the claims) and what its receiver reads (statement
/// words, labels, the proof's values in the order it receives them), with the export of its kind.
pub(crate) struct FlatRun<'p, A: Algebra<E>, E: ChallengeField = BinExt> {
    pub kind: Kind,
    pub receive: Receive<A, E>,
    pub a: u64,
    pub b: u64,
    pub header: Vec<u64>,
    pub claims: Vec<ClaimAt>,
    pub statement: Statement,
    pub labels: Labels,
    pub sent: Vec<E>,
    pub hid: HidRun<'p, E>,
}

/// How the flat verifier ends (`FlatC`'s word 0).
pub(crate) enum Ending<E: ChallengeField = BinExt> {
    /// `0`: the claims as they are.
    Direct,
    /// `1`: the claim batch on its statement words and proof values.
    Batch(Vec<u64>, Vec<E>),
    /// `2`: the hiding claim batch on its statement words and proof values, its rounds padded by
    /// the bank slots from `base`, then the bank fold over a bank of `slots` slots.
    Hiding { words: Vec<u64>, sent: Vec<E>, base: usize, slots: usize },
}

impl<E: ChallengeField> Ending<E> {
    fn word(&self) -> u64 {
        match self {
            Self::Direct => 0,
            Self::Batch(..) => 1,
            Self::Hiding { .. } => 2,
        }
    }
}

/// The flat statement's words (`FlatC`'s module doc, "The words"): the ending, the binding words'
/// and runs' counts, the binding words, the runs' record offsets, the hiding ending's two words,
/// then each record.
pub(crate) fn statement<E: ChallengeField, A: Algebra<E>>(binding: &[u64], runs: &[FlatRun<'_, A, E>], ending: &Ending<E>) -> Vec<u64> {
    let mut out = vec![ending.word(), binding.len() as u64, runs.len() as u64];
    out.extend_from_slice(binding);
    let table = out.len();
    out.resize(table + runs.len(), 0);
    match ending {
        Ending::Hiding { base, slots, .. } => out.extend([*base as u64, *slots as u64]),
        _ => out.extend([0, 0]),
    }
    for (k, r) in runs.iter().enumerate() {
        out[table + k] = out.len() as u64;
        let h = &r.hid;
        out.extend([r.kind as u64, r.a, r.b, h.base as u64, h.sends as u64, h.prods as u64, r.header.len() as u64]);
        out.extend_from_slice(&r.header);
        out.push(r.claims.len() as u64);
        for c in &r.claims {
            out.extend([c.j, c.b, c.n, c.b2, c.n2, c.sel, c.m]);
        }
    }
    out
}

/// One receiver's run as the flat verifier made it: its record's kind, `a` and `b`, the statement
/// words it read, the proof values it received in order and the challenges it drew in order. A
/// verified cycle leaf lays these into the slots of the receiver's recorded rows
/// (`Dsig.Verifier.LeafLay`: the recording's events are the receiver's own, in this order).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiverRun<E: ChallengeField = BinExt> {
    pub kind: u64,
    pub a: u64,
    pub b: u64,
    pub words: Vec<u64>,
    pub received: Vec<E>,
    pub drawn: Vec<E>,
}

/// What the flat verifier hands to the opening: the claims collected (as the mode carries their
/// values), the claim batch's reduced claim when it ran, and in the hiding mode the one bank query
/// of the bank fold (none when every query folded to a public zero).
pub(crate) struct Verdict<V, E: ChallengeField = BinExt> {
    pub claims: Vec<(Vec<E>, V)>,
    pub reduced: Option<Claim<E>>,
    pub bank: Option<SparseQuery<E>>,
}

/// The algebra the receivers run in, and what it does at the operations that differ between the
/// transparent and the hiding mode.
pub(crate) trait Mode<'p, E: MulField = BinExt>: Algebra<E> + Sized {
    /// The algebra of `run`'s receiver, for the record's `base`, `sends`, `prods`.
    fn for_run(run: &FlatRun<'p, Self, E>, base: u64, sends: u64, prods: u64) -> Option<Self>;
    /// The product check after `run`: the bank queries of the run and of the check, in order.
    fn seal(self, by: Receivers, run: &FlatRun<'p, Self, E>, tx: &mut BinTranscript) -> Option<Vec<SparseQuery<E>>>;
    /// The claim batch on `claims` (ending `1`).
    fn batch(by: Receivers, claims: &[(Vec<E>, Self::V)], words: &[u64], sent: &[E], tx: &mut BinTranscript) -> Option<Claim<E>>;
    /// The hiding claim batch on `claims` from the bank slot `base` (ending `2`): the reduced
    /// claim and its bank query.
    fn hbatch(
        by: Receivers,
        claims: &[(Vec<E>, Self::V)],
        words: &[u64],
        sent: &[E],
        base: usize,
        tx: &mut BinTranscript,
    ) -> Option<(Claim<E>, Option<SparseQuery<E>>)>;
    /// The bank fold of every bank query kept (ending `2`): its one query, or none when every
    /// query folded to a public zero.
    fn fold(by: Receivers, tx: &mut BinTranscript, queries: &[SparseQuery<E>]) -> Option<Option<SparseQuery<E>>>;
}

impl<'p, E: MulField> Mode<'p, E> for Plain {
    fn for_run(_: &FlatRun<'p, Self, E>, base: u64, sends: u64, prods: u64) -> Option<Self> {
        (base == 0 && sends == 0 && prods == 0).then_some(Plain)
    }

    fn seal(self, _: Receivers, _: &FlatRun<'p, Self, E>, _: &mut BinTranscript) -> Option<Vec<SparseQuery<E>>> {
        Some(Vec::new())
    }

    fn batch(by: Receivers, claims: &[(Vec<E>, E)], words: &[u64], sent: &[E], tx: &mut BinTranscript) -> Option<Claim<E>> {
        let points: Vec<&[E]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
        let values = claims.iter().map(|(_, v)| *v).collect();
        claim_batch(by, &mut Plain, tx, words, &points, values, sent).map(|r| (r.point, r.value))
    }

    fn hbatch(
        _: Receivers,
        _: &[(Vec<E>, E)],
        _: &[u64],
        _: &[E],
        _: usize,
        _: &mut BinTranscript,
    ) -> Option<(Claim<E>, Option<SparseQuery<E>>)> {
        None
    }

    fn fold(_: Receivers, _: &mut BinTranscript, _: &[SparseQuery<E>]) -> Option<Option<SparseQuery<E>>> {
        None
    }
}

impl<'p, E: MulField> Mode<'p, E> for Recorder<'p, E> {
    fn for_run(run: &FlatRun<'p, Self, E>, base: u64, sends: u64, prods: u64) -> Option<Self> {
        let shape = HiddenShape { sends: usize::try_from(sends).ok()?, products: usize::try_from(prods).ok()? };
        let base = usize::try_from(base).ok()?;
        // The block's slots, `base .. base + shape.slots()`, are all named.
        shape.products.checked_mul(3)?.checked_add(shape.sends)?.checked_add(base)?;
        Some(Recorder::verifier(base, shape, run.hid.products))
    }

    fn seal(self, by: Receivers, run: &FlatRun<'p, Self, E>, tx: &mut BinTranscript) -> Option<Vec<SparseQuery<E>>> {
        self.seal_verifier_by(by, run.hid.cross, run.hid.opened, tx)
    }

    fn batch(_: Receivers, _: &[(Vec<E>, Self::V)], _: &[u64], _: &[E], _: &mut BinTranscript) -> Option<Claim<E>> {
        None
    }

    fn hbatch(
        by: Receivers,
        claims: &[(Vec<E>, Self::V)],
        words: &[u64],
        sent: &[E],
        base: usize,
        tx: &mut BinTranscript,
    ) -> Option<(Claim<E>, Option<SparseQuery<E>>)> {
        base.checked_add(sent.len())?;
        let points: Vec<&[E]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
        let values = claims.iter().map(|(_, v)| v.clone()).collect();
        let mut alg = Padded::<E>::new(base);
        let r = claim_batch(by, &mut alg, tx, words, &points, values, sent)?;
        if alg.bad() || alg.queries.len() > 1 {
            return None;
        }
        Some(((r.point, r.value), alg.queries.pop()))
    }

    fn fold(by: Receivers, tx: &mut BinTranscript, queries: &[SparseQuery<E>]) -> Option<Option<SparseQuery<E>>> {
        match by {
            Receivers::Rust => crate::native::flat::fold(tx, queries),
            Receivers::Lean => crate::seal_lean::fold(tx, queries),
        }
    }
}

/// The claim batch's receiver, not deferred, by `by`.
fn claim_batch<E: MulField, A: Algebra<E>>(
    by: Receivers,
    alg: &mut A,
    tx: &mut BinTranscript,
    words: &[u64],
    points: &[&[E]],
    values: Vec<A::V>,
    sent: &[E],
) -> Option<Received<A::V, E>> {
    match by {
        Receivers::Rust => crate::native::flat::claim_batch(alg, tx, words, points, values.iter(), None, sent),
        Receivers::Lean => crate::claim_batch_lean::receive(alg, tx, words, points, values, None, sent),
    }
}

/// One evaluation of `FlatC.verify` in the mode `A`.
struct Flat<'p, A: Mode<'p, E>, E: MulField> {
    receivers: Receivers,
    /// The flat statement's words ([`statement`]), for the compiled sequence.
    words: Vec<u64>,
    runs: Vec<FlatRun<'p, A, E>>,
    ending: Ending<E>,
    tx: BinTranscript,
    failed: bool,
    /// The last run's index and algebra, for its product check.
    last: Option<(usize, A)>,
    /// The memory the compiled receivers' arenas use in turn.
    store: Store<E, A::V>,
    /// The last run's scratch values, from the first that a claim of its record reads to the end, and
    /// its drawn challenges.
    out: Vec<A::V>,
    drawn: Vec<E>,
    claims: Vec<(Vec<E>, A::V)>,
    reduced: Option<Claim<E>>,
    /// Every bank query recorded, in order (hiding).
    queries: Vec<SparseQuery<E>>,
    bank: Option<SparseQuery<E>>,
    /// Each receiver's run, when asked for ([`verify_logged`]).
    log: Option<Vec<ReceiverRun<E>>>,
}

/// Run `FlatC.verify` in the transparent mode on the flat statement of `binding`, `runs` and the
/// ending (direct, or the claim batch's words and proof values), by `receivers`, from a fresh transcript: the
/// transcript, aligned where the opening starts, and the verdict; `None` when the evaluation
/// failed.
pub(crate) fn verify<E: MulField>(
    binding: &[u64],
    runs: Vec<FlatRun<'_, Plain, E>>,
    batch: Option<(Vec<u64>, Vec<E>)>,
    receivers: Receivers,
) -> Option<(BinTranscript, Verdict<E, E>)> {
    let ending = batch.map_or(Ending::Direct, |(w, s)| Ending::Batch(w, s));
    verify_with(binding, runs, ending, receivers, false).map(|(t, v, _)| (t, v))
}

/// [`verify`] with each receiver's run ([`ReceiverRun`]) in the order run (every
/// run's [`Statement`] with its words).
pub(crate) fn verify_logged<E: MulField>(
    binding: &[u64],
    runs: Vec<FlatRun<'_, Plain, E>>,
    batch: Option<(Vec<u64>, Vec<E>)>,
    receivers: Receivers,
) -> Option<(BinTranscript, Verdict<E, E>, Vec<ReceiverRun<E>>)> {
    let ending = batch.map_or(Ending::Direct, |(w, s)| Ending::Batch(w, s));
    verify_with(binding, runs, ending, receivers, true).map(|(t, v, log)| (t, v, log.unwrap_or_default()))
}

/// Run `FlatC.verify` in the hiding mode (ending `2`): every run on its recorder with its product
/// check, the hiding claim batch, the bank fold.
pub(crate) fn verify_hiding<'p, E: MulField>(
    binding: &[u64],
    runs: Vec<FlatRun<'p, Recorder<'p, E>, E>>,
    ending: Ending<E>,
    receivers: Receivers,
) -> Option<(BinTranscript, Verdict<crate::hidden::Hid<E>, E>)> {
    if !matches!(ending, Ending::Hiding { .. }) {
        return None;
    }
    verify_with(binding, runs, ending, receivers, false).map(|(t, v, _)| (t, v))
}

#[allow(clippy::type_complexity)]
fn verify_with<'p, E: MulField, A: Mode<'p, E>>(
    binding: &[u64],
    runs: Vec<FlatRun<'p, A, E>>,
    ending: Ending<E>,
    receivers: Receivers,
    log: bool,
) -> Option<(BinTranscript, Verdict<A::V, E>, Option<Vec<ReceiverRun<E>>>)> {
    let words = match receivers {
        Receivers::Rust => Vec::new(),
        Receivers::Lean => statement(binding, &runs, &ending),
    };
    let mut f = Flat {
        receivers,
        words,
        runs,
        ending,
        tx: BinTranscript::from_aligned_state([0; 25]),
        failed: false,
        last: None,
        store: Store::default(),
        out: Vec::new(),
        drawn: Vec::new(),
        claims: Vec::new(),
        reduced: None,
        queries: Vec::new(),
        bank: None,
        log: log.then(Vec::new),
    };
    if receivers == Receivers::Rust {
        f.sequence(binding);
    } else {
        let mut ops: &mut dyn FlatOps = &mut f;
        let cx = &mut ops as *mut &mut dyn FlatOps as usize as u64;
        // SAFETY: the compiled code reaches `f` only through the operations below, each given
        // `cx`, and `f` is not otherwise used until the calls return.
        if unsafe { fl_words_ok(cx) } != 1 {
            return None;
        }
        // SAFETY: as above.
        unsafe { fl_verify(cx, 0) };
    }
    let ended = match f.ending {
        Ending::Direct => f.reduced.is_none(),
        Ending::Batch(..) | Ending::Hiding { .. } => f.reduced.is_some(),
    };
    if f.failed || !ended {
        return None;
    }
    Some((f.tx, Verdict { claims: f.claims, reduced: f.reduced, bank: f.bank }, f.log))
}

/// The operations of one evaluation, behind the address the compiled code carries.
trait FlatOps {
    fn word(&self, i: u64) -> u64;
    fn absorb_word(&mut self, w: u64);
    fn align(&mut self);
    #[allow(clippy::too_many_arguments)]
    fn run(&mut self, k: u64, kind: u64, a: u64, b: u64, base: u64, sends: u64, prods: u64);
    fn seal(&mut self);
    #[allow(clippy::too_many_arguments)]
    fn claim(&mut self, j: u64, b: u64, n: u64, b2: u64, n2: u64, sel: u64, m: u64);
    fn batch(&mut self);
    fn hbatch(&mut self, base: u64);
    fn fold(&mut self, slots: u64);
    fn fail(&mut self);
}

impl<'p, E: MulField, A: Mode<'p, E>> Flat<'p, A, E> {
    /// `FlatC.verify` on the runs themselves: bind the statement, run every receiver in order with
    /// its products checked and its claims collected, end, and align the transcript for the opening.
    fn sequence(&mut self, binding: &[u64]) {
        binding.iter().for_each(|&w| self.absorb_word(w));
        for k in 0..self.runs.len() {
            self.absorb_word(k as u64);
            for i in 0..self.runs[k].header.len() {
                self.absorb_word(self.runs[k].header[i]);
            }
            let FlatRun { kind, a, b, ref hid, ref claims, .. } = self.runs[k];
            let (base, sends, prods, claims) = (hid.base as u64, hid.sends as u64, hid.prods as u64, claims.clone());
            self.run(k as u64, kind as u64, a, b, base, sends, prods);
            self.seal();
            claims.iter().for_each(|c| self.claim(c.j, c.b, c.n, c.b2, c.n2, c.sel, c.m));
        }
        match self.ending {
            Ending::Direct => {}
            Ending::Batch(..) => self.batch(),
            Ending::Hiding { base, slots, .. } => {
                self.hbatch(base as u64);
                self.fold(slots as u64);
            }
        }
        self.align();
    }

    /// The `n` draws starting `b` before the last.
    fn range(&self, b: u64, n: u64) -> Option<&[E]> {
        let start = (self.drawn.len() as u64).checked_sub(b)?;
        (n <= b).then(|| &self.drawn[start as usize..(start + n) as usize])
    }
}

impl<'p, E: MulField, A: Mode<'p, E>> FlatOps for Flat<'p, A, E> {
    fn word(&self, i: u64) -> u64 {
        self.words.get(at(i)).copied().unwrap_or(0)
    }

    fn absorb_word(&mut self, w: u64) {
        self.tx.absorb_word(b"dsig-slab/flat", w);
    }

    fn align(&mut self) {
        self.tx.align();
    }

    fn run(&mut self, k: u64, kind: u64, a: u64, b: u64, base: u64, sends: u64, prods: u64) {
        self.last = None;
        if self.failed {
            return;
        }
        let Flat { receivers, runs, tx, store, out, drawn, failed, log, last, .. } = self;
        let Some(run) = runs.get(at(k)).filter(|r| r.kind as u64 == kind) else {
            *failed = true;
            return;
        };
        let Some(mut alg) = A::for_run(run, base, sends, prods) else {
            *failed = true;
            return;
        };
        let start = crate::slab::Span::now();
        let native = *receivers == Receivers::Rust;
        // The words the receiver reads: the word rows' and the wiring's in Rust read their programs.
        let words = if native && !matches!(run.statement, Statement::Words(_)) { Some(Cow::Borrowed(&[][..])) } else { run.statement.words() };
        let Some(words) = words else {
            *failed = true;
            return;
        };
        let mut arena = if native {
            Arena::new_native(&mut alg, tx, run.labels, &run.sent)
        } else {
            Arena::new_in(std::mem::take(store), &mut alg, tx, run.labels, &run.sent, &words)
        };
        let t = match &run.statement {
            Statement::Rows(rows) if native => crate::native::word_rows::receive(rows.program(), 0, &mut arena),
            Statement::Wiring { key, public, .. } if native => crate::native::wiring::receive(key.program(), public, &mut arena),
            _ => (run.receive)(&mut arena, &words, a, b),
        };
        if crate::slab::trace_enabled() {
            let program = match &run.statement {
                Statement::Rows(rows) if native => rows.program().map(|p| p.describe()),
                Statement::Wiring { key, .. } if native => key.program().map(|p| p.describe()),
                _ => None,
            };
            let program = program.unwrap_or_else(|| format!("{} words", words.len()));
            let detail = format_args!("{program}, {} received, {} public values", run.sent.len(), arena.public_values());
            crate::slab::trace(&format!("verify: receiver {k} ({:?})", run.kind), start, detail);
        }
        if arena.failed() || !arena.all_received() || t != arena.scratch().len() as u64 {
            *failed = true;
            return;
        }
        // The claims count their outputs from the list's end, which holds up to a million entries.
        let read = run.claims.iter().map(|c| at(c.j).saturating_add(1)).max().unwrap_or(0);
        let hs = arena.scratch()[arena.scratch().len().saturating_sub(read)..].to_vec();
        *out = hs.into_iter().map(|h| arena.carried(h)).collect();
        *drawn = arena.point().to_vec();
        if arena.failed() {
            *failed = true;
            return;
        }
        if !native {
            *store = arena.into_store();
        }
        if let Some(log) = log {
            let Some(words) = run.statement.words() else {
                *failed = true;
                return;
            };
            log.push(ReceiverRun { kind, a, b, words: words.into_owned(), received: run.sent.clone(), drawn: drawn.clone() });
        }
        *last = Some((at(k), alg));
    }

    fn seal(&mut self) {
        let Some((k, alg)) = self.last.take() else {
            return self.fail();
        };
        match alg.seal(self.receivers, &self.runs[k], &mut self.tx) {
            Some(q) => self.queries.extend(q),
            None => self.fail(),
        }
    }

    fn claim(&mut self, j: u64, b: u64, n: u64, b2: u64, n2: u64, sel: u64, m: u64) {
        let value = self.out.iter().rev().nth(at(j)).cloned();
        let point = match (&value, self.range(b, n), self.range(b2, n2), m <= 64) {
            (Some(_), Some(x), Some(y), true) => {
                let bits = (0..m).map(|u| if (sel >> u) & 1 == 1 { E::ONE } else { E::ZERO });
                x.iter().chain(y).copied().chain(bits).collect::<Vec<_>>()
            }
            _ => return self.fail(),
        };
        self.claims.push((point, value.expect("checked")));
    }

    fn batch(&mut self) {
        let Ending::Batch(words, sent) = &self.ending else {
            return self.fail();
        };
        if self.failed {
            return;
        }
        match A::batch(self.receivers, &self.claims, words, sent, &mut self.tx) {
            Some(r) => self.reduced = Some(r),
            None => self.fail(),
        }
    }

    fn hbatch(&mut self, base: u64) {
        let Ending::Hiding { words, sent, .. } = &self.ending else {
            return self.fail();
        };
        let Ok(base) = usize::try_from(base) else {
            return self.fail();
        };
        if self.failed || self.claims.is_empty() {
            return self.fail();
        }
        match A::hbatch(self.receivers, &self.claims, words, sent, base, &mut self.tx) {
            Some((r, q)) => {
                self.reduced = Some(r);
                self.queries.extend(q);
            }
            None => self.fail(),
        }
    }

    fn fold(&mut self, slots: u64) {
        if self.failed || !matches!(self.ending, Ending::Hiding { .. }) {
            return self.fail();
        }
        match A::fold(self.receivers, &mut self.tx, &self.queries) {
            Some(q) if q.as_ref().is_none_or(|q| q.terms.iter().all(|&(s, _)| (s as u64) < slots)) => self.bank = q,
            _ => self.fail(),
        }
    }

    fn fail(&mut self) {
        self.failed = true;
    }
}

/// The evaluation the compiled code was given.
///
/// # Safety
/// `cx` is the address [`verify_with`] passed for the duration of its calls into the compiled
/// code, and nothing else borrows the evaluation meanwhile.
unsafe fn flat<'b>(cx: u64) -> &'b mut dyn FlatOps {
    unsafe { &mut **(cx as usize as *mut &mut dyn FlatOps) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_word(cx: u64, i: u64) -> u64 {
    unsafe { flat(cx) }.word(i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_absorb_word(cx: u64, t: u64, w: u64) -> u64 {
    unsafe { flat(cx) }.absorb_word(w);
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_align(cx: u64, t: u64) -> u64 {
    unsafe { flat(cx) }.align();
    t
}

#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
unsafe extern "C" fn fl_run(cx: u64, t: u64, k: u64, kind: u64, a: u64, b: u64, base: u64, sends: u64, prods: u64) -> u64 {
    unsafe { flat(cx) }.run(k, kind, a, b, base, sends, prods);
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_seal(cx: u64, t: u64) -> u64 {
    unsafe { flat(cx) }.seal();
    t
}

#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
unsafe extern "C" fn fl_claim(cx: u64, t: u64, j: u64, b: u64, n: u64, b2: u64, n2: u64, sel: u64, m: u64) -> u64 {
    unsafe { flat(cx) }.claim(j, b, n, b2, n2, sel, m);
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_batch(cx: u64, t: u64) -> u64 {
    unsafe { flat(cx) }.batch();
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_hbatch(cx: u64, t: u64, base: u64) -> u64 {
    unsafe { flat(cx) }.hbatch(base);
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_fold(cx: u64, t: u64, slots: u64) -> u64 {
    unsafe { flat(cx) }.fold(slots);
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_fail(cx: u64, t: u64) -> u64 {
    unsafe { flat(cx) }.fail();
    t
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::GF2_64;

    const M: u64 = u64::MAX;

    fn el(x: u64) -> BinExt {
        BinExt::from_gf64(GF2_64(x))
    }

    /// `f` on an evaluation after a run that left the outputs `[11, 12]` and drew `[21, 22, 23]`:
    /// its value, the claims and whether the evaluation failed.
    fn run(f: &dyn Fn(u64) -> u64) -> (u64, Vec<(Vec<BinExt>, BinExt)>, bool) {
        let mut flat = Flat::<Plain, BinExt> {
            receivers: Receivers::Lean,
            words: vec![5],
            runs: Vec::new(),
            ending: Ending::Direct,
            tx: BinTranscript::from_aligned_state([0; 25]),
            failed: false,
            last: None,
            store: Store::default(),
            out: vec![el(11), el(12)],
            drawn: vec![el(21), el(22), el(23)],
            claims: Vec::new(),
            reduced: None,
            queries: Vec::new(),
            bank: None,
            log: None,
        };
        let v = {
            let mut ops: &mut dyn FlatOps = &mut flat;
            f(&mut ops as *mut &mut dyn FlatOps as usize as u64)
        };
        (v, flat.claims, flat.failed)
    }

    /// `fl_claim` reads the output, the draws and the selector bits its descriptor names, and a
    /// descriptor that names anything else, at any word, fails the evaluation and does not panic.
    #[test]
    fn a_claim_past_the_runs_outputs_or_draws_fails_the_evaluation() {
        let claim = |j, b, n, b2, n2, sel, m| run(&|cx| unsafe { fl_claim(cx, 0, j, b, n, b2, n2, sel, m) });
        let (_, claims, failed) = claim(1, 3, 2, 1, 1, 2, 2);
        assert!(!failed);
        assert_eq!(claims, vec![(vec![el(21), el(22), el(23), BinExt::ZERO, BinExt::ONE], el(11))]);
        for (what, (_, claims, failed)) in [
            ("output 2 of 2", claim(2, 1, 1, 0, 0, 0, 0)),
            ("output 2^64 - 1", claim(M, 1, 1, 0, 0, 0, 0)),
            ("draws from before the first", claim(0, 4, 1, 0, 0, 0, 0)),
            ("draws past the last", claim(0, 2, 3, 0, 0, 0, 0)),
            ("2^64 - 1 draws", claim(0, 3, M, 0, 0, 0, 0)),
            ("second range past the last", claim(0, 1, 1, 1, M, 0, 0)),
            ("second range from 2^64 - 1", claim(0, 1, 1, M, 1, 0, 0)),
            ("65 selector bits", claim(0, 1, 1, 0, 0, 0, 65)),
        ] {
            assert!(failed && claims.is_empty(), "{what}");
        }
    }

    /// The other operations outside their terms.
    #[test]
    fn operations_outside_their_terms_fail_the_evaluation() {
        assert_eq!(run(&|cx| unsafe { fl_word(cx, 0) }), (5, vec![], false));
        assert_eq!(run(&|cx| unsafe { fl_word(cx, 1) | fl_word(cx, M) }), (0, vec![], false));
        let fails: [(&str, &dyn Fn(u64) -> u64); 6] = [
            ("no such run", &|cx| unsafe { fl_run(cx, 0, M, 0, 0, 0, 0, 0, 0) }),
            ("a product check with no run", &|cx| unsafe { fl_seal(cx, 0) }),
            ("a claim batch at the direct ending", &|cx| unsafe { fl_batch(cx, 0) }),
            ("a hiding batch at the direct ending", &|cx| unsafe { fl_hbatch(cx, 0, M) }),
            ("a bank fold at the direct ending", &|cx| unsafe { fl_fold(cx, 0, M) }),
            ("fail", &|cx| unsafe { fl_fail(cx, 0) }),
        ];
        for (what, f) in fails {
            assert!(run(f).2, "{what}");
        }
    }
}
