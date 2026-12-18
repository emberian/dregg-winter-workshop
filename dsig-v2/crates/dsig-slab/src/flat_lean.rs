//! The transparent slab verifier's sequence compiled from Lean: `dsig-v2/lean/Dsig/Verifier/FlatC.lean`,
//! linked by `build.rs` as `dsig_flat`. `FlatC.verify` binds the statement, runs every
//! coprocessor's receiver in order on one transcript with its claims collected, and ends with the
//! claim batch or the claims as they are, aligned for the opening; `Dsig.Verifier.FlatCModel`
//! (`verify_spec`) and `Dsig.Verifier.FlatCDraws` (`accepts_runs`) say what it computes. This
//! module supplies its operations (`fl_*`) over one evaluation, [`Flat`], whose address the
//! compiled code carries:
//!
//! * `fl_word(i)`: word `i` of the flat statement ([`statement`]), zero past it;
//! * `fl_absorb_word(t, w)`, `fl_align(t)`: the transcript's `absorb_word` and `align`;
//! * `fl_run(t, k, kind, a, b)`: run `k`'s receiver, the compiled export of its kind
//!   ([`FlatRun::receive`]: `wr_receive`, `im_receive`, `ax_receive`, `sw_wiring_receive t a b`) over one
//!   [`crate::intmul_lean::Arena`] on the shared transcript, with run `k`'s statement words, proof
//!   values and labels ([`FlatRun`]); a run of another kind than `kind`, a failed evaluation, a
//!   proof value left unread or a token that is not the scratch list's length fails the
//!   evaluation. The run's scratch values and drawn challenges are what `fl_claim` reads next;
//! * `fl_claim(t, j, b, n, b', n', sel, m)`: the claim whose value is the run's scratch entry `j`
//!   from the end and whose point is the `n` challenges the run drew starting `b` before its last
//!   draw, the `n'` starting `b'` before it, then the low `m` bits of `sel` (`FlatCModel.claimOf`);
//!   a read past the run's scratch list or draws fails the evaluation;
//! * `fl_batch(t)`: the claim batch's receiver (`crate::claim_batch_lean::receive`, not deferred)
//!   on every claim collected, its reduced claim kept; `fl_fail(t)`.
//!
//! No index is computed here: every count, offset and claim descriptor is a word of the flat
//! statement, read by the compiled code. A failure is a refusal; nothing is retried.
//!
//! The flat statement's words are the Rust caller's: the binding words (transparent_binding),
//! each run's header words (its coprocessor's public header in recording mode), its receiver's
//! statement words and proof values, and its claims' descriptors (each coprocessor's flat_run).
//! That they are the plan's is a precondition of the caller, as each receiver's header is.
use dsig_binfield::{BinExt, BinTranscript};

use crate::hidden::Plain;
use crate::intmul_lean::{Arena, Labels};
use crate::layout::{Layout, SegId};
use crate::slab::Claim;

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

/// A receiver's compiled export run on an arena: the arena, the statement words it was made with,
/// and the record's `a`, `b`; the token after it.
pub(crate) type Receive = fn(&mut Arena<'_, Plain>, &[u64], u64, u64) -> u64;

/// One coprocessor run of the flat statement: its record's words (kind, `a`, `b`, the header
/// words its public header absorbs, the claims) and what its receiver reads (statement words,
/// labels, the proof's values in the order it receives them), with the export of its kind.
pub(crate) struct FlatRun {
    pub kind: Kind,
    pub receive: Receive,
    pub a: u64,
    pub b: u64,
    pub header: Vec<u64>,
    pub claims: Vec<ClaimAt>,
    pub words: Vec<u64>,
    pub labels: Labels,
    pub sent: Vec<BinExt>,
}

/// The flat statement's words (`FlatC`'s module doc, "The words"): the ending (`1` with the
/// claim batch), the binding words' and runs' counts, the binding words, the runs' record offsets,
/// then each record.
pub(crate) fn statement(binding: &[u64], runs: &[FlatRun], batched: bool) -> Vec<u64> {
    let mut out = vec![u64::from(batched), binding.len() as u64, runs.len() as u64];
    out.extend_from_slice(binding);
    let table = out.len();
    out.resize(table + runs.len(), 0);
    for (k, r) in runs.iter().enumerate() {
        out[table + k] = out.len() as u64;
        out.extend([r.kind as u64, r.a, r.b, r.header.len() as u64]);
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
pub struct ReceiverRun {
    pub kind: u64,
    pub a: u64,
    pub b: u64,
    pub words: Vec<u64>,
    pub received: Vec<BinExt>,
    pub drawn: Vec<BinExt>,
}

/// What the flat verifier hands to the opening: the claims collected, and the claim batch's
/// reduced claim when it ran.
pub(crate) struct Verdict {
    pub claims: Vec<Claim>,
    pub reduced: Option<Claim>,
}

/// One evaluation of `FlatC.verify`.
struct Flat {
    words: Vec<u64>,
    runs: Vec<FlatRun>,
    /// The claim batch's statement words and proof values.
    batch: Option<(Vec<u64>, Vec<BinExt>)>,
    tx: BinTranscript,
    failed: bool,
    /// The last run's scratch values and drawn challenges.
    out: Vec<BinExt>,
    drawn: Vec<BinExt>,
    claims: Vec<Claim>,
    reduced: Option<Claim>,
    /// Each receiver's run, when asked for ([`verify_logged`]).
    log: Option<Vec<ReceiverRun>>,
}

/// Run `FlatC.verify` on the flat statement of `binding` and `runs` (and, with `batch`, the claim
/// batch's words and proof values), from a fresh transcript: the transcript, aligned where the
/// opening starts, and the verdict; `None` when the evaluation failed.
pub(crate) fn verify(
    binding: &[u64],
    runs: Vec<FlatRun>,
    batch: Option<(Vec<u64>, Vec<BinExt>)>,
) -> Option<(BinTranscript, Verdict)> {
    verify_with(binding, runs, batch, false).map(|(t, v, _)| (t, v))
}

/// [`verify`], with each receiver's run ([`ReceiverRun`]) in the order run.
pub(crate) fn verify_logged(
    binding: &[u64],
    runs: Vec<FlatRun>,
    batch: Option<(Vec<u64>, Vec<BinExt>)>,
) -> Option<(BinTranscript, Verdict, Vec<ReceiverRun>)> {
    verify_with(binding, runs, batch, true).map(|(t, v, log)| (t, v, log.unwrap_or_default()))
}

fn verify_with(
    binding: &[u64],
    runs: Vec<FlatRun>,
    batch: Option<(Vec<u64>, Vec<BinExt>)>,
    log: bool,
) -> Option<(BinTranscript, Verdict, Option<Vec<ReceiverRun>>)> {
    let words = statement(binding, &runs, batch.is_some());
    let mut f = Flat {
        words,
        runs,
        batch,
        tx: BinTranscript::from_aligned_state([0; 25]),
        failed: false,
        out: Vec::new(),
        drawn: Vec::new(),
        claims: Vec::new(),
        reduced: None,
        log: log.then(Vec::new),
    };
    let cx = &mut f as *mut Flat as usize as u64;
    // SAFETY: the compiled code reaches `f` only through the operations below, each given `cx`,
    // and `f` is not otherwise used until the calls return.
    if unsafe { fl_words_ok(cx) } != 1 {
        return None;
    }
    // SAFETY: as above.
    unsafe { fl_verify(cx, 0) };
    if f.failed || f.batch.is_some() != f.reduced.is_some() {
        return None;
    }
    Some((f.tx, Verdict { claims: f.claims, reduced: f.reduced }, f.log))
}

impl Flat {
    fn fail(&mut self) {
        self.failed = true;
    }

    fn run(&mut self, k: u64, kind: u64, a: u64, b: u64) {
        let Flat { runs, tx, out, drawn, failed, log, .. } = self;
        let Some(run) = runs.get(k as usize).filter(|r| r.kind as u64 == kind) else {
            *failed = true;
            return;
        };
        let mut alg = Plain;
        let mut arena = Arena::new(&mut alg, tx, run.labels, &run.sent, &run.words);
        let t = (run.receive)(&mut arena, &run.words, a, b);
        if arena.failed() || !arena.all_received() || t != arena.scratch().len() as u64 {
            *failed = true;
            return;
        }
        let hs = arena.scratch().to_vec();
        *out = hs.into_iter().map(|h| arena.carried(h)).collect();
        *drawn = arena.point().to_vec();
        if arena.failed() {
            *failed = true;
        }
        if let Some(log) = log {
            log.push(ReceiverRun { kind, a, b, words: run.words.clone(), received: run.sent.clone(), drawn: drawn.clone() });
        }
    }

    /// The `n` draws starting `b` before the last.
    fn range(&self, b: u64, n: u64) -> Option<&[BinExt]> {
        let start = (self.drawn.len() as u64).checked_sub(b)?;
        (n <= b).then(|| &self.drawn[start as usize..(start + n) as usize])
    }

    #[allow(clippy::too_many_arguments)]
    fn claim(&mut self, j: u64, b: u64, n: u64, b2: u64, n2: u64, sel: u64, m: u64) {
        let value = (self.out.len() as u64).checked_sub(j + 1).map(|i| self.out[i as usize]);
        let point = match (value, self.range(b, n), self.range(b2, n2), m <= 64) {
            (Some(_), Some(x), Some(y), true) => {
                let bits = (0..m).map(|u| BinExt::from_bit((sel >> u) & 1 == 1));
                x.iter().chain(y).copied().chain(bits).collect::<Vec<_>>()
            }
            _ => return self.fail(),
        };
        self.claims.push((point, value.expect("checked")));
    }

    fn batch(&mut self) {
        let Some((words, sent)) = &self.batch else {
            return self.fail();
        };
        let points: Vec<&[BinExt]> = self.claims.iter().map(|(z, _)| z.as_slice()).collect();
        let values = self.claims.iter().map(|(_, v)| *v).collect();
        match crate::claim_batch_lean::receive(&mut Plain, &mut self.tx, words, &points, values, None, sent) {
            Some(r) => self.reduced = Some((r.point, r.value)),
            None => self.fail(),
        }
    }
}

/// The evaluation the compiled code was given.
///
/// # Safety
/// `cx` is the address [`verify`] passed for the duration of its calls into the compiled code,
/// and nothing else borrows the evaluation meanwhile.
unsafe fn flat<'b>(cx: u64) -> &'b mut Flat {
    unsafe { &mut *(cx as usize as *mut Flat) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_word(cx: u64, i: u64) -> u64 {
    unsafe { flat(cx) }.words.get(i as usize).copied().unwrap_or(0)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_absorb_word(cx: u64, t: u64, w: u64) -> u64 {
    unsafe { flat(cx) }.tx.absorb_word(b"dsig-slab/flat", w);
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_align(cx: u64, t: u64) -> u64 {
    unsafe { flat(cx) }.tx.align();
    t
}

#[unsafe(no_mangle)]
unsafe extern "C" fn fl_run(cx: u64, t: u64, k: u64, kind: u64, a: u64, b: u64) -> u64 {
    unsafe { flat(cx) }.run(k, kind, a, b);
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
unsafe extern "C" fn fl_fail(cx: u64, t: u64) -> u64 {
    unsafe { flat(cx) }.fail();
    t
}
