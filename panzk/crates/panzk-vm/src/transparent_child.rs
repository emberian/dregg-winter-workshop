//! The transcript of a transparent child proof, laid out for a parent book.
//!
//! A transparent `SemVm` proof ([`SemVmBinPcsProof`]) is verified by one word duplex
//! (`dsig_binfield::BinTranscript`, no labels and no lengths): what the verifier does is a
//! function of the words it absorbs and the words it draws. A parent that establishes its
//! children runs that function as regions of its own book
//! (`PanZk.Zkvm.TransparentRun`), reading both word streams from its heap.
//!
//! This module is the native side of that:
//!
//! * [`SemVmProgram::record_binpcs_child`] runs the complete native verification of a child
//!   (everything [`SemVmProgram::verify`] does under a [`SemBinPcsPolicy`]) and returns the
//!   [`TransparentChildTrace`]: every absorbed word, every 17-word block a draw exposed, the
//!   schedule of duplex calls, the transcript position at the start of each coprocessor run, and
//!   the table claims each run returned.
//! * [`TransparentChildTrace::replay`] is the statement that ties the two streams to one duplex
//!   run, written from the duplex's definition.
//! * [`TransparentChildTrace::arena`] is the heap a book reads the streams from, the child's
//!   opening's arena ([`TransparentChild::opening_arena`]) included, and [`run_book_on_trace`]
//!   executes a book on it.
//! * [`q22_leaf_child`] and [`TransparentChild::fixture_files`] are the fixture the Lean emitter
//!   reads (`artifacts/sem_vm/transparent_q22/`, written by the
//!   `record_shapes` example and compared by the `transparent_child` integration tests).
//!
//! The run positions and claims are collected by a thread-local log that the verifier's
//! coprocessor runs append to only while a recording is active.
//!
//! A recording is of a proof over either challenge field. A parent book reads a child over `GF(2^320)`, the field of
//! SemVM's extension values, so what lays a trace out for one ([`TransparentChildTrace::arena`],
//! [`TransparentChild::opening_arena`]) is of that field; the fixture files, which the emitter of an L1 key reads too,
//! are of both.

use std::cell::RefCell;
use std::fmt::Write as _;

use dsig_binfield::{BinExt, BinPcsParams, BinPcsProof, BinTarget, BinTranscript, ChallengeField, GF2_64};
use dsig_binfield::transcript::swap_chain_tap;
use dsig_field::duplex::{DUPLEX_BLOCK, DUPLEX_RATE, duplex_tap_cursor, with_duplex_tap};
use dsig_field::keccak::{DOMAIN_DUPLEX, keccak_p12};
use dsig_slab::Claim;

use crate::dag_pcd::DagPcdError;
use crate::gigacircuit_ram::{embedded_gigacircuit_shard_program, q22_registered_leaf_execution};
use crate::sem_vm::{PROTOCOL_BINPCS, SemBinPcsPolicy, SemField, SemOutcome, SemProveOptions, SemTraceShape, SemVmBinPcsProof, SemVmError, SemVmProgram, SemVmStatement};

/// A position in the child's transcript.
///
/// `absorbed` counts every word absorbed so far, whether its block has been permuted or is
/// still pending (`pending` of them are). `squeeze_blocks` and `calls` count the blocks exposed
/// and the duplex calls made so far. `squeeze_pos` is the next unread word of the last exposed
/// block when the duplex is drawing, `None` when it is absorbing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunCursor {
    pub name: String,
    pub absorbed: usize,
    pub squeeze_blocks: usize,
    pub calls: usize,
    pub pending: usize,
    pub squeeze_pos: Option<usize>,
}

impl RunCursor {
    fn at(name: &str, t: &BinTranscript) -> Self {
        let (flushed, squeeze_blocks, calls) = duplex_tap_cursor();
        let pending = t.pending_len();
        Self { name: name.into(), absorbed: flushed + pending, squeeze_blocks, calls, pending, squeeze_pos: t.squeeze_pos() }
    }
}

/// The two word streams of one verification of a transparent child over the challenge field `E`, and where its parts
/// start.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransparentChildTrace<E: ChallengeField = BinExt> {
    /// Every absorbed word, in order.
    pub absorbed: Vec<u64>,
    /// The 17 rate words each drawing call exposed, in order. A draw reads a prefix of a block.
    pub squeezed: Vec<[u64; DUPLEX_RATE]>,
    /// Per duplex call, how many words of `absorbed` it took (at most 16) and whether it exposed
    /// a block. When words were still pending as the opening's verifier returned, the recorder
    /// closes the transcript, and the last call is that closing one (it exposes nothing; the
    /// native verifier does not make it).
    pub calls: Vec<(usize, bool)>,
    /// The position at the start of each coprocessor run, before `SlabVerifier::run` absorbs the
    /// run's counter word, in run order.
    pub runs: Vec<RunCursor>,
    /// The table claims `(point, value)` each run returned, aligned with `runs`.
    pub claims: Vec<Vec<Claim<E>>>,
    /// The position after the last run, before the claim batch.
    pub end: RunCursor,
    /// The position where `pcs::verify_bound` resumes: absorbing, nothing pending.
    pub opening_start: RunCursor,
    /// For each run whose coprocessor gives its parameters to a Lean verifier family: its index
    /// in `runs`, the family's name and the parameter words, in run order. `pointer_link` is
    /// `dsig_slab::PointerLinkCo::transparent_shape` (every link run); `field` is
    /// `SimdBinExtMulCo::transparent_shape` (a field run whose system is bound by its segment;
    /// one bound by its digest has no parameters and no entry).
    pub run_shapes: Vec<(usize, String, Vec<u64>)>,
    /// What the claim batch reads of the layout to weigh each table claim at the batch's point
    /// (`dsig_slab::Layout::tiling_shape`): the tiling part of [`Self::closing_parameters`].
    pub tiling: Vec<u64>,
    /// The claims the opening is checked against (`SlabVerifier::opening_claims`): under a
    /// batched layout one, the batch's point (`committed_vars` coordinates) and value.
    pub opening_claims: Vec<Claim<E>>,
}

/// A claim as the words of its point's coordinates and of its value: the log is of a verification over any field.
type WordClaim = (Vec<Vec<GF2_64>>, Vec<GF2_64>);

#[derive(Default)]
struct RunLog {
    runs: Vec<RunCursor>,
    claims: Vec<Vec<WordClaim>>,
    claims_before: usize,
    end: Option<RunCursor>,
    opening_start: Option<RunCursor>,
    run_shapes: Vec<(usize, String, Vec<u64>)>,
    tiling: Option<Vec<u64>>,
    opening_claims: Vec<WordClaim>,
    /// Each run, the end of the runs and the start of the opening: the name, and how many events a chain transcript had recorded.
    marks: Vec<(String, usize)>,
}

/// How many events this thread's recorder of a chain transcript holds (`0` without one).
fn chain_events() -> usize {
    let tap = swap_chain_tap(None);
    let n = tap.as_ref().map_or(0, Vec::len);
    swap_chain_tap(tap);
    n
}

/// `f`, and where each part of the verifications in it started on a chain transcript recorded around it
/// ([`dsig_binfield::transcript::with_chain_tap`]): the name of a coprocessor's run, `end` after the last, `opening_start`, each
/// with the number of events before it.
#[cfg_attr(not(feature = "full"), allow(dead_code))] // its callers are in `solana_squared`
/// The ledger records the same transcript marks as the VM proof producer.
pub fn with_marks<R>(f: impl FnOnce() -> R) -> (R, Vec<(String, usize)>) {
    let (r, log) = with_run_log(f);
    (r, log.marks)
}

thread_local! {
    static RUN_LOG: RefCell<Option<RunLog>> = const { RefCell::new(None) };
}

/// Collect the runs of `f` on this thread. The guard puts the caller's log back on return and
/// on unwinding.
fn with_run_log<R>(f: impl FnOnce() -> R) -> (R, RunLog) {
    struct Guard(Option<RunLog>);
    impl Drop for Guard {
        fn drop(&mut self) {
            RUN_LOG.with(|slot| slot.replace(self.0.take()));
        }
    }
    let _guard = Guard(RUN_LOG.with(|slot| slot.replace(Some(RunLog::default()))));
    let res = f();
    (res, RUN_LOG.with(|slot| slot.take()).expect("recording scope lost its log"))
}

fn log(f: impl FnOnce(&mut RunLog)) {
    RUN_LOG.with(|slot| {
        if let Some(log) = slot.borrow_mut().as_mut() {
            f(log);
        }
    });
}

/// A coprocessor run `name` starts on `t`; the verifier holds `claims_before` claims.
pub(crate) fn run_starts(name: &str, t: &BinTranscript, claims_before: usize) {
    log(|l| {
        l.runs.push(RunCursor::at(name, t));
        l.claims_before = claims_before;
        l.marks.push((name.into(), chain_events()));
    });
}

/// The run that started last was accepted; `claims` is every claim the verifier holds.
pub(crate) fn run_ends<E: ChallengeField>(claims: &[Claim<E>]) {
    log(|l| l.claims.push(as_words(&claims[l.claims_before..])));
}

fn as_words<E: ChallengeField>(claims: &[Claim<E>]) -> Vec<WordClaim> {
    claims.iter().map(|(z, v)| (z.iter().map(|x| x.words().to_vec()).collect(), v.words().to_vec())).collect()
}

/// The logged claims of a verification over `E`.
fn of_words<E: ChallengeField>(claims: Vec<WordClaim>) -> Vec<Claim<E>> {
    let cast = |x: &Vec<GF2_64>| {
        assert_eq!(x.len(), E::WORDS, "the log is of a verification over the trace's field");
        E::from_words(x)
    };
    claims.iter().map(|(z, v)| (z.iter().map(cast).collect(), cast(v))).collect()
}

/// The run that ended last belongs to the Lean verifier family `family`; `shape` gives its
/// parameter words, or `None` when the run has none. Evaluated only while a recording is active.
pub(crate) fn run_shape(family: &str, shape: impl FnOnce() -> Option<Vec<u64>>) {
    log(|l| {
        let run = l.runs.len().checked_sub(1).expect("a run shape follows its run");
        if let Some(words) = shape() {
            l.run_shapes.push((run, family.into(), words));
        }
    });
}

/// Every coprocessor run was accepted; the claim batch follows on `t`. `tiling` gives the
/// layout's `tiling_shape`; evaluated only while a recording is active.
pub(crate) fn runs_end(t: &BinTranscript, tiling: impl FnOnce() -> Vec<u64>) {
    log(|l| {
        l.end = Some(RunCursor::at("end", t));
        l.tiling = Some(tiling());
        l.marks.push(("end".into(), chain_events()));
    });
}

/// The claim batch was accepted, giving `claims` for the opening, and `t` is aligned; the
/// opening follows.
pub(crate) fn opening_starts<E: ChallengeField>(t: &BinTranscript, claims: &[Claim<E>]) {
    log(|l| {
        l.opening_start = Some(RunCursor::at("opening_start", t));
        l.opening_claims = as_words(claims);
        l.marks.push(("opening_start".into(), chain_events()));
    });
}

impl SemVmProgram {
    /// Verify a transparent proof as [`Self::verify`] does under a [`SemBinPcsPolicy`], opening
    /// included, and return its transcript. `Err` exactly when that verifier returns `Err`, with
    /// the same error: the verification recorded is that function's.
    pub fn record_binpcs_child<E: SemField>(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy<E>,
        proof: &SemVmBinPcsProof<E>,
    ) -> Result<TransparentChildTrace<E>, SemVmError> {
        self.record_binpcs_header(stmt, policy, proof, |_, _, _| ()).map(|(t, _, ())| t)
    }

    /// Keep the bound parameters and the requested header details with the
    /// recorded trace. All three are returned only after the opening verifies.
    /// The ledger serializes the same header as the child verifier.
    pub fn record_binpcs_header<E: SemField, H>(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy<E>,
        proof: &SemVmBinPcsProof<E>,
        describe: impl FnOnce(&BinPcsParams, &dsig_slab::Layout, &[u8]) -> H,
    ) -> Result<(TransparentChildTrace<E>, dsig_binfield::pcs::BoundStatement, H), SemVmError> {
        // The child verifier book has no family for a Twist run: a recording with one would be
        // a transcript the book does not replay.
        self.refuse_twist(&proof.trace_shape, "the transparent child recorder")?;
        let ((verified, log), tap) = with_duplex_tap(|| {
            with_run_log(|| {
                // The tap holds permuted blocks only: closing the transcript permutes whatever
                // the opening's verifier left pending, so `absorbed` is every absorbed word.
                self.verify_binpcs_transcript(stmt, policy, proof, describe).map(|(mut t, bound, header)| {
                    t.align();
                    (bound, header)
                })
            })
        });
        let (bound, header) = verified?;
        assert!(
            tap.calls.iter().enumerate().all(|(i, c)| c.reset == (i == 0)),
            "a transparent verification is one duplex run from the zero state"
        );
        // `SlabVerifier` absorbs its run counter first in every run, so run `i`'s cursor is at a
        // word `i` exactly when no run was made outside the log.
        assert!(
            log.runs.len() == log.claims.len() && log.runs.iter().enumerate().all(|(i, r)| tap.absorbed.get(r.absorbed) == Some(&(i as u64))),
            "every coprocessor run of the verification has a cursor"
        );
        let trace = TransparentChildTrace {
            absorbed: tap.absorbed,
            squeezed: tap.squeezed,
            calls: tap.calls.iter().map(|c| (c.blk_len, c.is_squeeze)).collect(),
            runs: log.runs,
            claims: log.claims.into_iter().map(of_words).collect(),
            end: log.end.expect("an accepted verification passed the end of its runs"),
            opening_start: log.opening_start.expect("an accepted verification reached its opening"),
            run_shapes: log.run_shapes,
            tiling: log.tiling.expect("an accepted verification passed the end of its runs"),
            opening_claims: of_words(log.opening_claims),
        };
        Ok((trace, bound, header))
    }
}

/// The words a field value of `limbs` words takes in the exports stream: its limbs and one zero word, a whole number
/// of cells for either field (`PanZk.Zkvm.TransparentVm.exportWords`).
pub const fn export_words(limbs: usize) -> usize {
    limbs + 1
}

/// [`export_words`] of a value of `GF(2^320)`: three cells.
pub const EXPORT_WORDS: usize = export_words(5);

/// Append `stream` to `words` from the next cell boundary; its first cell.
fn push_stream(words: &mut Vec<u64>, stream: impl IntoIterator<Item = u64>) -> u64 {
    if !words.len().is_multiple_of(2) {
        words.push(0);
    }
    let cell = (words.len() / 2) as u64;
    words.extend(stream);
    cell
}

impl<E: ChallengeField> TransparentChildTrace<E> {
    /// Whether `squeezed` is what the word duplex exposes on `absorbed` under the schedule
    /// `calls` (`notes/wire.md` 2.1): from the zero state, each call xors its words into state
    /// words `0..k`, the pad byte into word `k` and `0x80` into the top byte of word 16, and
    /// applies `Keccak-p[1600, 12]`; a drawing call exposes state words `0..17`. Every word of
    /// `absorbed` and every block of `squeezed` must be used.
    ///
    /// This binds each absorbed word that a later draw follows. Words absorbed after the last
    /// draw reach no block.
    pub fn replay(&self) -> bool {
        let mut state = [0u64; 25];
        let (mut words, mut blocks) = (self.absorbed.iter(), self.squeezed.iter());
        for &(blk_len, is_squeeze) in &self.calls {
            if !duplex_call(&mut state, blk_len, &mut words) {
                return false;
            }
            if is_squeeze && blocks.next().is_none_or(|b| b[..] != state[..DUPLEX_RATE]) {
                return false;
            }
        }
        words.next().is_none() && blocks.next().is_none()
    }

    /// The duplex state the opening resumes from: the state after the calls before
    /// [`Self::opening_start`] on [`Self::absorbed`], from the zero state.
    pub fn opening_state(&self) -> [u64; 25] {
        let mut state = [0u64; 25];
        let mut words = self.absorbed.iter();
        for &(blk_len, _) in &self.calls[..self.opening_start.calls] {
            assert!(duplex_call(&mut state, blk_len, &mut words), "the recorded calls absorb the recorded words");
        }
        state
    }

    /// The exports stream and each run's first word in it, each field element in
    /// [`export_words`] words: its limbs, `c0` first, then a zero word no step reads, so
    /// that every exports offset is a whole number of cells and runs whose programs differ only
    /// in where their part starts share one region (`TransparentVm.exportWords`). A run's part is, for each of its table claims in order, the point's
    /// coordinates and then the value; whatever else a run exports later follows its table
    /// claims, before the next run's first word. After the last run's part comes the claim
    /// batch's part ([`Self::closing_export_start`]): each opening claim's point and value
    /// ([`Self::opening_claims`]).
    pub fn exports(&self) -> (Vec<u64>, Vec<usize>) {
        let mut words = Vec::new();
        let push = |words: &mut Vec<u64>, x: &E| {
            words.extend(x.words().iter().map(|limb| limb.0));
            words.push(0);
        };
        let mut starts = Vec::with_capacity(self.claims.len());
        for run in &self.claims {
            starts.push(words.len());
            for (point, value) in run {
                point.iter().chain([value]).for_each(|x| push(&mut words, x));
            }
        }
        for (point, value) in &self.opening_claims {
            point.iter().chain([value]).for_each(|x| push(&mut words, x));
        }
        (words, starts)
    }

    /// The first word of the claim batch's part of the exports stream: past every run's part.
    pub fn closing_export_start(&self) -> usize {
        export_words(E::WORDS) * self.claims.iter().flatten().map(|(point, _)| point.len() + 1).sum::<usize>()
    }

    /// The parameters of the Lean closing step (`PanZk.Zkvm.TransparentClosing`, the `closing`
    /// line of `shape.txt`): the claims' variables, the batch point's variables, the number of
    /// table claims, [`Self::tiling`], then per table claim in claim order two words: the set of
    /// coordinates of its point that are the constants zero or one (bit `i` for coordinate `i`),
    /// and those constants' bits. The step checks each such coordinate against its constant.
    pub fn closing_parameters(&self) -> Vec<u64> {
        let claims: Vec<&Claim<E>> = self.claims.iter().flatten().collect();
        let claim_vars = claims.first().map_or(0, |(point, _)| point.len());
        let batch_vars = self.opening_claims.first().map_or(0, |(point, _)| point.len());
        let mut out = vec![claim_vars as u64, batch_vars as u64, claims.len() as u64];
        out.extend(&self.tiling);
        for (point, _) in claims {
            let bits = |c: E| point.iter().enumerate().filter(|&(_, &x)| x == c).fold(0u64, |acc, (i, _)| acc | 1 << i);
            let ones = bits(E::ONE);
            out.extend([bits(E::ZERO) | ones, ones]);
        }
        out
    }

    /// The heap a book reads this trace from, as arena words (cell `c` is words `2c, 2c + 1`),
    /// and the descriptor's cell pointer.
    ///
    /// The heap starts with `opening`, the opening's arena
    /// ([`TransparentChild::opening_arena`]): the opening's regions read it at the cells the
    /// standalone opening program reads, from cell 0 (`PanZk.Zkvm.TransparentEmit.book`). The
    /// descriptor follows in two cells, `[absorbed_ptr, squeezed_ptr]` and `[exports_ptr, 0]`,
    /// each pointer a stream's first cell (the book does not read the last word). Then come the
    /// absorbed words before the opening, the blocks drawn before it concatenated (block `b` is
    /// stream words `17b .. 17b + 17`) followed by the 25 words of the duplex state the opening
    /// resumes from ([`Self::opening_state`]), and `exports`, each from a cell boundary: word `w`
    /// of a stream is half `w % 2` of cell `ptr + w / 2`.
    pub fn arena(&self, exports: &[u64], opening: &[u64]) -> (Vec<u64>, u64) {
        let start = &self.opening_start;
        let mut words = opening.to_vec();
        let descriptor = push_stream(&mut words, [0; 4]);
        let absorbed = push_stream(&mut words, self.absorbed[..start.absorbed].iter().copied());
        let drawn = self.squeezed[..start.squeeze_blocks].iter().flatten().copied();
        let squeezed = push_stream(&mut words, drawn.chain(self.opening_state()));
        let exported = push_stream(&mut words, exports.iter().copied());
        if !words.len().is_multiple_of(2) {
            words.push(0);
        }
        words[2 * descriptor as usize..][..3].copy_from_slice(&[absorbed, squeezed, exported]);
        (words, descriptor)
    }
}

/// One duplex call on `state`: xor the next `blk_len` words of `words` into it, pad, permute.
/// `false` when the block is longer than a duplex block or `words` runs out.
/// Shared by the verifier and its ledger transcript tests.
pub fn duplex_call<'a>(state: &mut [u64; 25], blk_len: usize, words: &mut impl Iterator<Item = &'a u64>) -> bool {
    if blk_len > DUPLEX_BLOCK {
        return false;
    }
    for s in &mut state[..blk_len] {
        let Some(w) = words.next() else { return false };
        *s ^= w;
    }
    state[blk_len] ^= DOMAIN_DUPLEX as u64;
    state[DUPLEX_BLOCK] ^= 0x80 << 56;
    keccak_p12(state);
    true
}

/// Execute `book` from region 0 on the trace's heap with the opening's arena `opening`: `arg0`
/// is the descriptor's cell pointer, `arg1` is `selector`. The outcome of the run.
pub fn run_book_on_trace(
    book: &SemVmProgram,
    trace: &TransparentChildTrace,
    exports: &[u64],
    opening: &[u64],
    selector: u64,
) -> Result<SemOutcome, SemVmError> {
    let (arena, descriptor) = trace.arena(exports, opening);
    Ok(book.execute(0, descriptor, selector, 1 << 40, [0; 4], arena)?.statement.outcome)
}

/// A transparent child: a proof over the challenge field `E` and everything its verifier is given.
#[derive(Clone, Debug)]
pub struct TransparentChild<'a, E: ChallengeField = BinExt> {
    pub program: &'a SemVmProgram,
    pub statement: SemVmStatement,
    pub policy: SemBinPcsPolicy<E>,
    pub proof: SemVmBinPcsProof<E>,
}

pub type HeaderParts = [(&'static str, usize); 6];

/// What a transparent proof is before there is one: a function of its program, its receiver's policy, its statement and its table's
/// shape. The rest of [`TransparentChild::fixture_files`] is where the verifier of a proof of this form reads and draws.
pub struct Form {
    /// [`TransparentChild::header_parts`].
    pub header_parts: HeaderParts,
    /// The words of the header's descriptors and statement, as they are absorbed, and the place of the first.
    #[cfg_attr(not(test), allow(dead_code))]
    pub header: (usize, Vec<u64>),
    /// Lines of `shape.txt`: the first, those after the counts of the transcript, and the last.
    pub shape: [String; 3],
}

impl Form {
    /// The verifier needs the offsets without rendering the human-readable fixture.
    pub fn parts(params: &BinPcsParams, layout: &dsig_slab::Layout, statement_bytes: usize) -> HeaderParts {
        [
            ("format", 1),
            ("context", 1 + PROTOCOL_BINPCS.len().div_ceil(8)),
            ("opening_descriptor", params.descriptor_words().len()),
            ("layout_descriptor", layout.descriptor_words().len()),
            ("statement", 1 + statement_bytes.div_ceil(8)),
            ("root", params.digest_width().words()),
        ]
    }

    pub fn of<E: SemField>(
        program: &SemVmProgram,
        policy: &SemBinPcsPolicy<E>,
        statement: &SemVmStatement,
        trace_shape: &SemTraceShape,
    ) -> Result<Self, SemVmError> {
        let layout = program.build_plain_layout(trace_shape)?;
        let params = policy.params(&layout).map_err(SemVmError::Opening)?;
        let bytes = program.statement_bytes(statement, trace_shape);
        Ok(Self::render(program, policy, statement, trace_shape, &params, &layout, &bytes))
    }

    pub fn render<E: SemField>(
        program: &SemVmProgram,
        policy: &SemBinPcsPolicy<E>,
        statement: &SemVmStatement,
        trace_shape: &SemTraceShape,
        params: &BinPcsParams,
        layout: &dsig_slab::Layout,
        bytes: &[u8],
    ) -> Self {
        let header_parts = Self::parts(params, layout, bytes.len());
        let mut header = [params.descriptor_words(), layout.descriptor_words(), vec![bytes.len() as u64]].concat();
        header.extend(bytes.chunks(8).map(|c| c.iter().rev().fold(0, |w, b| w << 8 | u64::from(*b))));

        let words = |ws: &[u64]| ws.iter().map(|w| format!("{w:#x}")).collect::<Vec<_>>().join(" ");
        let mut shape = [const { String::new() }; 3];
        writeln!(shape[0], "program {}", program.name()).unwrap();
        writeln!(shape[0], "target {:?}", policy.target).unwrap();
        writeln!(shape[0], "encoding {:?}", policy.encoding).unwrap();
        writeln!(shape[0], "bit_vars {}", layout.bit_vars()).unwrap();
        writeln!(shape[0], "committed_vars {}", layout.committed_vars()).unwrap();
        writeln!(shape[0], "pieces {}", layout.pieces()).unwrap();
        let mut at = 0;
        for (name, words) in header_parts {
            writeln!(shape[1], "header {name} {at} {words}").unwrap();
            at += words;
        }
        writeln!(shape[1], "opening_descriptor {}", words(&params.descriptor_words())).unwrap();
        writeln!(shape[1], "layout_descriptor {}", words(&layout.descriptor_words())).unwrap();
        for s in layout.segments() {
            writeln!(shape[1], "segment {} {} {}", s.name, s.vars, s.offset).unwrap();
        }
        writeln!(shape[2], "trace_shape {trace_shape:?}").unwrap();
        writeln!(shape[2], "statement_words {} {}", 15 + statement.args.len() + statement.outs.len(), statement.args.len()).unwrap();
        Self { header_parts, header: (header_parts[0].1 + header_parts[1].1, header), shape }
    }
}

/// Leaf 0 of the registered q22 RAM fixture
/// ([`crate::gigacircuit_ram::q22_registered_fixture`]) as a transparent child: the leaf book's
/// execution proved at the default tier, [`BinTarget::Everyday80`]. A recursion child is
/// verified inside a recursion node, so its opening takes the chain row of its size
/// (`BinPcsParams::for_destination` at `Destination::Chain`) and that tier's Merkle suite,
/// TurboSHAKE256 at 32 bytes. Merged opening encoding, every seed fixed, so the proof is the same
/// in every process.
pub fn q22_leaf_child() -> Result<TransparentChild<'static>, DagPcdError> {
    let program = embedded_gigacircuit_shard_program()?;
    let exec = q22_registered_leaf_execution(0)?;
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Chain);
    let proof = program.prove(&exec, &SemProveOptions::new(policy, [0x71; 32]))?;
    Ok(TransparentChild { program, statement: exec.statement, policy, proof })
}

/// The static-reads book ([`SemVmProgram::embedded_static_reads`]) run on five rows, as a
/// transparent child at [`q22_leaf_child`]'s tier and destination, every seed fixed. Its adjacent
/// link has a group of several hosts on one segment: the reading region's own chain, its read of
/// the next row of the other region and its read of that region's row 0, the last two reduced on
/// the other region's segment. The fixture `artifacts/sem_vm/transparent_static_reads/` is this
/// child's.
pub fn static_reads_child() -> Result<TransparentChild<'static>, SemVmError> {
    static PROGRAM: std::sync::OnceLock<SemVmProgram> = std::sync::OnceLock::new();
    let program = match PROGRAM.get() {
        Some(p) => p,
        None => {
            let p = SemVmProgram::embedded_static_reads()?;
            PROGRAM.get_or_init(|| p)
        }
    };
    let exec = program.execute(0, 5, 0x0123_4567_89ab_cdef, 1 << 30, [0; 4], vec![])?;
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, dsig_binfield::Destination::Chain);
    let proof = program.prove(&exec, &SemProveOptions::new(policy, [0x72; 32]))?;
    Ok(TransparentChild { program, statement: exec.statement, policy, proof })
}

impl<E: SemField> TransparentChild<'_, E> {
    pub fn record(&self) -> Result<TransparentChildTrace<E>, SemVmError> {
        self.program.record_binpcs_child(&self.statement, &self.policy, &self.proof)
    }

    /// The child's plain table layout, as its verifier builds it from the proof's trace shape.
    pub fn layout(&self) -> Result<dsig_slab::Layout, SemVmError> {
        self.program.build_plain_layout(&self.proof.trace_shape)
    }

    /// What a proof of this shape is before there is one.
    fn form(&self) -> Result<Form, SemVmError> {
        Form::of(self.program, &self.policy, &self.statement, &self.proof.trace_shape)
    }

    /// The child's opening's parameters.
    pub(crate) fn pcs_params(&self, layout: &dsig_slab::Layout) -> Result<BinPcsParams, SemVmError> {
        self.policy.params(layout).map_err(SemVmError::Opening)
    }

    /// The parts of the proof's header in absorb order (`notes/wire.md` 2.3) and the words of
    /// each: the format word, the context byte string, the opening's descriptor, the layout's
    /// descriptor, the statement byte string and the commitment root.
    /// The root takes the opening's digest width in words (`BinPcsParams::digest_width`).
    pub fn header_parts(&self) -> Result<[(&'static str, usize); 6], SemVmError> {
        Ok(self.form()?.header_parts)
    }

    /// The fixture files of `trace` (a recording of this child) as `(file name, text)`. Each is
    /// whitespace-separated tokens under a first comment line; a number is decimal or `0x` hex.
    pub fn fixture_files(&self, trace: &TransparentChildTrace<E>) -> Result<Vec<(&'static str, String)>, SemVmError> {
        self.form()?.fixture_files(trace, self.proof.to_bytes().len())
    }
}

impl Form {
    pub fn fixture_files<E: SemField>(&self, trace: &TransparentChildTrace<E>, proof_bytes: usize) -> Result<Vec<(&'static str, String)>, SemVmError> {
        let header_words = trace.runs.first().map_or(trace.end.absorbed, |r| r.absorbed);
        let (exports, export_starts) = trace.exports();

        let mut header = String::from("# index word: the words absorbed before the first coprocessor run\n");
        for (i, w) in trace.absorbed[..header_words].iter().enumerate() {
            writeln!(header, "{i} {w:#018x}").unwrap();
        }

        let mut cursors = String::from(
            "# name absorbed squeeze_blocks calls pending squeeze_pos(-1: absorbing) claims export_start: \
             the transcript position at the start of each run, then after the last run (end), where the \
             opening resumes (opening_start) and after the opening (close)\n",
        );
        let mut row = |c: &RunCursor, claims: usize, export_start: usize| {
            let pos = c.squeeze_pos.map_or(-1, |p| p as i64);
            writeln!(cursors, "{} {} {} {} {} {pos} {claims} {export_start}", c.name, c.absorbed, c.squeeze_blocks, c.calls, c.pending)
                .unwrap();
        };
        for ((run, claims), start) in trace.runs.iter().zip(&trace.claims).zip(&export_starts) {
            row(run, claims.len(), *start);
        }
        let close = RunCursor {
            name: "close".into(),
            absorbed: trace.absorbed.len(),
            squeeze_blocks: trace.squeezed.len(),
            calls: trace.calls.len(),
            pending: 0,
            squeeze_pos: None,
        };
        row(&trace.end, 0, trace.closing_export_start());
        for c in [&trace.opening_start, &close] {
            row(c, 0, exports.len());
        }

        let mut calls = String::from("# blk_len is_squeeze: one line per duplex call\n");
        for &(blk_len, is_squeeze) in &trace.calls {
            writeln!(calls, "{blk_len} {}", u8::from(is_squeeze)).unwrap();
        }

        let mut shape = String::from("# key values: the child's shape\n");
        shape += &self.shape[0];
        writeln!(shape, "proof_bytes {proof_bytes}").unwrap();
        writeln!(shape, "absorbed_words {}", trace.absorbed.len()).unwrap();
        writeln!(shape, "squeeze_blocks {}", trace.squeezed.len()).unwrap();
        writeln!(shape, "calls {}", trace.calls.len()).unwrap();
        writeln!(shape, "export_words {}", exports.len()).unwrap();
        let closing: Vec<String> = trace.closing_parameters().iter().map(u64::to_string).collect();
        writeln!(shape, "closing {}", closing.join(" ")).unwrap();
        shape += &self.shape[1];
        // Per run: the words it absorbs, the blocks its draws expose, its calls and its claims.
        let ends = trace.runs.iter().skip(1).chain([&trace.end]);
        for (i, ((run, next), claims)) in trace.runs.iter().zip(ends).zip(&trace.claims).enumerate() {
            writeln!(
                shape,
                "run {i} {} {} {} {} {}",
                run.name,
                next.absorbed - run.absorbed,
                next.squeeze_blocks - run.squeeze_blocks,
                next.calls - run.calls,
                claims.len()
            )
            .unwrap();
        }
        for (run, family, words) in &trace.run_shapes {
            let words: Vec<String> = words.iter().map(u64::to_string).collect();
            writeln!(shape, "{family} {run} {}", words.join(" ")).unwrap();
        }
        shape += &self.shape[2];

        Ok(vec![("header.txt", header), ("cursors.txt", cursors), ("calls.txt", calls), ("shape.txt", shape)])
    }
}

impl TransparentChild<'_> {
    /// The arena of the child's opening for the parent's book, which it reads from heap cell 0:
    /// the arena of the bound one-claim `BinPcs` verifier program whose regions the Lean emitter
    /// places in that book after its own, laid out from the plans it writes
    /// (`opening.txplan`, `opening.qpplan` of the fixture directory) for the opening proof `pcs`
    /// (the child's own is `self.proof.opening.pcs`), the commitment root, the trace's opening
    /// claim and the duplex state the opening resumes from.
    ///
    /// The root's slot holds the trace's absorbed words from the header's root on, `max(5, dw)` of
    /// them (`dw` the root's words): the binding compares five-word blocks of it with those words
    /// (`TransparentOpening.rootOffs`), so at 32 bytes the slot's fifth word is the word the
    /// header absorbs after the root. `Err` when the header's root is not the commitment's.
    pub fn opening_arena(
        &self,
        trace: &TransparentChildTrace,
        pcs: &BinPcsProof,
        tx_plan: &[u8],
        qp_plan: &[u8],
    ) -> Result<Vec<u64>, SemVmError> {
        let layout = self.layout()?;
        let params = self.pcs_params(&layout)?;
        let [(point, value)] = &trace.opening_claims[..] else {
            return Err(SemVmError::Opening(format!("{} opening claims, the opening program takes one", trace.opening_claims.len())));
        };
        let root = &self.proof.opening.commitment.root;
        let dw = params.digest_width().words();
        let at: usize = self.header_parts()?[..5].iter().map(|p| p.1).sum();
        let slot = trace
            .absorbed
            .get(at..at + dw.max(5))
            .ok_or_else(|| SemVmError::Opening("the trace ends inside the header's root".into()))?;
        if slot[..dw].iter().zip(root.chunks_exact(8)).any(|(&w, b)| w != u64::from_le_bytes(b.try_into().unwrap())) {
            return Err(SemVmError::Opening("the header's root is not the commitment's".into()));
        }
        crate::sem_vm::pcs_advice::bound_opening_arena(
            tx_plan, qp_plan, &params, root, &slot[dw..], point, *value, pcs, trace.opening_state(),
        )
        .map(|a| a.words)
        .ok_or_else(|| SemVmError::Opening("the opening proof does not fit the opening's plans".into()))
    }
}
