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
//! * [`TransparentChildTrace::arena`] is the heap a book reads the streams from, and
//!   [`run_book_on_trace`] executes a book on it.
//! * [`q22_leaf_child`] and [`TransparentChild::fixture_files`] are the fixture the Lean emitter
//!   reads (`artifacts/sem_vm/transparent_q22/`, written by the
//!   `transparent_child_fixture` example and compared by this module's tests).
//!
//! The run positions and claims are collected by a thread-local log that the verifier's
//! coprocessor runs append to only while a recording is active.

use std::cell::RefCell;
use std::fmt::Write as _;

use dsig_binfield::{BinPcsParams, BinTranscript};
use dsig_field::duplex::{DUPLEX_BLOCK, DUPLEX_RATE, duplex_tap_cursor, with_duplex_tap};
use dsig_field::keccak::{DOMAIN_DUPLEX, keccak_p12};
use dsig_slab::Claim;

use crate::dag_pcd::{DagPcdError, DagPcdSecurityBudget};
use crate::gigacircuit_ram::{embedded_gigacircuit_shard_program, q22_registered_leaf_execution};
use crate::sem_vm::{PROTOCOL_BINPCS, SemBinPcsPolicy, SemOutcome, SemProveOptions, SemVmBinPcsProof, SemVmError, SemVmProgram, SemVmStatement};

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

/// The two word streams of one verification of a transparent child, and where its parts start.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransparentChildTrace {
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
    pub claims: Vec<Vec<Claim>>,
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
}

#[derive(Default)]
struct RunLog {
    runs: Vec<RunCursor>,
    claims: Vec<Vec<Claim>>,
    claims_before: usize,
    end: Option<RunCursor>,
    opening_start: Option<RunCursor>,
    run_shapes: Vec<(usize, String, Vec<u64>)>,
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
    });
}

/// The run that started last was accepted; `claims` is every claim the verifier holds.
pub(crate) fn run_ends(claims: &[Claim]) {
    log(|l| l.claims.push(claims[l.claims_before..].to_vec()));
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

/// Every coprocessor run was accepted; the claim batch follows on `t`.
pub(crate) fn runs_end(t: &BinTranscript) {
    log(|l| l.end = Some(RunCursor::at("end", t)));
}

/// The claim batch was accepted and `t` is aligned; the opening follows.
pub(crate) fn opening_starts(t: &BinTranscript) {
    log(|l| l.opening_start = Some(RunCursor::at("opening_start", t)));
}

impl SemVmProgram {
    /// Verify a transparent proof as [`Self::verify`] does under a [`SemBinPcsPolicy`], opening
    /// included, and return its transcript. `Err` exactly when that verifier returns `Err`, with
    /// the same error: the verification recorded is that function's.
    pub fn record_binpcs_child(
        &self,
        stmt: &SemVmStatement,
        policy: &SemBinPcsPolicy,
        proof: &SemVmBinPcsProof,
    ) -> Result<TransparentChildTrace, SemVmError> {
        let ((verified, log), tap) = with_duplex_tap(|| {
            with_run_log(|| {
                // The tap holds permuted blocks only: closing the transcript permutes whatever
                // the opening's verifier left pending, so `absorbed` is every absorbed word.
                self.verify_binpcs_transcript(stmt, policy, proof).map(|mut t| t.align())
            })
        });
        verified?;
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
        Ok(TransparentChildTrace {
            absorbed: tap.absorbed,
            squeezed: tap.squeezed,
            calls: tap.calls.iter().map(|c| (c.blk_len, c.is_squeeze)).collect(),
            runs: log.runs,
            claims: log.claims,
            end: log.end.expect("an accepted verification passed the end of its runs"),
            opening_start: log.opening_start.expect("an accepted verification reached its opening"),
            run_shapes: log.run_shapes,
        })
    }
}

/// Append `stream` to `words` from the next cell boundary; its first cell.
fn push_stream(words: &mut Vec<u64>, stream: impl IntoIterator<Item = u64>) -> u64 {
    if !words.len().is_multiple_of(2) {
        words.push(0);
    }
    let cell = (words.len() / 2) as u64;
    words.extend(stream);
    cell
}

impl TransparentChildTrace {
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
            if blk_len > DUPLEX_BLOCK {
                return false;
            }
            for s in &mut state[..blk_len] {
                let Some(w) = words.next() else { return false };
                *s ^= w;
            }
            state[blk_len] ^= DOMAIN_DUPLEX as u64;
            state[DUPLEX_BLOCK] ^= 0x80 << 56;
            keccak_p12(&mut state);
            if is_squeeze && blocks.next().is_none_or(|b| b[..] != state[..DUPLEX_RATE]) {
                return false;
            }
        }
        words.next().is_none() && blocks.next().is_none()
    }

    /// The exports stream and each run's first word in it. A run's part is, for each of its
    /// table claims in order, the point's coordinates and then the value, each field element as
    /// its five limbs, `c0` first. Whatever else a run exports later follows its table claims,
    /// before the next run's first word.
    pub fn exports(&self) -> (Vec<u64>, Vec<usize>) {
        let mut words = Vec::new();
        let mut starts = Vec::with_capacity(self.claims.len());
        for run in &self.claims {
            starts.push(words.len());
            for (point, value) in run {
                for x in point.iter().chain([value]) {
                    words.extend(x.0.iter().map(|limb| limb.0));
                }
            }
        }
        (words, starts)
    }

    /// The heap a book reads this trace from, as arena words (cell `c` is words `2c, 2c + 1`),
    /// and the descriptor's cell pointer.
    ///
    /// Cell 0 is zero and no stream starts there. Cells 1 and 2 are the descriptor,
    /// `[absorbed_ptr, squeezed_ptr]` and `[exports_ptr, 0]`, each pointer a stream's first
    /// cell. Then come the absorbed words, the squeezed blocks concatenated (block `b` is stream
    /// words `17b .. 17b + 17`) and `exports`, each from a cell boundary: word `w` of a stream is
    /// half `w % 2` of cell `ptr + w / 2`.
    pub fn arena(&self, exports: &[u64]) -> (Vec<u64>, u64) {
        const DESCRIPTOR: u64 = 1;
        let mut words = vec![0u64; 6];
        let absorbed = push_stream(&mut words, self.absorbed.iter().copied());
        let squeezed = push_stream(&mut words, self.squeezed.iter().flatten().copied());
        let exported = push_stream(&mut words, exports.iter().copied());
        if !words.len().is_multiple_of(2) {
            words.push(0);
        }
        words[2 * DESCRIPTOR as usize..][..3].copy_from_slice(&[absorbed, squeezed, exported]);
        (words, DESCRIPTOR)
    }
}

/// Execute `book` from region 0 on the trace's heap: `arg0` is the descriptor's cell pointer,
/// `arg1` is `selector`. The outcome of the run.
pub fn run_book_on_trace(
    book: &SemVmProgram,
    trace: &TransparentChildTrace,
    exports: &[u64],
    selector: u64,
) -> Result<SemOutcome, SemVmError> {
    let (arena, descriptor) = trace.arena(exports);
    Ok(book.execute(0, descriptor, selector, 1 << 40, [0; 4], arena)?.statement.outcome)
}

/// A transparent child: a proof and everything its verifier is given.
#[derive(Clone, Debug)]
pub struct TransparentChild<'a> {
    pub program: &'a SemVmProgram,
    pub statement: SemVmStatement,
    pub policy: SemBinPcsPolicy,
    pub proof: SemVmBinPcsProof,
}

/// Leaf 0 of the registered q22 RAM fixture
/// ([`crate::gigacircuit_ram::q22_registered_fixture`]) as a transparent child: the leaf book's
/// execution proved at the target of the tree's budget (`Qrom148`), merged opening encoding,
/// with every seed fixed, so the proof is the same in every process.
pub fn q22_leaf_child() -> Result<TransparentChild<'static>, DagPcdError> {
    let program = embedded_gigacircuit_shard_program()?;
    let exec = q22_registered_leaf_execution(0)?;
    let policy = SemBinPcsPolicy::new(DagPcdSecurityBudget::ZERO_LOSS_128_1M.node_target()?);
    let proof = program.prove(&exec, &SemProveOptions::new(policy, [0x71; 32]))?;
    Ok(TransparentChild { program, statement: exec.statement, policy, proof })
}

impl TransparentChild<'_> {
    pub fn record(&self) -> Result<TransparentChildTrace, SemVmError> {
        self.program.record_binpcs_child(&self.statement, &self.policy, &self.proof)
    }

    fn layout(&self) -> Result<dsig_slab::Layout, SemVmError> {
        self.program.build_plain_layout(&self.proof.trace_shape)
    }

    fn pcs_params(&self, layout: &dsig_slab::Layout) -> Result<BinPcsParams, SemVmError> {
        Ok(BinPcsParams::for_target(layout.committed_vars(), self.policy.target)
            .map_err(|e| SemVmError::Opening(format!("params: {e:?}")))?
            .with_encoding(self.policy.encoding))
    }

    /// The parts of the proof's header in absorb order (`notes/wire.md` 2.3) and the words of
    /// each: the format word, the context byte string, the opening's descriptor, the layout's
    /// descriptor, the statement byte string and the commitment root.
    pub fn header_parts(&self) -> Result<[(&'static str, usize); 6], SemVmError> {
        let layout = self.layout()?;
        let statement = self.program.statement_bytes(&self.statement, &self.proof.trace_shape);
        Ok([
            ("format", 1),
            ("context", 1 + PROTOCOL_BINPCS.len().div_ceil(8)),
            ("opening_descriptor", self.pcs_params(&layout)?.descriptor_words().len()),
            ("layout_descriptor", layout.descriptor_words().len()),
            ("statement", 1 + statement.len().div_ceil(8)),
            ("root", 6),
        ])
    }

    /// The fixture files of `trace` (a recording of this child) as `(file name, text)`. Each is
    /// whitespace-separated tokens under a first comment line; a number is decimal or `0x` hex.
    pub fn fixture_files(&self, trace: &TransparentChildTrace) -> Result<Vec<(&'static str, String)>, SemVmError> {
        let layout = self.layout()?;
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
        for c in [&trace.end, &trace.opening_start, &close] {
            row(c, 0, exports.len());
        }

        let mut calls = String::from("# blk_len is_squeeze: one line per duplex call\n");
        for &(blk_len, is_squeeze) in &trace.calls {
            writeln!(calls, "{blk_len} {}", u8::from(is_squeeze)).unwrap();
        }

        let mut shape = String::from("# key values: the child's shape\n");
        let params = self.pcs_params(&layout)?;
        writeln!(shape, "program {}", self.program.name()).unwrap();
        writeln!(shape, "target {:?}", self.policy.target).unwrap();
        writeln!(shape, "encoding {:?}", self.policy.encoding).unwrap();
        writeln!(shape, "bit_vars {}", layout.bit_vars()).unwrap();
        writeln!(shape, "committed_vars {}", layout.committed_vars()).unwrap();
        writeln!(shape, "pieces {}", layout.pieces()).unwrap();
        writeln!(shape, "proof_bytes {}", self.proof.to_bytes().len()).unwrap();
        writeln!(shape, "absorbed_words {}", trace.absorbed.len()).unwrap();
        writeln!(shape, "squeeze_blocks {}", trace.squeezed.len()).unwrap();
        writeln!(shape, "calls {}", trace.calls.len()).unwrap();
        writeln!(shape, "export_words {}", exports.len()).unwrap();
        let mut at = 0;
        for (name, words) in self.header_parts()? {
            writeln!(shape, "header {name} {at} {words}").unwrap();
            at += words;
        }
        let words = |ws: &[u64]| ws.iter().map(|w| format!("{w:#x}")).collect::<Vec<_>>().join(" ");
        writeln!(shape, "opening_descriptor {}", words(&params.descriptor_words())).unwrap();
        writeln!(shape, "layout_descriptor {}", words(&layout.descriptor_words())).unwrap();
        for s in layout.segments() {
            writeln!(shape, "segment {} {} {}", s.name, s.vars, s.offset).unwrap();
        }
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
        writeln!(shape, "trace_shape {:?}", self.proof.trace_shape).unwrap();

        Ok(vec![("header.txt", header), ("cursors.txt", cursors), ("calls.txt", calls), ("shape.txt", shape)])
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::PathBuf;
    use std::sync::OnceLock;

    use dsig_field::Duplex;

    use super::*;

    fn fixture() -> &'static (TransparentChild<'static>, TransparentChildTrace) {
        static FIXTURE: OnceLock<(TransparentChild<'static>, TransparentChildTrace)> = OnceLock::new();
        FIXTURE.get_or_init(|| {
            let child = q22_leaf_child().unwrap();
            let trace = child.record().unwrap();
            (child, trace)
        })
    }

    fn fixture_dir() -> PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/transparent_q22")
    }

    /// A trace of a duplex driven directly: `ops` absorbs a word (`Some`) or draws one (`None`).
    fn driven(ops: &[Option<u64>], align_at: &[usize]) -> TransparentChildTrace {
        let cursor = |name: &str| RunCursor { name: name.into(), absorbed: 0, squeeze_blocks: 0, calls: 0, pending: 0, squeeze_pos: None };
        let (_, tap) = with_duplex_tap(|| {
            let mut d = Duplex::new();
            for (i, op) in ops.iter().enumerate() {
                if align_at.contains(&i) {
                    d.align();
                }
                match op {
                    Some(w) => d.absorb(*w),
                    None => {
                        d.draw();
                    }
                }
            }
            d.align();
        });
        TransparentChildTrace {
            absorbed: tap.absorbed,
            squeezed: tap.squeezed,
            calls: tap.calls.iter().map(|c| (c.blk_len, c.is_squeeze)).collect(),
            runs: Vec::new(),
            claims: Vec::new(),
            end: cursor("end"),
            opening_start: cursor("opening_start"),
            run_shapes: Vec::new(),
        }
    }

    /// `replay` agrees with [`Duplex`] on a schedule with full blocks, a block boundary before a
    /// draw, draws past one block, alignment with and without pending words, and trailing words;
    /// it follows every absorbed word a draw comes after, every exposed word and the schedule.
    #[test]
    fn replay_agrees_with_the_duplex() {
        let mut ops: Vec<Option<u64>> = Vec::new();
        let mut next = 0x9e37_79b9_7f4a_7c15u64;
        let mut absorb = |ops: &mut Vec<Option<u64>>, n: usize| {
            for _ in 0..n {
                next = next.wrapping_mul(0x2545_f491_4f6c_dd1d).wrapping_add(1);
                ops.push(Some(next));
            }
        };
        absorb(&mut ops, 5);
        ops.push(None);
        absorb(&mut ops, 16);
        ops.push(None);
        absorb(&mut ops, 37);
        ops.extend([None; 40]);
        absorb(&mut ops, 3);
        let aligned = ops.len();
        absorb(&mut ops, 16);
        let aligned_at_boundary = ops.len();
        absorb(&mut ops, 2);
        ops.extend([None; 5]);
        absorb(&mut ops, 7);

        let trace = driven(&ops, &[aligned, aligned_at_boundary]);
        assert_eq!(trace.absorbed.len(), ops.iter().flatten().count());
        assert_eq!(trace.calls.iter().map(|c| c.0).sum::<usize>(), trace.absorbed.len());
        assert!(trace.replay());

        let followed = trace.absorbed.len() - 7;
        for i in 0..trace.absorbed.len() {
            let mut changed = trace.clone();
            changed.absorbed[i] ^= 1 << (i % 64);
            assert_eq!(changed.replay(), i >= followed, "absorbed word {i}");
        }
        for b in 0..trace.squeezed.len() {
            for w in 0..DUPLEX_RATE {
                let mut changed = trace.clone();
                changed.squeezed[b][w] ^= 1;
                assert!(!changed.replay(), "block {b} word {w}");
            }
        }
        for i in 0..trace.calls.len() {
            let mut changed = trace.clone();
            changed.calls[i].1 ^= true;
            assert!(!changed.replay(), "call {i}");
        }
        let mut short = trace.clone();
        short.absorbed.pop();
        assert!(!short.replay());
        let mut long = trace.clone();
        long.absorbed.push(0);
        assert!(!long.replay());
    }

    /// Word `w` of a stream is half `w % 2` of cell `ptr + w / 2`, for each of the three
    /// streams, whatever the parities of their lengths; no stream starts at cell 0.
    #[test]
    fn arena_streams_start_on_cells() {
        for (n_abs, n_blocks, n_exp) in [(0, 0, 0), (1, 1, 1), (2, 2, 3), (5, 1, 0), (16, 3, 4)] {
            let mut trace = driven(&[], &[]);
            trace.absorbed = (0..n_abs).map(|i| 0x1000 + i as u64).collect();
            trace.squeezed = (0..n_blocks).map(|b| core::array::from_fn(|w| 0x2000 + (17 * b + w) as u64)).collect();
            let exports: Vec<u64> = (0..n_exp).map(|i| 0x3000 + i as u64).collect();
            let (arena, descriptor) = trace.arena(&exports);
            assert!(arena.len().is_multiple_of(2));
            assert_eq!(arena[..2], [0, 0]);
            let cell = |c: u64| [arena[2 * c as usize], arena[2 * c as usize + 1]];
            let word = |ptr: u64, w: usize| cell(ptr + (w / 2) as u64)[w % 2];
            let [absorbed, squeezed] = cell(descriptor);
            let [exported, zero] = cell(descriptor + 1);
            assert_eq!(zero, 0);
            assert!(descriptor != 0 && absorbed > descriptor + 1 && squeezed >= absorbed && exported >= squeezed);
            assert!(exported as usize * 2 + n_exp <= arena.len());
            for (w, x) in trace.absorbed.iter().enumerate() {
                assert_eq!(word(absorbed, w), *x);
            }
            for (w, x) in trace.squeezed.iter().flatten().enumerate() {
                assert_eq!(word(squeezed, w), *x);
            }
            for (w, x) in exports.iter().enumerate() {
                assert_eq!(word(exported, w), *x);
            }
        }
    }

    /// The recorded transcript of a real q22 RAM leaf is one duplex run; its runs are the
    /// transparent verifier's, in its order, each starting at the run's counter word; the first
    /// starts where the header ends.
    #[test]
    fn transparent_leaf_trace_replays() {
        let (child, trace) = fixture();
        let (exports, starts) = trace.exports();
        let close = RunCursor {
            name: "close".into(),
            absorbed: trace.absorbed.len(),
            squeeze_blocks: trace.squeezed.len(),
            calls: trace.calls.len(),
            pending: 0,
            squeeze_pos: None,
        };
        let cursors: Vec<&RunCursor> = trace.runs.iter().chain([&trace.end, &trace.opening_start, &close]).collect();
        eprintln!("{:<16} {:>9} {:>14} {:>7} {:>7} {:>11} {:>6}", "run", "absorbed", "squeeze_blocks", "calls", "pending", "squeeze_pos", "claims");
        for (i, c) in cursors.iter().enumerate() {
            eprintln!(
                "{:<16} {:>9} {:>14} {:>7} {:>7} {:>11} {:>6}",
                c.name,
                c.absorbed,
                c.squeeze_blocks,
                c.calls,
                c.pending,
                c.squeeze_pos.map_or("-".to_string(), |p| p.to_string()),
                trace.claims.get(i).map_or("-".to_string(), |c| c.len().to_string())
            );
        }
        eprintln!(
            "totals: {} absorbed words, {} squeeze blocks, {} calls, {} export words; proof {} bytes; last call {:?}",
            trace.absorbed.len(),
            trace.squeezed.len(),
            trace.calls.len(),
            exports.len(),
            child.proof.to_bytes().len(),
            trace.calls.last()
        );

        assert!(trace.replay());
        let names: Vec<&str> = trace.runs.iter().map(|r| r.name.as_str()).collect();
        assert_eq!(names, RUN_NAMES);
        let header_words: usize = child.header_parts().unwrap().iter().map(|p| p.1).sum();
        assert_eq!(trace.runs[0].absorbed, header_words);
        assert_eq!(trace.absorbed[0], dsig_binfield::transcript::FORMAT_WORD);
        for (i, run) in trace.runs.iter().enumerate() {
            assert_eq!(trace.absorbed[run.absorbed], i as u64, "run {i} starts at its counter word");
        }

        for pair in cursors.windows(2) {
            assert!(pair[0].absorbed <= pair[1].absorbed && pair[0].squeeze_blocks <= pair[1].squeeze_blocks && pair[0].calls <= pair[1].calls);
        }
        assert_eq!((trace.opening_start.pending, trace.opening_start.squeeze_pos), (0, None));
        assert_eq!(trace.calls.iter().map(|c| c.0).sum::<usize>(), trace.absorbed.len());
        assert_eq!(trace.calls.iter().filter(|c| c.1).count(), trace.squeezed.len());

        let links: Vec<usize> = trace.run_shapes.iter().filter(|s| s.1 == "pointer_link").map(|s| s.0).collect();
        let link_runs: Vec<usize> = (0..trace.runs.len())
            .filter(|&i| ["arena_link", "hash_link", "exec_link", "wide_exec_link"].contains(&trace.runs[i].name.as_str()))
            .collect();
        assert_eq!(links, link_runs, "every pointer-link run has its shape, and no other run");

        let bit_vars = child.layout().unwrap().bit_vars();
        assert_eq!(trace.claims.len(), trace.runs.len());
        assert!(trace.claims.iter().flatten().all(|(point, _)| point.len() == bit_vars));
        let claims: usize = trace.claims.iter().map(Vec::len).sum();
        assert_eq!(exports.len(), claims * 5 * (bit_vars + 1));
        assert_eq!(starts.len(), trace.runs.len());
    }

    /// The q22 leaf's runs: its entry and regions, two field regions, the arena, call and two
    /// carried-call links, the adjacent link, the in-place permutation, nine companion sponge
    /// tables, the aligned link and the wiring. It has no sponge table of its own.
    const RUN_NAMES: &[&str] = &[
        "entry", "regions", "field", "field", "arena_link", "exec_link", "wide_exec_link", "wide_exec_link",
        "adjacent_link", "perm", "companion", "companion", "companion", "companion", "companion", "companion",
        "companion", "companion", "companion", "aligned_link", "wiring",
    ];

    /// `replay` follows the proof: a change of one absorbed word, in the header, in each run or
    /// in the opening, leaves a trace that is no duplex run. And the recorder returns the native
    /// verifier's error when that verifier returns one.
    #[test]
    fn transparent_leaf_trace_follows_the_proof() {
        let (child, trace) = fixture();
        // Words a draw comes after: those of every call up to the last drawing one.
        let last_draw = trace.calls.iter().rposition(|c| c.1).unwrap();
        let followed: usize = trace.calls[..=last_draw].iter().map(|c| c.0).sum();
        let mut picks: BTreeSet<usize> = (0..followed).step_by(followed / 256 + 1).collect();
        picks.extend(trace.runs.iter().map(|r| r.absorbed + 1));
        picks.extend([trace.opening_start.absorbed, followed - 1]);
        for i in picks {
            let mut changed = trace.clone();
            changed.absorbed[i] ^= 1 << (i % 64);
            assert!(!changed.replay(), "absorbed word {i}");
        }

        let mut other = child.statement.clone();
        other.arg0 ^= 1;
        let native = child.program.verify(&other, &child.proof, &child.policy);
        let recorded = child.program.record_binpcs_child(&other, &child.policy, &child.proof);
        assert!(native.is_err());
        assert_eq!(recorded.err(), native.err());
    }

    /// The committed fixture files are what the recorder produces now, and every
    /// `<run> <family> <words>` line of the hand-kept `runs.txt` whose family the recorder knows
    /// names a run of that family with exactly the words the recorder gives it.
    #[test]
    fn transparent_fixture_files_match() {
        let (child, trace) = fixture();
        for (name, text) in child.fixture_files(trace).unwrap() {
            let path = fixture_dir().join(name);
            let committed = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let line = committed.lines().zip(text.lines()).position(|(a, b)| a != b);
            assert!(
                committed == text,
                "{name} differs from the recorder at line {:?}; rewrite with \
                 `transparent_child_fixture dump <dir>`",
                line.map(|l| l + 1)
            );
        }
        let Ok(runs) = std::fs::read_to_string(fixture_dir().join("runs.txt")) else { return };
        for line in runs.lines() {
            let tokens: Vec<&str> = line.split_whitespace().collect();
            let [run, family, words @ ..] = &tokens[..] else { continue };
            if run.starts_with('#') || !trace.run_shapes.iter().any(|s| s.1 == *family) {
                continue;
            }
            let run: usize = run.parse().unwrap_or_else(|e| panic!("runs.txt {line:?}: {e}"));
            let words: Vec<u64> = words.iter().map(|w| number(w)).collect();
            let recorded = trace.run_shapes.iter().find(|s| s.0 == run && s.1 == *family).map(|s| &s.2);
            assert_eq!(recorded, Some(&words), "runs.txt line {line:?}");
        }
    }

    fn number(token: &str) -> u64 {
        match token.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16),
            None => token.parse(),
        }
        .unwrap_or_else(|e| panic!("manifest number {token:?}: {e}"))
    }

    /// The Lean-emitted run regions accept the recorded trace and follow its absorbed words.
    /// For each line `<selector> <run name> <first absorbed word> <one-past-last absorbed word>`
    /// of `manifest.txt`: the book run with that selector ends `Ok` on the trace, and ends in a
    /// trap when one bit of an absorbed word in the line's range is changed, at eight words
    /// spread over the range. The book and the manifest are read when the test runs.
    #[test]
    #[ignore = "proves a q22 leaf and runs transparent_runs.sembook, which Lean emits"]
    fn emitted_run_regions_follow_the_trace() {
        let dir = fixture_dir();
        let Ok(manifest) = std::fs::read_to_string(dir.join("manifest.txt")) else {
            eprintln!("no {}: nothing was run", dir.join("manifest.txt").display());
            return;
        };
        let book_path = dir.join("transparent_runs.sembook");
        let book_bytes = std::fs::read(&book_path).unwrap_or_else(|e| panic!("{}: {e}", book_path.display()));
        let book = SemVmProgram::from_lean_book_bytes(&book_bytes).unwrap();
        let (_, trace) = fixture();
        let exports = trace.exports().0;

        let mut lines = 0;
        let mut failures = Vec::new();
        for (n, line) in manifest.lines().enumerate() {
            let tokens: Vec<&str> = line.split_whitespace().collect();
            if tokens.first().is_none_or(|t| t.starts_with('#')) {
                continue;
            }
            let [selector, name, first, last] = tokens[..] else { panic!("manifest line {}: {line:?}", n + 1) };
            let (selector, first, last) = (number(selector), number(first) as usize, number(last) as usize);
            assert!(first < last && last <= trace.absorbed.len(), "manifest line {}: {line:?}", n + 1);
            lines += 1;
            match run_book_on_trace(&book, trace, &exports, selector) {
                Ok(SemOutcome::Ok) => {}
                other => failures.push(format!("line {} ({name}): the recorded trace ended {other:?}", n + 1)),
            }
            let words: BTreeSet<usize> = (0..8).map(|j| first + j * (last - first) / 8).collect();
            for (j, w) in words.into_iter().enumerate() {
                let mut changed = trace.clone();
                changed.absorbed[w] ^= 1 << ((11 * j + w) % 64);
                match run_book_on_trace(&book, &changed, &exports, selector) {
                    Ok(SemOutcome::Trap) => {}
                    other => failures.push(format!("line {} ({name}): with absorbed word {w} changed the run ended {other:?}", n + 1)),
                }
            }
        }
        eprintln!("{lines} manifest lines run, {} failures", failures.len());
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }
}
