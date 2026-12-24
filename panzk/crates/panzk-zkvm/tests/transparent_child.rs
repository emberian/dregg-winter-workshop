//! The transparent child recorder on a real q22 leaf, and the Lean-emitted verifier regions on
//! its recorded transcript (`panzk_zkvm::transparent_child`). An integration target, so it needs
//! only the library itself to build.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::OnceLock;

use dsig_field::Duplex;
use dsig_field::duplex::{DUPLEX_RATE, with_duplex_tap};
use panzk_zkvm::sem_vm::{SemOutcome, SemVmError, SemVmProgram};
use panzk_zkvm::transparent_child::{
    EXPORT_WORDS, RunCursor, TransparentChild, TransparentChildTrace, q22_leaf_child, run_book_on_trace, static_reads_child,
};
use panzk_zkvm::verifier_machine::Descriptor;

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

/// The static-reads child ([`static_reads_child`]) and its recorded trace.
fn static_reads() -> &'static (TransparentChild<'static>, TransparentChildTrace) {
    static FIXTURE: OnceLock<(TransparentChild<'static>, TransparentChildTrace)> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let child = static_reads_child().unwrap();
        let trace = child.record().unwrap();
        (child, trace)
    })
}

fn static_reads_dir() -> PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/transparent_static_reads")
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
    let (n_abs, n_blocks, n_calls) = (tap.absorbed.len(), tap.squeezed.len(), tap.calls.len());
    TransparentChildTrace {
        absorbed: tap.absorbed,
        squeezed: tap.squeezed,
        calls: tap.calls.iter().map(|c| (c.blk_len, c.is_squeeze)).collect(),
        runs: Vec::new(),
        claims: Vec::new(),
        end: cursor("end"),
        opening_start: RunCursor {
            name: "opening_start".into(),
            absorbed: n_abs,
            squeeze_blocks: n_blocks,
            calls: n_calls,
            pending: 0,
            squeeze_pos: None,
        },
        run_shapes: Vec::new(),
        tiling: Vec::new(),
        opening_claims: Vec::new(),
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

/// The opening's arena is the heap's words from cell 0, and the descriptor and the three streams
/// follow it without overlapping: word `w` of a stream is half `w % 2` of cell `ptr + w / 2`,
/// whatever the parities of their lengths. The drawn stream ends with the 25 words of the duplex
/// state the opening resumes from.
#[test]
fn arena_streams_start_on_cells() {
    for (n_abs, n_blocks, n_exp, n_open) in [(0, 0, 0, 0), (1, 1, 1, 3), (2, 2, 3, 1), (5, 1, 0, 4), (16, 3, 4, 7)] {
        let mut trace = driven(&[], &[]);
        trace.absorbed = (0..n_abs).map(|i| 0x1000 + i as u64).collect();
        trace.squeezed = (0..n_blocks).map(|b| core::array::from_fn(|w| 0x2000 + (17 * b + w) as u64)).collect();
        trace.calls = Vec::new();
        trace.opening_start = RunCursor {
            name: "opening_start".into(),
            absorbed: n_abs,
            squeeze_blocks: n_blocks,
            calls: 0,
            pending: 0,
            squeeze_pos: None,
        };
        let exports: Vec<u64> = (0..n_exp).map(|i| 0x3000 + i as u64).collect();
        let opening: Vec<u64> = (0..n_open).map(|i| 0x4000 + i as u64).collect();
        let (arena, descriptor) = trace.arena(&exports, &opening);
        assert!(arena.len().is_multiple_of(2));
        assert_eq!(arena[..n_open], opening[..]);
        let cell = |c: u64| [arena[2 * c as usize], arena[2 * c as usize + 1]];
        let word = |ptr: u64, w: usize| cell(ptr + (w / 2) as u64)[w % 2];
        let [absorbed, squeezed] = cell(descriptor);
        let [exported, unused] = cell(descriptor + 1);
        let cells = |n: usize| n.div_ceil(2) as u64;
        let n_drawn = 17 * n_blocks + 25;
        assert_eq!(descriptor, cells(n_open));
        assert_eq!(unused, 0);
        assert!(absorbed >= descriptor + 2 && squeezed >= absorbed + cells(n_abs) && exported >= squeezed + cells(n_drawn));
        assert!(2 * (exported + cells(n_exp)) as usize <= arena.len());
        for (w, x) in trace.absorbed.iter().enumerate() {
            assert_eq!(word(absorbed, w), *x);
        }
        let drawn: Vec<u64> = trace.squeezed.iter().flatten().copied().chain(trace.opening_state()).collect();
        for (w, x) in drawn.iter().enumerate() {
            assert_eq!(word(squeezed, w), *x);
        }
        for (w, x) in exports.iter().enumerate() {
            assert_eq!(word(exported, w), *x);
        }
    }
}

/// The state the opening resumes from is the duplex's after the calls before it.
#[test]
fn opening_state_is_the_duplex_state() {
    let ops: Vec<Option<u64>> = (0..40).map(|i| if i % 7 == 6 { None } else { Some(0x51 * i as u64) }).collect();
    let mut trace = driven(&ops, &[]);
    let mut state = [0u64; 25];
    let mut words = trace.absorbed.iter();
    for &(blk_len, _) in &trace.calls {
        for s in &mut state[..blk_len] {
            *s ^= words.next().unwrap();
        }
        state[blk_len] ^= dsig_field::keccak::DOMAIN_DUPLEX as u64;
        state[16] ^= 0x80 << 56;
        dsig_field::keccak::keccak_p12(&mut state);
    }
    assert_eq!(trace.opening_state(), state);
    trace.absorbed[0] ^= 1;
    assert_ne!(trace.opening_state(), state);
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
        .filter(|&i| ["arena_link", "hash_link", "exec_link"].contains(&trace.runs[i].name.as_str()))
        .collect();
    assert_eq!(links, link_runs, "every pointer-link run has its shape, and no other run");

    let bit_vars = child.layout().unwrap().bit_vars();
    assert_eq!(trace.claims.len(), trace.runs.len());
    assert!(trace.claims.iter().flatten().all(|(point, _)| point.len() == bit_vars));
    let claims: usize = trace.claims.iter().map(Vec::len).sum();
    assert_eq!(trace.closing_export_start(), claims * EXPORT_WORDS * (bit_vars + 1));
    let committed_vars = child.layout().unwrap().committed_vars();
    assert_eq!(trace.opening_claims.len(), 1, "the q22 layout batches its claims");
    assert_eq!(trace.opening_claims[0].0.len(), committed_vars);
    assert_eq!(exports.len(), trace.closing_export_start() + EXPORT_WORDS * (committed_vars + 1));
    assert!(exports.chunks(EXPORT_WORDS).all(|value| value[5] == 0), "every exported value's sixth word is zero");
    assert!(starts.iter().all(|s| s % EXPORT_WORDS == 0), "every run's part starts on a whole value");
    assert_eq!(starts.len(), trace.runs.len());
}

/// The q22 leaf's runs: its regions batch (the entry's rows its region 0), two field regions, the arena link, the two call
/// links of its carried-input calls (the root call is a wiring copy), the adjacent link, the
/// in-place permutation, nine companion sponge tables, the aligned link and the wiring. It has
/// no sponge table of its own.
const RUN_NAMES: &[&str] = &[
    "regions", "field", "field", "arena_link", "exec_link", "exec_link",
    "adjacent_link", "perm", "companion", "companion", "companion", "companion", "companion", "companion",
    "companion", "companion", "companion", "companion", "aligned_link", "wiring",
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

/// The files the emitter read are what the recorder produces now, and every
/// `<run> <family> <words>` line of `runs.txt` whose family the recorder knows
/// names a run of that family with exactly the words the recorder gives it.
#[test]
fn transparent_fixture_files_match() {
    let (child, trace) = fixture();
    fixture_files_match(&fixture_dir(), child, trace);
}

/// [`transparent_fixture_files_match`] for a child and its fixture directory.
fn fixture_files_match(dir: &std::path::Path, child: &TransparentChild<'_>, trace: &TransparentChildTrace) {
    for (name, text) in child.fixture_files(trace).unwrap() {
        let path = dir.join(name);
        let committed = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let line = committed.lines().zip(text.lines()).position(|(a, b)| a != b);
        assert!(
            committed == text,
            "{name} differs from the recorder at line {:?}: scripts/emit-all panzk/recorded-shapes",
            line.map(|l| l + 1)
        );
    }
    let runs = std::fs::read_to_string(dir.join("runs.txt")).unwrap_or_else(|e| panic!("{}: {e}", dir.join("runs.txt").display()));
    for line in runs.lines() {
        let tokens: Vec<&str> = line.split_whitespace().collect();
        let [run, family, words @ ..] = &tokens[..] else { continue };
        if [*run, *family] == ["end", "closing"] {
            let words: Vec<u64> = words.iter().map(|w| number(w)).collect();
            assert_eq!(words, trace.closing_parameters(), "runs.txt line {line:?}");
            continue;
        }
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
/// spread over the range. A word the line's step leaves to the step of pinned words (runs
/// that share one region absorb their index and segment words unchecked; the line
/// `<selector> pins <absorbed word>..` lists them) must trap under that step's selector
/// instead; the step of pinned words ends `Ok` on the trace and traps when any word it
/// lists is changed. The book and the manifest are read when the test runs; both are written by
/// `scripts/emit-all panzk/transparent-q22`.
#[test]
fn emitted_run_regions_follow_the_trace() {
    let (child, trace) = fixture();
    regions_follow_the_trace(&fixture_dir(), "panzk/transparent-q22", child, trace);
}

/// [`emitted_run_regions_follow_the_trace`] for a child, its trace and its fixture directory,
/// whose book and manifest the emit job `job` writes. The manifest's lines, by step name.
fn regions_follow_the_trace(dir: &std::path::Path, job: &str, child: &TransparentChild<'_>, trace: &TransparentChildTrace) -> Vec<String> {
    let manifest = std::fs::read_to_string(dir.join("manifest.txt"))
        .unwrap_or_else(|e| panic!("{}: {e}; run `scripts/emit-all {job}`", dir.join("manifest.txt").display()));
    let book_path = dir.join("transparent_runs.sembook");
    let book_bytes = std::fs::read(&book_path).unwrap_or_else(|e| panic!("{}: {e}", book_path.display()));
    let book = SemVmProgram::from_lean_book_bytes(&book_bytes).unwrap();
    let exports = trace.exports().0;
    let opening = opening_arena(dir, child, trace, &child.proof.opening.pcs).expect("the opening's arena");
    let traps = |w: usize, bit: usize, selector: u64| {
        let mut changed = trace.clone();
        changed.absorbed[w] ^= 1 << (bit % 64);
        run_book_on_trace(&book, &changed, &exports, &opening, selector)
    };

    let tokens = |line: &str| -> Vec<String> { line.split_whitespace().map(str::to_owned).collect() };
    let pins_line = manifest.lines().map(tokens).find(|t| t.get(1).is_some_and(|name| name == "pins"));
    let (pins_selector, pinned): (Option<u64>, BTreeSet<usize>) = match &pins_line {
        Some(t) => (Some(number(&t[0])), t[2..].iter().map(|w| number(w) as usize).collect()),
        None => (None, BTreeSet::new()),
    };

    let mut lines = 0;
    let mut names = Vec::new();
    let mut failures = Vec::new();
    for (n, line) in manifest.lines().enumerate() {
        let tokens = tokens(line);
        if tokens.first().is_none_or(|t| t.starts_with('#')) {
            continue;
        }
        lines += 1;
        let selector = number(&tokens[0]);
        let name = &tokens[1];
        names.push(name.clone());
        match run_book_on_trace(&book, trace, &exports, &opening, selector) {
            Ok(SemOutcome::Ok) => {}
            other => failures.push(format!("line {} ({name}): the recorded trace ended {other:?}", n + 1)),
        }
        if name == "pins" {
            assert!(!pinned.is_empty(), "manifest line {}: a step of pinned words without words", n + 1);
            for (j, &w) in pinned.iter().enumerate() {
                assert!(w < trace.absorbed.len(), "manifest line {}: pinned word {w}", n + 1);
                match traps(w, 11 * j + w, selector) {
                    Ok(SemOutcome::Trap) => {}
                    other => failures.push(format!("line {} (pins): with pinned word {w} changed the run ended {other:?}", n + 1)),
                }
            }
            continue;
        }
        let [_, _, first, last] = &tokens[..] else { panic!("manifest line {}: {line:?}", n + 1) };
        let (first, last) = (number(first) as usize, number(last) as usize);
        assert!(first < last && last <= trace.absorbed.len(), "manifest line {}: {line:?}", n + 1);
        let words: BTreeSet<usize> = (0..8).map(|j| first + j * (last - first) / 8).collect();
        for (j, w) in words.into_iter().enumerate() {
            let checker = match pins_selector {
                Some(pins) if pinned.contains(&w) => pins,
                _ => selector,
            };
            match traps(w, 11 * j + w, checker) {
                Ok(SemOutcome::Trap) => {}
                other => failures.push(format!(
                    "line {} ({name}): with absorbed word {w} changed the run with selector {checker} ended {other:?}",
                    n + 1
                )),
            }
        }
    }
    eprintln!("{lines} manifest lines run, {} failures", failures.len());
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    names
}

/// The recorder's files of the static-reads child are the committed ones, and its `runs.txt`
/// names the recorder's runs.
#[test]
fn static_reads_fixture_files_match() {
    let (child, trace) = static_reads();
    fixture_files_match(&static_reads_dir(), child, trace);
}

/// A group of several hosts through the Lean-emitted verifier. The static-reads child's adjacent
/// link has a group of more than one host (its shift check ends in more than one host's values)
/// and a host whose records are read on another segment; the emitted step of that run
/// (`PanZk.Zkvm.TransparentFlow.verifyGroup`) ends `Ok` on the native verifier's recorded
/// transcript and in a trap when a word the run absorbs is changed, as do the header, the closing
/// step and the replay.
#[test]
fn a_group_of_hosts_follows_the_trace() {
    let (child, trace) = static_reads();
    let link = child.proof.inner.adjacent.as_ref().expect("the child has an adjacent link");
    // One host sends three values, or four with the chain check.
    assert!(link.groups.iter().any(|g| g.shift_vals.len() > 4), "no group of several hosts");
    assert!(link.groups.iter().any(|g| g.shift_vals.len() > 4 && !g.sources.is_empty()), "no read of another segment in a group of several hosts");
    let names = regions_follow_the_trace(&static_reads_dir(), "panzk/transparent-static-reads", child, trace);
    assert!(names.iter().any(|n| n == "adjacent_link"), "the manifest has no adjacent_link step: {names:?}");
}

/// The opening's arena for the opening proof `pcs`, from the plans the emitter wrote next to the
/// book.
fn opening_arena(
    dir: &std::path::Path,
    child: &TransparentChild<'_>,
    trace: &TransparentChildTrace,
    pcs: &dsig_binfield::BinPcsProof,
) -> Result<Vec<u64>, SemVmError> {
    let read = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    child.opening_arena(trace, pcs, &read("opening.txplan"), &read("opening.qpplan"))
}

/// The selector of the binding step and the opening (`TransparentEmit.openingSelector`).
const OPENING: u64 = 1100;

/// The whole emitted book on the real leaf: from the driver with selector 0 (every step, the
/// replay up to the opening and its hand-off, the binding step and the child's `BinPcs` opening)
/// it ends `Ok`. With the binding step and the opening alone it ends in a trap when one word of
/// each kind of opening data is changed in the opening's arena (a sum-check message, a fold
/// message, a final codeword word, a query leaf word, a Merkle sibling), when the arena is laid
/// out for an opening proof with a changed leaf word or sibling, when one root word of the
/// absorbed stream is changed, when the exported claim's value is changed, and when one word of
/// the state the drawn stream ends with is changed.
#[test]
fn whole_book_runs_the_opening_on_the_leaf() {
    let dir = fixture_dir();
    let book = SemVmProgram::from_lean_book_bytes(&std::fs::read(dir.join("transparent_runs.sembook")).unwrap()).unwrap();
    let (child, trace) = fixture();
    let exports = trace.exports().0;
    let pcs = &child.proof.opening.pcs;
    let opening = opening_arena(&fixture_dir(), child, trace, pcs).expect("the opening's arena");
    let run = |trace: &TransparentChildTrace, exports: &[u64], opening: &[u64], selector| {
        run_book_on_trace(&book, trace, exports, opening, selector)
    };
    assert_eq!(run(trace, &exports, &opening, 0).unwrap(), SemOutcome::Ok, "the whole book on the leaf");
    assert_eq!(run(trace, &exports, &opening, OPENING).unwrap(), SemOutcome::Ok, "the opening on the leaf");
    // What the parent pays: lanes per region and the permutations (aligned ports) and sponge
    // instances (hash ports) each lane makes, for the replay, its hand-off, the binding step and
    // the opening's regions.
    let (arena, descriptor) = trace.arena(&exports, &opening);
    let lanes = book.execute(0, descriptor, 0, 1 << 40, [0; 4], arena).unwrap().activation_counts;
    let (mut perms, mut sponges) = (0, 0);
    for (r, n) in book.regions().iter().zip(&lanes) {
        if r.name.starts_with("binpcs") || r.name.starts_with("transparent_replay") || r.name == "transparent_bind" {
            eprintln!("{:<40} lanes {n:>6} perms/lane {:>3} sponges/lane {:>3}", r.name, r.aligned_ports.len(), r.hash_ports.len());
            if r.name.starts_with("binpcs") {
                perms += n * r.aligned_ports.len();
                sponges += n * r.hash_ports.len();
            }
        }
    }
    eprintln!("the opening: {perms} permutations, {sponges} sponge instances; arena {} words", opening.len());

    let mut failures: Vec<String> = Vec::new();
    let trap = |what: &str, outcome: Result<SemOutcome, SemVmError>| {
        (!matches!(outcome, Ok(SemOutcome::Trap))).then(|| format!("{what}: {outcome:?}"))
    };
    // The opening's absorbed words come first in its arena: the lane evaluations (64 field
    // values per claim), then per fold round a sum-check message and a fold message (two field
    // values each), the inner roots between stages, the final codeword, the last rounds' messages
    // and the nonce (`SemVmTranscript.txEvents`).
    let p = &pcs.lane_evals;
    let lanes = 5 * 64 * p.len();
    let tx = std::fs::read(dir.join("opening.txplan")).unwrap();
    let plan = |i: usize| u64::from_le_bytes(tx[8 * i..8 * i + 8].try_into().unwrap()) as usize;
    let header = plan(7); // `qpHdr`: the first stage's header cell
    let [_, _, _, sib_cell, sym_cell, ..] = core::array::from_fn::<usize, 8, _>(|i| opening[2 * header + i] as usize);
    let folds = pcs.fold_terms.len();
    let final_word = lanes + 20 * folds + pcs.digest_width.words() * pcs.inner_roots.len();
    for (what, word) in [
        ("a sum-check message word", lanes),
        ("a fold message word", lanes + 10),
        ("a final codeword word", final_word),
        ("a query leaf word", 2 * sym_cell),
        ("a Merkle sibling word", 2 * sib_cell + 1),
    ] {
        let mut changed = opening.clone();
        changed[word] ^= 1 << 7;
        failures.extend(trap(what, run(trace, &exports, &changed, OPENING)));
    }
    let mut leaf = pcs.clone();
    leaf.openings[0].base_fibers[0].0 ^= 1;
    let mut sibling = pcs.clone();
    sibling.openings[0].siblings[0][0] ^= 1;
    for (what, changed) in [("an opening proof with a changed leaf word", leaf), ("one with a changed sibling", sibling)] {
        match opening_arena(&fixture_dir(), child, trace, &changed) {
            Ok(arena) => failures.extend(trap(what, run(trace, &exports, &arena, OPENING))),
            Err(e) => failures.push(format!("{what}: no arena ({e:?})")),
        }
    }
    let root = child.header_parts().unwrap()[..5].iter().map(|p| p.1).sum::<usize>();
    let mut changed = trace.clone();
    changed.absorbed[root + 2] ^= 1;
    failures.extend(trap("a root word of the absorbed stream", run(&changed, &exports, &opening, OPENING)));
    let mut changed = exports.clone();
    // The value's last limb: the word after it is the unread sixth word.
    let last = changed.len() - 2;
    changed[last] ^= 1;
    failures.extend(trap("the exported claim's value", run(trace, &changed, &opening, OPENING)));
    let (mut arena, descriptor) = trace.arena(&exports, &opening);
    let squeezed = arena[2 * descriptor as usize + 1] as usize;
    arena[2 * squeezed + 17 * trace.opening_start.squeeze_blocks + 3] ^= 1;
    for selector in [1000, OPENING] {
        failures.extend(trap(
            &format!("a word of the state the drawn stream ends with, selector {selector}"),
            book.execute(0, descriptor, selector, 1 << 40, [0; 4], arena.clone()).map(|e| e.statement.outcome),
        ));
    }
    eprintln!("{} changed runs failed to trap", failures.len());
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The verifier that reads a child's shape from its heap (Lean `TransparentMachine.machineBook`) accepts two children of
/// different programs and shapes, each by its descriptor, with regions that are the same but for the openings', whose
/// parameters are the plan row's. It returns where the descriptor's name is. It stops when a word of what it reads is
/// changed: of the descriptor, of a stream, of a register, of the name.
#[test]
fn one_verifier_reads_the_shape_of_its_child() {
    /// The verifier's own regions; the opening's follow (Lean `openingId`).
    const OWN: usize = 8;
    let mut own: Vec<Vec<(String, usize, usize)>> = Vec::new();
    let mut names = BTreeSet::new();
    for (dir, (child, trace)) in [(static_reads_dir(), static_reads()), (fixture_dir(), fixture())] {
        let read = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{name}: {e} (scripts/emit-all panzk)"));
        let book = SemVmProgram::from_lean_book_bytes(&read("verifier.sembook")).unwrap();
        let descriptor = Descriptor::from_bytes(&read("verifier.desc")).unwrap();
        own.push(book.regions()[..OWN].iter().map(|r| (r.name.clone(), r.system.word_count, r.arena_ports.len())).collect());
        let mut arena = opening_arena(&dir, child, trace, &child.proof.opening.pcs).unwrap();
        let block = descriptor.main_block(trace, &trace.exports().0, &arena).unwrap();
        arena.resize(arena.len().next_multiple_of(8), 0);
        let at = arena.len();
        arena.extend(block);
        let run = |arena: Vec<u64>| book.execute(0, 0, at as u64 / 2, 1 << 40, [0; 4], arena);
        let exec = run(arena.clone()).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok, "{}", dir.display());
        let out = at + 2 * exec.statement.ret0 as usize;
        assert_eq!(arena[out..out + 4], descriptor.digest(), "the name is where the run says");
        names.insert(descriptor.digest());

        let words = |book: &SemVmProgram, lanes: &[usize]| book.regions().iter().zip(lanes).map(|(r, n)| r.system.word_count * n).sum::<usize>();
        for (r, n) in book.regions().iter().zip(&exec.activation_counts) {
            eprintln!("{:<40} lanes {n:>6} words/lane {:>5} reads {:>3} perms {:>2}", r.name, r.system.word_count, r.arena_ports.len(), r.aligned_ports.len());
        }
        let shaped = SemVmProgram::from_lean_book_bytes(&read("transparent_runs.sembook")).unwrap();
        let (heap, d) = trace.arena(&trace.exports().0, &opening_arena(&dir, child, trace, &child.proof.opening.pcs).unwrap());
        let (n, shaped_exec) = (heap.len(), shaped.execute(0, d, 0, 1 << 40, [0; 4], heap).unwrap());
        for (r, n) in shaped.regions().iter().zip(&shaped_exec.activation_counts) {
            eprintln!("shaped {:<33} lanes {n:>6} words/lane {:>5} reads {:>3} perms {:>2}", r.name, r.system.word_count, r.arena_ports.len(), r.aligned_ports.len());
        }
        eprintln!(
            "{}: {} region words and a heap of {} where the shape is read, {} and {n} where it is compiled in; descriptor {} words",
            dir.display(),
            words(&book, &exec.activation_counts),
            arena.len(),
            words(&shaped, &shaped_exec.activation_counts),
            read("verifier.desc").len() / 8,
        );

        // The head has the words' places: the calls, the absorbed words, the drawn ones, the segments, the first register.
        let head = |i: usize| arena[at + i] as usize;
        for (what, w) in [
            ("a call", at + head(2)),
            ("an absorbed word", at + head(4) + 700),
            ("a drawn word", at + head(5) + 40),
            ("a segment's record", at + 2 * head(6)),
            ("a register", at + 2 * head(8) + 8 * 5),
            ("the name", out + 1),
        ] {
            let mut changed = arena.clone();
            changed[w] ^= 1 << 3;
            assert!(!matches!(run(changed), Ok(e) if e.statement.outcome == SemOutcome::Ok), "{}: {what} was changed", dir.display());
        }
    }
    assert_eq!(own[0], own[1], "the verifier's own regions know no shape");
    assert_eq!(names.len(), 2);
}
