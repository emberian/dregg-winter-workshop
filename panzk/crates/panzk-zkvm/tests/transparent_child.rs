//! The transparent child recorder on a real q22 leaf, and the Lean-emitted verifier regions on
//! its recorded transcript (`panzk_zkvm::transparent_child`). An integration target, so it needs
//! only the library itself to build.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::OnceLock;

use dsig_field::Duplex;
use dsig_field::duplex::{DUPLEX_RATE, with_duplex_tap};
use panzk_zkvm::sem_vm::{SemOutcome, SemVmProgram};
use panzk_zkvm::transparent_child::{
    RunCursor, TransparentChild, TransparentChildTrace, q22_leaf_child, run_book_on_trace,
};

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
    assert_eq!(trace.closing_export_start(), claims * 5 * (bit_vars + 1));
    let committed_vars = child.layout().unwrap().committed_vars();
    assert_eq!(trace.tiling.len(), claims, "one tiling weight per table claim");
    assert_eq!(trace.opening_claims.len(), 1, "the q22 layout batches its claims");
    assert_eq!(trace.opening_claims[0].0.len(), committed_vars);
    assert_eq!(exports.len(), trace.closing_export_start() + 5 * (claims + committed_vars + 1));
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
        if [*run, *family] == ["end", "closing"] {
            let words: Vec<u64> = words.iter().map(|w| number(w)).collect();
            let bit_vars = child.layout().unwrap().bit_vars() as u64;
            let batch_vars = trace.opening_claims.first().map_or(0, |(point, _)| point.len()) as u64;
            assert_eq!(words, [bit_vars, batch_vars, trace.tiling.len() as u64], "runs.txt line {line:?}");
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
/// spread over the range. The book and the manifest are read when the test runs.
#[test]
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
