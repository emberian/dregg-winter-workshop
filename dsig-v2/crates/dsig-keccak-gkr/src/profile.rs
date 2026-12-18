//! `DSIG_GKR_TRACE=1`: the wall time, the bytes streamed and the user-mode instructions retired
//! ([`dsig_field::traffic`]; the instructions are the whole count with `DSIG_THREADS=1`) of each
//! prover phase, summed over a proof's layers and printed to stderr when the proof is done, one
//! line a phase with its share of the whole. Off, a phase costs one load of a cached flag.

use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

/// The prover's phases, in the order a committed proof runs them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Phase {
    /// The bitsliced trace (every round of every permutation).
    Trace,
    /// The `Input || Output` bit table and its `BinPcs` commitment.
    Commit,
    /// The top claim: the output layer folded at the first point.
    Top,
    /// A layer's product polynomial: per pack, the weighted sum of the packed `chi` products.
    Products,
    /// A layer's skip rounds at the mixed points of `{0, 1, inf}^skip`.
    Mixed,
    /// A layer's table of the groups folded at the skip challenges.
    Table,
    /// A layer's remaining pack rounds on the table.
    Tail,
    /// A layer's folds of the table between pack rounds.
    Fold,
    /// A layer's position sum-check and its linear map.
    Positions,
    /// The reduction of the last claim to the input table.
    Bottom,
    /// The `BinPcs` opening.
    Open,
}

const PHASES: [Phase; 11] = [
    Phase::Trace,
    Phase::Commit,
    Phase::Top,
    Phase::Products,
    Phase::Mixed,
    Phase::Table,
    Phase::Tail,
    Phase::Fold,
    Phase::Positions,
    Phase::Bottom,
    Phase::Open,
];

struct Slot {
    nanos: AtomicU64,
    read: AtomicU64,
    written: AtomicU64,
    instructions: AtomicU64,
    calls: AtomicU64,
}

static SLOTS: [Slot; 11] = [const { Slot { nanos: AtomicU64::new(0), read: AtomicU64::new(0), written: AtomicU64::new(0), instructions: AtomicU64::new(0), calls: AtomicU64::new(0) } }; 11];

fn enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("DSIG_GKR_TRACE").is_some_and(|v| v != "0"))
}

/// Run `f` as (part of) phase `p`.
#[inline]
pub(crate) fn time<R>(p: Phase, f: impl FnOnce() -> R) -> R {
    if !enabled() {
        return f();
    }
    let (t0, tr0) = (Instant::now(), dsig_field::traffic::snapshot());
    let out = f();
    let tr = dsig_field::traffic::snapshot().since(tr0);
    let slot = &SLOTS[p as usize];
    slot.nanos.fetch_add(t0.elapsed().as_nanos() as u64, Relaxed);
    slot.read.fetch_add(tr.read, Relaxed);
    slot.written.fetch_add(tr.written, Relaxed);
    slot.instructions.fetch_add(tr.instructions, Relaxed);
    slot.calls.fetch_add(1, Relaxed);
    out
}

/// Print the phases recorded since the last report (a proof of `perms` permutations) and clear them.
pub(crate) fn report(what: &str, perms: usize) {
    if !enabled() {
        return;
    }
    let taken: Vec<(Phase, u64, u64, u64, u64, u64)> = PHASES
        .iter()
        .map(|&p| {
            let s = &SLOTS[p as usize];
            let instr = s.instructions.swap(0, Relaxed);
            (p, s.nanos.swap(0, Relaxed), s.read.swap(0, Relaxed), s.written.swap(0, Relaxed), instr, s.calls.swap(0, Relaxed))
        })
        .collect();
    let total: u64 = taken.iter().map(|t| t.1).sum();
    let mib = |b: u64| b as f64 / (1u64 << 20) as f64;
    eprintln!("[gkr] {what}: {perms} permutations, threads {}, phases {:.3} ms", dsig_field::par::threads(), total as f64 / 1e6);
    for (p, nanos, read, written, instr, calls) in taken {
        if calls == 0 {
            continue;
        }
        eprintln!(
            "[gkr]   {:<10} {:>10.3} ms {:>8.3} us/perm {:>5.1}%  x{calls:<4} r {:>9.1} MiB  w {:>8.1} MiB  {:>10.0} instr/perm",
            format!("{p:?}"),
            nanos as f64 / 1e6,
            nanos as f64 / 1e3 / perms as f64,
            100.0 * nanos as f64 / total.max(1) as f64,
            mib(read),
            mib(written),
            instr as f64 / perms as f64,
        );
    }
}
