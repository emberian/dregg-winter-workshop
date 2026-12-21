//! The two SPL Token runs that mainnet slot 482,658,242 transaction 167 makes by CPI (the Raydium
//! CLMM swap's two token transfers), each lifted from its own entry machine as one path and proved
//! as lanes of its template.
//!
//! `lake exe solana-lift-mixed lift solana-lift/vectors/slot482658242/tx167-run<i>.bin --out
//! solana-lift/artifacts/slot482658242` (jobs `solift/cpi-run2`, `solift/cpi-run3`) runs the
//! symbolic executor over the run's nine input regions from the runtime's entry machine, checks the
//! path against the record (steps, register 0, units left), lowers it with its writes into every
//! region (Lean `SolanaLift.Path.writeSpec`, `pathCircuit?`) and writes the lane form
//! (`laneForm`: linear witness elimination, then `circuit-ir`'s lanes pass) as `tx167_run<i>.slbc`,
//! `.keep` and `.forms`, with `withOne` of the circuit and its definitions (`_plain.slbc`,
//! `.slrn`) and the run's atom values (`.lanes`: atom count, run count, values).
//!
//! A lane's words: [`LoadedSlabCircuit::run`] of the definitions on the atoms (Lean
//! `lane_run_sat`: that run satisfies the circuit whenever the path's conditions hold), then the
//! words `.keep` names. Its port positions (the atoms and the written words, then the held one)
//! are lane words, constants or free values (`.forms`); the published positions that are lane
//! words go in the instruction table, the rest are the receiver's (`Template::receiver`). In
//! Lean, `run_lane`/`run_lowerWrites` make a satisfied lane a run of trjitt's machine from the
//! runtime's multi-region entry with the written bytes the circuit's outputs.
//!
//! The lanes here are copies of the one recorded run (the block has one run of each path); the
//! cost per lane does not depend on the values.
//!
//! Measured 2026-12-17 on persvati, one thread, bench mode on CPU 1 at 4.0 GHz (other cores at load
//! 16-23), prover sources as committed at 49165c913 (dsig-slab, dsig-binfield, dsig-field), best
//! of three, transparent / hiding (`LANES_HIDING=1`). Run 2 (112 instructions; lane form 26 words,
//! 27 rows, stride 32): 4,096 lanes 77.3 / 175.6 ms; 65,536 lanes 1,399 / 1,508 ms (commitment 186 /
//! 177, rows 704 / 701, links 116 / 128, opening 393 / 502), 292,184 / 554,736 B, verification
//! 11.2 / 15.4 ms, 691 / 601 MiB peak; slope 21.5 / 21.7 us per lane, 0.19 us per instruction.
//! Run 3 (105 instructions; 22 words, 25 rows): 4,096 lanes 82.7 / 171.3 ms; 65,536 lanes 1,267 /
//! 1,417 ms, 291,944 / 554,568 B, verification 8.8 / 12.2 ms; slope 19.3 / 20.3 us per lane, 0.18 us
//! per instruction.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test cpi_lanes -- --nocapture
//! CPI_LANES=4096,65536 CPI_LANES_RUN=2 \
//!   cargo test --locked -p panzk-zkvm --test cpi_lanes -- --ignored --nocapture cpi_lanes_cost
//! ```
mod lane_kit;

use lane_kit::{Form, Lanes, PathLane, prove, reps, sizes, table};

const RUN2_SLBC: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run2.slbc");
const RUN2_KEEP: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run2.keep");
const RUN2_FORMS: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run2.forms");
const RUN2_PLAIN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run2_plain.slbc");
const RUN2_SLRN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run2.slrn");
const RUN2_LANES: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run2.lanes");
const RUN3_SLBC: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run3.slbc");
const RUN3_KEEP: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run3.keep");
const RUN3_FORMS: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run3.forms");
const RUN3_PLAIN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run3_plain.slbc");
const RUN3_SLRN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run3.slrn");
const RUN3_LANES: &[u8] = include_bytes!("../../../../solana-lift/artifacts/slot482658242/tx167_run3.lanes");

fn run(i: usize) -> PathLane {
    match i {
        2 => PathLane::load(RUN2_SLBC, RUN2_KEEP, RUN2_FORMS, RUN2_PLAIN, RUN2_SLRN, RUN2_LANES),
        3 => PathLane::load(RUN3_SLBC, RUN3_KEEP, RUN3_FORMS, RUN3_PLAIN, RUN3_SLRN, RUN3_LANES),
        _ => panic!("run {i}"),
    }
}

/// Sixteen lanes of each of the two runs prove and verify; a lane with one of its words changed
/// does not.
#[test]
fn sixteen_cpi_lanes() {
    for i in [2, 3] {
        let pl = run(i);
        eprintln!("tx167 run {i}: {}", pl.tpl.describe());
        let ok = pl.lanes(16);
        let layout = pl.tpl.layout(4);
        let words = table(&pl.tpl, &layout, &ok);
        let cost = prove(&pl.tpl, Form::Simd, &ok, words, None).unwrap();
        eprintln!("tx167 run {i}, 16 lanes: {cost:?}");
        let refused = (0..pl.tpl.words).any(|k| {
            let mut traces = ok.traces.clone();
            traces[5][k] ^= 1;
            let changed = Lanes { traces, ..ok.clone() };
            prove(&pl.tpl, Form::Simd, &changed, table(&pl.tpl, &layout, &changed), None).is_err()
        });
        assert!(refused, "tx167 run {i}: no changed word was refused");
    }
}

/// Cost per lane: `CPI_LANES` (comma-separated powers of two, default `16,256,4096`),
/// `CPI_LANES_RUN` (2 or 3, default 2), `CHECKED_LANES_REPS` (default 3; the best of them),
/// `LANES_HIDING=1` for the hiding prover.
#[test]
#[ignore = "measurement"]
fn cpi_lanes_cost() {
    let i = std::env::var("CPI_LANES_RUN").ok().and_then(|s| s.parse().ok()).unwrap_or(2);
    let pl = run(i);
    lane_kit::lanes_cost(&pl.tpl, &format!("tx167-run{i}"), Form::Simd, &sizes("CPI_LANES"), reps(), |n| pl.lanes(n), |_| None);
}
